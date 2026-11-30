import MtGlobal.Corporate

/-!
# Malta 2026: employer childcare fees, Income Tax Act (Cap. 123) art. 14 (1) (n) (1200 companies)

Source: global-law malta/national/acts/cap/123/14.md (legislation.mt, as in force 2026-06-30; art. 14 last changed by
Act III of 2026, in force 2026-03-10): art. 14 (1) allows in computing income "(n) any sum proven to the satisfaction of
the Commissioner to have been paid by an employer to a licensed or registered childcare centre as fees in respect of
childcare services for the children of his employees, up to a maximum of nine hundred and thirty-five Euro (€935) per
child". The English text held reads €935 (the request reports €934 in English and €935 in Maltese; the Maltese text
prevails in any case, Constitution art. 74).

The fees are in the accounts profit (`profit` is after expenses): the part above €935 for a child, and the whole fee
paid to a centre that is not licensed or registered (`licensed: false`), is added back.

Input (company): `employerChildcareFees` [{`amount` (€ paid for one child in the year), `licensed` (default true)}].
Absent: every line unchanged.
-/

namespace MtGlobal.Y2026.Childcare
open TaxKernel TaxKernel.Global

def cj (g : CanonGlobal) : Lean.Json :=
  match g.raw.getObjVal? "company" with
  | .ok j => j
  | .error _ => Lean.Json.mkObj []

def fees (g : CanonGlobal) : List Lean.Json :=
  if g.entity != .company then [] else (arrField (cj g) "employerChildcareFees").toList

/-- art. 14 (1) (n): the part of one child's fee that is not deductible. -/
def addBackOf (j : Lean.Json) : Int :=
  let a := pos (intField j "amount")
  if boolField j "licensed" true then pos (a - 935) else a

def addBack (g : CanonGlobal) : Int := (fees g).foldl (fun s j => s + addBackOf j) 0

def statute (g : CanonGlobal) : String :=
  if addBack g == 0 && (fees g).isEmpty then MtGlobal.Corporate.citStatute else
  MtGlobal.Corporate.citStatute ++ s!"; art. 14 (1) (n): employer childcare fees deductible up to €935 per child at a licensed or registered centre, {addBack g} added back"

def family : Family :=
  { name := "1200 Income tax (companies)", covers := [.cit],
    run := fun _ g _ => if g.entity != .company then [] else
      let a := addBack g
      let co := if a == 0 then g.company else { g.company with addBacks := g.company.addBacks + a }
      [MtGlobal.Corporate.cit.citCharge co (statute g)] }

private def f (a : Int) (l : Bool) : Lean.Json :=
  Lean.Json.mkObj [("amount", Lean.toJson a), ("licensed", Lean.toJson l)]

#guard addBackOf (f 1200 true) == 265
#guard addBackOf (f 800 true) == 0
#guard addBackOf (f 935 true) == 0
#guard addBackOf (f 500 false) == 500

end MtGlobal.Y2026.Childcare
