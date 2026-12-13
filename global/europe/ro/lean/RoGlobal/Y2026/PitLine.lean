import RoGlobal.Model
import TaxKernel.Keys

/-! # Romania 2026: the PIT line. The native country model applies monthly wage law
(HG 1506/2024, HG 146/2026; OUG 89/2025 art. III), and 16% dividends distributed in 2026.
`at2026` supplies the year and default dividend year; null company lines stay null.
Rendered from global/owners/RO/pitline26.wage.json by generate_pitline26.py. -/

namespace RoGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (RoTax.country.computeWith args c).toJson

/-- The line as of tax year 2026. A company line without a household has no PIT line (`HouseholdLine.raw` = `null`): it is
passed on unchanged (fix reviewer 2026-11-22, y2026/build/at26fix: `setObjVal!` panicked on it; the panic's value was
that same `null`, so no output changes). -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ =>
    let j := j.setObjVal! TaxKernel.K.«year».name (toJson (2026 : Int))
    match j.getObjVal? TaxKernel.K.«roDividendYear».name with
    | .ok _ => j
    | _ => j.setObjVal! TaxKernel.K.«roDividendYear».name (toJson (2026 : Int))
  | _ => j
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard at2026 Json.null == Json.null
#guard (at2026 (Json.mkObj [("id", "a")])).getObjValD TaxKernel.K.«year».name == toJson (2026 : Int)

def note26 (o : Json) : Json :=
  match o.getObjVal? TaxKernel.K.«unsupported».name with
  | .ok (.arr a) => o.setObjVal! TaxKernel.K.«unsupported».name (Json.arr (a.push (Json.str "2026: ordinary child allowance remains at the 2025 amounts; its 2026 statutory continuation has not been verified here.")))
  | _ => o

/-! ## Non-resident employees (gfr1b, 2026-11-30)
Codul fiscal (Legea 227/2015, text at 1 January 2025, romania-law corpus) art. 77 alin. (1): "Persoanele fizice
prevăzute la art. 59 alin. (1) lit. a), alin. (2) și (2^1) au dreptul la deducerea din venitul net lunar din salarii a
unei sume sub formă de deducere personală"; a non-resident who works in Romania is taxed under art. 59 alin. (1)
lit. d) ("în cazul persoanelor fizice nerezidente, care desfășoară activitate dependentă în România, venitului salarial
net din această activitate dependentă"), which art. 77 does not list. So such an adult's monthly wage tax (art. 78) is
10 % of the net wage with no personal deduction. Applied per adult declared non-resident (`resident` or `taxResident`
false): the extra tax is recomputed month by month with the model's own month law (`RoTax.lawFor 2026`,
`RoTax.wageMonthAny`, `RoTax.wageWithholding`), the base wage taken as the gross (no `roBaseWage`). This file is
rendered by generate_pitline26.py: a regeneration must keep this block. -/

def adultNonresidentRo (a : Json) : Bool :=
  (a.getObjValAs? Bool "resident").toOption == some false ||
  (a.getObjValAs? Bool "taxResident").toOption == some false

/-- The extra 2026 wage tax of an adult with annual gross wages `annual` when no personal deduction is granted. -/
def noDeductionExtra (annual : Int) (age : Nat) : Int :=
  if annual ≤ 0 then 0 else
  (RoTax.months annual).zipIdx.foldl (fun s (g, i) =>
    let o := RoTax.wageMonthAny (RoTax.lawFor 2026 (i + 1))
      { gross := g, baseWage := g, deps := 0, young := decide (age < RoTax.youngAge), schoolKids := 0 }
    s + (RoTax.wageWithholding (o.base + o.ded) - o.tax)) 0

def nrLineRo (j out : Json) : Json :=
  let raw := ((j.getObjValD TaxKernel.K.«adults».name).getArr?.toOption.getD #[]).toList
  if !raw.any adultNonresidentRo then out else
  match parseCanon j with
  | .error _ => out
  | .ok c =>
    let extra := (c.adults.zip raw).foldl (fun s (a, r) =>
      if adultNonresidentRo r then s + noDeductionExtra a.wages a.age else s) 0
    match out, out.getObjVal? TaxKernel.K.«incomeTax».name with
    | .obj _, .ok (.num n) =>
      let notes := match out.getObjVal? TaxKernel.K.«unsupported».name with | .ok (.arr a) => a | _ => #[]
      ((out.setObjVal! TaxKernel.K.«incomeTax».name (toJson (numToInt n + extra))).setObjVal! TaxKernel.K.«unsupported».name
        (Json.arr (notes.push (Json.str s!"non-resident employee: no deducere personală (Codul fiscal art. 77 alin. (1); art. 59 alin. (1) lit. d)): wage tax + {extra} lei; detail wageTax and personalDeduction show the resident's figures; dependants' and under-26 deductions of a non-resident not separated"))))
    | _, _ => out

def pitLine26 (args : List String) (j : Json) : Json := nrLineRo (at2026 j) (note26 (origLine args (at2026 j)))

def hh (w d : Nat) : Json := Json.mkObj [("id", "a"), ("dividends", d), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]

-- dividends 10 000 lei: 16 % = 1 600 in 2026 (2025: 10 % = 1 000); CASS on dividends not counted in incomeTax
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard jsonIncomeTax (pitLine26 [] (hh 0 10000)) - jsonIncomeTax (origLine [] (hh 0 0)) == 1600
#guard jsonIncomeTax (origLine [] (hh 0 10000)) - jsonIncomeTax (origLine [] (hh 0 0)) == 1000
-- wages only: equal in both years
#guard jsonIncomeTax (pitLine26 [] (hh 80000 0)) == jsonIncomeTax (origLine [] (hh 80000 0))

end RoGlobal.Y2026
