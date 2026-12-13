import CdGlobal.Capital
import CdGlobal.Y2026.PitLine
import TaxKernel.Global2
import TaxKernel.Keys

/-! # DR Congo 2026: dividends and interest of resident individuals in the IRPP (builder B5, reviewer R4 cd 9, 10)

Loi 23/053 (IS-IRPP, in force for 2026 by its art. 153): dividends (art. 72 1°) and interest (art. 72 2°-4°, as rewritten
by LFR 26/032 art. 19 of 7.8.2026) of resident individuals are capital income of the IRPP, taxed with all income on the
art. 118 barème (art. 116); the payer withholds 20 % (art. 120), credited against the IRPP (art. 121; an excess is set
against other tax obligations, not refunded). The 2025 final 20 % impôt mobilier (families `imrDiv`, `imrInt`) no longer
applies to income of 2026: the items are stacked on the 2026 PIT line (kernel 2.5.0 `StackRule`, `into` the household
`dividends` / `interest` fields that `CdTax26.out` taxes in full at the barème), dividends first, interest on top. The
charge is the IRPP the items add; the 20 % withheld is a prepayment of it, not a further tax. Items from abroad are not
taxed by these rules (listed). -/

namespace CdGlobal.Y2026.Capital
open TaxKernel TaxKernel.Global CdGlobal Lean

/-- The 2026 PIT line as a model, for stacking. -/
def base26 : GlobalModel := GlobalModel.ofLine "CD" "DR Congo" "CDF" 2026 CdGlobal.Y2026.pitLine26

def stDiv : String :=
  "Loi 23/053 (IS-IRPP) arts. 72 1°, 81 1°, 116, 118, 120-121 (in force for 2026, art. 153): dividends in the IRPP global income at the art. 118 barème; 20 % withheld at source and credited (reviewer R4 cd 9, A)"
def stInt : String :=
  "Loi 23/053 (IS-IRPP) arts. 72 2°-4° (as rewritten by LFR 26/032 art. 19), 81, 116, 118, 120-121: interest in the IRPP global income at the art. 118 barème; 20 % withheld at source and credited; Government Eurobond interest not separated (reviewer R4 cd 10, A)"

def divRule : StackRule :=
  { name := "IRPP on dividends (global income; 20 % withheld at source and credited)", statute := stDiv,
    incomeKinds := [.dividend], foreign := some false, into := .dividends }
def intRule : StackRule :=
  { name := "IRPP on interest (global income; 20 % withheld at source and credited)", statute := stInt,
    incomeKinds := [.interest], foreign := some false, into := .interest }

/-- Entries 9 and 10: one family under the 2025 dividends family's name (the interest family maps to none). -/
def routeP (g : CanonGlobal) : HouseholdLine :=
  let c := base26.route g
  let r (p : Nat) : Int := sumInts ((g.incomes.filter fun i => (i.kind == .dividend || i.kind == .interest) && !i.foreign && i.person == p).map (·.amount))
  if r 0 + r 1 ≤ 0 then c else { c with raw := (c.raw.setObjVal! TaxKernel.K.«cdCapRec0».name (toJson (r 0))).setObjVal! TaxKernel.K.«cdCapRec1».name (toJson (r 1)) }

def capF26 : Family := stackRuleFamily base26.pit routeP [divRule, intRule] imrDiv.name

/-- Entry 10's 2025 family in 2026: its items are stacked by `capF26` (second rule); it books nothing itself. -/
def intF26 : Family := { imrInt with run := fun _ _ _ => [] }

def unsupported26 (args : List String) (g : CanonGlobal) : List String :=
  stackUnknown base26.pit base26.route [divRule, intRule] args g
  ++ (if g.entity != .company && g.incomes.any (fun i => (i.kind == .dividend || i.kind == .interest) && i.foreign) then
       ["1100 IRPP on dividends and interest from abroad: not modelled (grade C)"] else [])

def gi (w : Nat) (items : List Income) : CanonGlobal :=
  { id := "g", household := (match parseCanon (CdGlobal.Y2026.hh w) with | .ok c => c | .error _ => default), incomes := items }

-- 12 000 000 of wages (net 11 400 000) and 10 000 000 of dividends: the IRPP rises by 1 500 000 (15 % band); the 2025
-- impôt mobilier was 2 000 000 (20 % final)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (capF26.run [] (gi 12000000 [{ kind := .dividend, amount := 10000000 }]) []).map (·.due) == [1500000]
#guard (imrDiv.run [] (gi 12000000 [{ kind := .dividend, amount := 10000000 }]) []).map (·.due) == [2000000]
-- interest on top of the dividends: 21 400 000 -> 31 400 000 crosses into the 30 % band: 2 970 000
#guard (capF26.run [] (gi 12000000 [{ kind := .dividend, amount := 10000000 }, { kind := .interest, amount := 10000000 }]) []).map (·.due) == [1500000, 2970000]
-- no wages: 10 000 000 of interest alone: 58 320 + 15 % of 8 056 000 = 1 266 720; article 150 rounds to 1 266 700
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (capF26.run [] (gi 0 [{ kind := .interest, amount := 10000000 }]) []).map (·.due) == [1266700]
#guard capF26.name == imrDiv.name && intF26.name == imrInt.name
#guard (intF26.run [] (gi 0 [{ kind := .interest, amount := 10000000 }]) []).length == 0

end CdGlobal.Y2026.Capital
