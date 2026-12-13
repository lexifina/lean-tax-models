import AuGlobal.Model
import AuGlobal.Y2027.Pit.Legacy
import AuGlobal.Y2026.PitLine
import TaxKernel.Keys

/-! # Australia 2027 = income year 2026-27 (y2026/PLAN.md fiscal-year rule of 2026-11-22)

The 2025 model is income year 2024-25 and the 2026 model 2025-26 (`Y2026.PitLine`); income year 2026-27, the year in
force on 2026-11-22, is the key 2027. Its PIT is the 1.x model copied to `Y2027/Pit` (namespace `AuTax27`,
`pit_copy.py --year 2027`) with one patched parameter set `p2027` (`Y2027/Pit/Params.lean`, marked `-- Y2027`).
Builder 3. -/

namespace AuGlobal.Y2027
open TaxKernel TaxKernel.Global Lean

/-- The copied 1.x line (the year as the line gives it). -/
def copyLine (args : List String) (j : Json) : Json :=
  let es := args.contains "--es" || args.contains "--oecd"
  let isup := args.contains "--income-support" || args.contains "--oecd"
  let h := AuTax27R.parseHousehold j es isup
  AuTax27R.outputJson h (AuTax27.compute h)

/-- Income year 2026-27: the copied line with `year` 2027. -/
/- The line as of tax year 2027. A company line without a household has no PIT line (`HouseholdLine.raw` = `null`): it is
passed on unchanged (fix reviewer 2026-11-22, y2026/build/at26fix: `setObjVal!` panicked on it; the panic's value was
that same `null`, so no output changes). -/
def at2027 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! TaxKernel.K.«year».name (toJson (2027 : Nat))
  | _ => j
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard at2027 Json.null == Json.null
#guard (at2027 (Json.mkObj [("id", "a")])).getObjValD TaxKernel.K.«year».name == toJson (2027 : Int)

def pitLine27 (args : List String) (j : Json) : Json := copyLine args (at2027 j)

/-- The 2025 PIT model with the 2026-27 line, and its stacked family (capital gains on the 2026-27 PIT; fifth session).
The Tax Reform No. 1 Acts' CGT changes (Div 119, indexation) apply from the income year including 1 July 2027 (No. 49
Sch 1 items 82-83; research au.json entry 10, reviewer D, A): income year 2026-27 keeps the 50 % discount rules. -/
def model0_27 : GlobalModel := { AuGlobal.model0 with pit := fun args c => pitLine27 args c.raw }
def stacked27 : List Family :=
  (AuGlobal.Stack.withStackFrozen model0_27 AuGlobal.Stack.rules).families.filter (·.id == some TaxKernel.Global.stackFamilyId)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard stacked27.length == 1

-- provenance: property (L057 reviewer D13: on these family lists, picking the kernel stacking family by its typed id (stackFamilyId) selects exactly the families its printed name did)
#guard (AuGlobal.Stack.withStackFrozen AuGlobal.Y2027.model0_27 AuGlobal.Stack.rules).families.all fun f => (f.name == "1100 income stacked on the 1.x income tax") == (f.id == some TaxKernel.Global.stackFamilyId)
end AuGlobal.Y2027

namespace AuGlobal.Y2027
open TaxKernel TaxKernel.Global Lean

def evidence : String :=
  "income year 2026-27 (key 2027): ITRA 1986 Sch 7 Pt I cl 1 table for 2026-27 in the compilation in force 2026-07-01 (No. 28, 2025): 15 % to $45,000, 30 / 37 / 45 % above; LITO ITAA 1997 s. 61-115 unchanged; Medicare levy thresholds, MLS tiers, FTB, HELP and the concessional cap not read for 2026-27 (2025-26 values kept, flagged)"

def j1 : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", (100000 : Nat))]])]
def j45 : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", (45000 : Nat))]])]
def taxOf (j : Json) : Int := jsonIncomeTax j
/- First band 18 200-45 000 is 26 800 wide: 1 % less is $268 less basic tax in 2026-27 than in 2025-26, for any income
above $45,000 (LITO unchanged: 0 at 100 000). -/
/- Fifth session: the s 25-130 standard deduction ($1,000 of wages, no actual work deductions in the model) takes
another 30 % x 1 000 = 300 off basic tax and 2 % x 1 000 = 20 off the Medicare levy: 268 + 320 = 588 less. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard taxOf (pitLine27 [] j1) == taxOf (AuGlobal.Y2026.pitLine26 [] j1) - 588
/- Year boundary at 45 000: 2025-26 basic tax 16 % x 26 800 = 4 288 less LITO 325 = 3 963; 2026-27 15 % x 26 800 = 4 020
less 325 = 3 695 (`jsonIncomeTax` adds the Medicare levy, 2 % x 45 000 = 900). -/
#guard taxOf (AuGlobal.Y2026.pitLine26 [] j45) == 3963 + 900
/- With s 25-130, wages 45 000 give taxable income 44 000: 15 % x 25 800 = 3 870 less LITO 700 - 5 % x 6 500 = 375,
i.e. 3 495, plus Medicare levy 2 % x 44 000 = 880. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard taxOf (pitLine27 [] j45) == 3495 + 880
/- s 25-130 is the lesser of $1,000 and the labour income (600 of wages: 600); self-employment is not labour income
(s 25-130 (4)): only the 1 % rate cut on the first band moves it. -/
def jSe : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("selfEmployment", (100000 : Nat))]])]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard taxOf (pitLine27 [] jSe) == taxOf (AuGlobal.Y2026.pitLine26 [] jSe) - 268
#guard AuTax27.stdWorkDeductionC AuTax27.p2027 { wages := 600 } == 60000
#guard AuTax27.stdWorkDeductionC AuTax27.p2027 { wages := 80000 } == 100000
#guard AuTax27.stdWorkDeductionC AuTax27.p2026 { wages := 80000 } == 0
/- Below the tax-free threshold nothing changes. -/
def j18 : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", (18000 : Nat))]])]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard taxOf (pitLine27 [] j18) == taxOf (AuGlobal.Y2026.pitLine26 [] j18)

end AuGlobal.Y2027
