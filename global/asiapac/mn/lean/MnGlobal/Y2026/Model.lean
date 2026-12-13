import MnGlobal.Model
import TaxKernel.Keys

/-!
# Mongolia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/mn.json` (legalinfo.mn consolidations with amendment notes to 2026). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/mn_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unchanged rates/brackets; 2026 full-year min wage 792,000 confirmed `ndaatgal.mn` (Jan-Mar 2025 note removed on 2026); HI 2 % confirmed Gov. Res. 01/2026 (A) |
| VAT + excise + fuel tax (Law 28), property tax, stamp duty | unchanged (A) |
| imported ICE car excise (Law 434 art. 6.3) & annual vehicle tax (Law 333 art. 5.1) | unchanged (A / C without localRates) |
| 1200 | CIT & WHT unchanged (A: an archived copy 2026-05-18 `lawId=14407` art. 20.1 & 20.2.4) |
| capital income (+ foreign FTC), property/securities/movable/intangible disposals | unchanged (A) |
| employer SI/HI & 7.4.10 work/service contracts | updated for 2026 full-year 792,000 min wage & Gov. Res. 01/2026 (A) |
| customs | carried forward (C) |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).
-/

namespace MnGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((MnGlobal.model.families.filter fun f => ["1200 corporate income tax and withholding"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Withholding"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def y26StaticRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j

def y26StaticInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := y26StaticRaw g.raw, household := { g.household with year := 2025, raw := y26StaticRaw g.household.raw } }

/-- 2026 1.x PIT/SI/HI output: unchanged schedule, credits and 2 % HI; SIGL 19.4 uses the national
minimum of 792,000 for all 12 months, versus 660,000 Jan-Mar 2025. In 2026 the
792,000 MNT/mo minimum wage is verified for the full year by `ndaatgal.mn` posts 18455 & 18538 of Jan 2026). -/
def pit26 (args : List String) (c : HouseholdLine) : Lean.Json :=
  let j := MnGlobal.base.pit args c
  match j with
  | .obj _ =>
      match j.getObjVal? TaxKernel.K.«unsupported».name with
      | .ok (.arr xs) =>
          let xs' := xs.filter fun item => match item with
            | .str s => !s.startsWith "Jan-Mar 2025 social-insurance ceiling"
            | _ => true
          j.setObjVal! TaxKernel.K.«unsupported».name (.arr xs')
      | _ => j
  | _ => j

def familyYear (n : String) : FamilyYear :=
  match n with
  | "4400 transfer duties on property" =>
    .same "State stamp duty law art. 9.1.2 untouched (the 2026-07-03 law changes art. 15.3 only)"
  | "4100 үл хөдлөх эд хөрөнгийн албан татвар" =>
    .same "Immovable property tax law (law 39) current text (legalinfo.mn, 2026-11-21): no 2025-26 amendment note"
  | "4100 Үл хөдлөх эд хөрөнгийн албан татвар (Khural rate)" =>
    .same "Immovable property tax law (law 39) current text (legalinfo.mn, 2026-11-21): no 2025-26 amendment note"
  | "5111 Value added tax; 5121 excise tax" =>
    .same "VAT law: 2026-06-26 amendments apply from 2027-01-01, art. 11-12 (10 %) and 50m threshold untouched in 2026; excise law art. 6.1 items 3-7, 6.1.1 (2025-2026 column), arts. 7.1.1-7.1.4 untouched for 2026 (sugary drinks from 2027; 2026-07-02 import tobacco ad valorem art. 6.11 flagged); Law on Petrol and Diesel Fuel Tax (lawId=28) art. 6 untouched in 2026 (mongolia-law.git commit fde23fa30661; ownmn, A)"
  | "5121 imported passenger vehicle excise tax (Law 434 art. 6.3)" =>
    .same "Law on Excise Tax (2006, lawId=434) art. 6.3 (20-cell table for imported ICE passenger cars) untouched in 2026 (mongolia-law.git commit fde23fa30661; 2026-06-26 art. 6.10 luxury >360m surcharge flagged in unsupported; ownmn, A)"
  | "5200 annual motor vehicle tax (Law 333 art. 5.1, Khural rate)" =>
    .same "Law on Auto Transport and Self-Propelled Vehicles Tax (1992, lawId=333) arts. 4, 5.1, 5.3 statutory ranges untouched in 2026 (mongolia-law.git commit fde23fa30661; Khural rate read from localRates.vehicleTax; ownmn)"
  | "1100 capital income (final/schedular)" =>
    .same "PIT law arts. 6.1, 16.1.1-16.1.4, 21.2.4 (10 % worldwide rent, royalties, dividends, interest) and arts. 24.1-24.3 / CIT art. 23 (ordinary FTC) carry no 2025-2026 amendment note; the 26.6.2026 and 3.7.2026 acts apply from 1.1.2027 (mongolia-law.git commit fde23fa30661, 2026-10-28; ownmn, A)"
  | "1100 PIT on immovable property sales" =>
    .same "PIT law art. 21.2.1 (2 % of the sale price of immovable property) and art. 17 carry no amendment note; the 2026 acts apply from 1.1.2027 (mongolia-law current texts (legalinfo.mn, 2026-10-28) with per-provision amendment notes; reviewer M3, A)"
  | "1100 PIT on securities and share disposals" =>
    .same "PIT law arts. 10.1.4, 17.1.3, 21.2.4 (10 % of net gain on shares, securities and financial instruments) carry no 2025-2026 amendment note (mongolia-law.git commit fde23fa30661, 2026-10-28, legalinfo.mn lawId=14410; ownmn, A)"
  | "1100 PIT on movable property and intangibles disposals" =>
    .same "PIT law arts. 10.1.2, 10.1.3, 17.1.2, 21.2.4 (10 % of net gain on land-use rights, intangibles and movable property) carry no 2025-2026 amendment note (mongolia-law.git commit fde23fa30661, 2026-10-28, legalinfo.mn lawId=14410; ownmn, A)"
  | "1100 PIT on lottery winnings (40 %)" =>
    .same "PIT law arts. 12.1.2, 19.1.2, 21.2.3 (40 % of gross lottery winnings, as amended 2025-05-30) unchanged in 2026 (mongolia-law.git commit fde23fa30661, 2026-10-28, legalinfo.mn lawId=14410; ownmn, A)"
  | "1200 corporate income tax and withholding" =>
    .same "CIT law art. 20 rates untouched in 2026: 20.1 (10 % up to 6 bn, 25 % above) verified on an archived copy 2026-05-18 legalinfo.mn/mn/detail/14407 (SHA-256 961c73e31e84...; 26.6.2026 rewrite applies from 1.1.2027 only); 20.2.4 (20 % on non-residents' income) last amended 10.11.2023 (mongolia-law.git commit fde23fa30661; ownmn, A)"
  | "2200 employer social contributions" =>
    .same "Social insurance law (SIGL) art. 18.1 employer rates 10.5 / 11.5 / 12.5 % to 31.12.2026 (the law of 2.7.2026 sets 10.4-12.3 % and a ceiling from 1.1.2027 only); employer health insurance 2 % confirmed for 2026 by Government Resolution No. 01 of 2026-01-07 (emd.gov.mn/legals/886, PDF SHA-256 8914fc0540f4b5a5e89833beafe8d65e4c48fa5965dac27ecf5a1e5f2da8cd1d; ownmn, A)"
  | "1100/2100/2200 work and hired-service contracts (SIGL 7.4.10, PIT 7.1.6)" =>
    .replace [MnGlobal.Social.workServiceFam 2026]
  | "5123 customs import duty (WTO IDB 2025)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a (y26StaticInput g) p).map fun ch =>
          { ch with statute := ch.statute ++ "; carried forward, 2026 unverified; excluded2025 family retained with2025 calendar input" } })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line pit26 "PIT law art. 21.1 keeps the 2022 wording (10 / 15 / 20 %) and art. 23.1 credit table for 2026 (2026-06-26 rewrite applies from 2027); 2026 monthly minimum wage 792,000 MNT (10x SI cap 7,920,000/mo) confirmed for the full year by official General Authority for Social Insurance notices (ndaatgal.mn posts 18455 of 2026-01-06 and 18538 of 2026-01-12); 2026 employee/employer health insurance 2 % each confirmed by Government Resolution No. 01 of 2026-01-07 (emd.gov.mn/legals/886, PDF SHA-256 8914fc0540f4b5a5e89833beafe8d65e4c48fa5965dac27ecf5a1e5f2da8cd1d; ownmn, A)",
    families := familyYear,
    absent := [{ oecd := .payroll, why := "Not levied in 2026: General Taxation Law (Татварын ерөнхий хууль) art. 7.2, current text in mongolia-law (commit fde23fa30661, 2026-10-28, legalinfo consolidation) lists all Mongolian taxes and charges: no payroll tax among them (grade A)" },
               { oecd := .wealth, why := "Not levied in 2026: General Taxation Law (Татварын ерөнхий хууль) art. 7.2, current text in mongolia-law (commit fde23fa30661, 2026-10-28, legalinfo consolidation) lists all Mongolian taxes and charges: no net wealth tax among them (grade A)" },
               { oecd := .estate, why := "Not levied in 2026: General Taxation Law (Татварын ерөнхий хууль) art. 7.2.22 names an inheritance and gift tax, but no law levies it (grade B)" }],
    notes := ["Mongolia 2026: kernel 2.10.0 dated model; family statuses in MnGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := true,
    unsupported := fun _ _ => [] }

def model : GlobalModel := MnGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (MnGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026
#guard ((pit26 [] { id := "t26", year := 2026, adults := [{ wages := 100000000 }] }).getObjValD TaxKernel.K.«unsupported».name) == Lean.Json.arr #[]

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["5123 customs import duty (WTO IDB 2025)"].all fun n => (MnGlobal.model.families.filter (·.name == n)).length == 1
end MnGlobal.Y2026

namespace MnGlobal
open TaxKernel TaxKernel.Global

/-- Mongolia with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

end MnGlobal
