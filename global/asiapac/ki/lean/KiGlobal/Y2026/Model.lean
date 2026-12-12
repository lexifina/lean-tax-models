import TaxKernel.Global2
import KiGlobal.Model

/-!
# KI: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/ki.json` (rows of build/bB12/gap_snapshot.json) by builder B12. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ki_cfg.json`.

| 2025 family | 2026 |
|---|---|

-/

namespace KiGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((KiGlobal.model.families.filter fun f => [].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ([] : List String).any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Income tax on companies (Income Tax Act 1990) (reviewer F3)" => .replace [KiGlobal.F3Company2.family26]
  | "1200 Withholding tax on payments to non-residents (Income Tax Act 1990) (reviewer F3)" => .replace [KiGlobal.F3Company3.family26]
  | "5111 Value Added Tax" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "2026 measures (reviewer R9): the 2026 Budget Speech names one tax measure, the recently approved VAT (Amendment) Act (import VAT base FOB -> CIF; SOE exemptions removed); other revenue initiatives (airspace, bunkering, new tax and customs initiatives, island leases) are announced for later years. No income tax, excise, stamp duty or provident-fund measure. Grade B (Act text not read). (research B; builder B12)",
    families := familyYear,
    absent := [{ oecd := .payroll, why := "2026 measures (reviewer R9): the 2026 Budget Speech names one tax measure, the recently approved VAT (Amendment) Act (import VAT base FOB -> CIF; SOE exemptions removed); other revenue initiatives (airspace, bunkering, new tax and customs initiatives, island leases) are announced for later years. No in (research ki 5, reviewer R9, B; builder B14: class (d) resolved by hand: a complete list of 2026 budget measures with no such tax is enough for a not-levied head)" }, { oecd := .propertyRecurrent, why := "2026 measures (reviewer R9): the 2026 Budget Speech names one tax measure, the recently approved VAT (Amendment) Act (import VAT base FOB -> CIF; SOE exemptions removed); other revenue initiatives (airspace, bunkering, new tax and customs initiatives, island leases) are announced for later years. No in (research ki 6, reviewer R9, B; builder B14: class (d) resolved by hand: a complete list of 2026 budget measures with no such tax is enough for a not-levied head)" }, { oecd := .wealth, why := "2026 measures (reviewer R9): the 2026 Budget Speech names one tax measure, the recently approved VAT (Amendment) Act (import VAT base FOB -> CIF; SOE exemptions removed); other revenue initiatives (airspace, bunkering, new tax and customs initiatives, island leases) are announced for later years. No in (research ki 7, reviewer R9, B; builder B14: class (d) resolved by hand: a complete list of 2026 budget measures with no such tax is enough for a not-levied head)" }, { oecd := .estate, why := "2026 measures (reviewer R9): the 2026 Budget Speech names one tax measure, the recently approved VAT (Amendment) Act (import VAT base FOB -> CIF; SOE exemptions removed); other revenue initiatives (airspace, bunkering, new tax and customs initiatives, island leases) are announced for later years. No in (research ki 8, reviewer R9, B; builder B14: class (d) resolved by hand: a complete list of 2026 budget measures with no such tax is enough for a not-levied head)" }],
    notes := ["KI 2026: kernel 2.10.0 dated model; family statuses in KiGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => KiGlobal.F3Company3.notes26 g ++ KiGlobal.F3Company2.notes26 g ++ [] ++ droppedNotes args g }

/-- Income tax on an individual's business profit (2 Dec 2026). Kiribati Tax Division, Individual Income Tax Return and
Instructions 2023 (tax.gov.ki, May 2025 publication): Boxes 26B-29 give the «Net Profit after Losses Brought Forward»
of the business; Box 31: «Calculate Chargeable Income. Add Boxes 21B, 22B, 23B, 25B, 25D, 29 and 30»; Box 34: tax
payable on the chargeable income by the resident tables (nil to $5,000, 20 % to $15,000, 25 % to $30,000, 30 %
above), «Non-residents: Tax Payable (Box 34) is calculated on Chargeable Income (Box 31) at the standard rate: 30%».
`selfEmployment` is the Box 29 profit; the charge is the tax on employment income plus the profit less the tax on the
employment income alone, so the employment line is unchanged. -/
def businessTax (resident : Bool) (wages profit : Int) : Int :=
  if resident then
    KiTax.residentScale.tax Rule.unitDown (pos wages + pos profit) - KiTax.residentScale.tax Rule.unitDown (pos wages)
  else divR .down (30 * pos profit) 100

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard businessTax true 0 20000 == 3250 ∧ businessTax true 0 5000 == 0 ∧ businessTax true 30000 10000 == 3000 ∧ businessTax false 0 20000 == 6000

def businessFamily26 : Family :=
  { name := "1100 Income tax on an individual's business profit", covers := [.pit],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.household.adults.zipIdx.filterMap fun (a, i) =>
        if a.selfEmployment ≤ 0 || KiTax.residenceConflict g.household i || KiTax.residenceInvalid g.household i then none else
        let resident := KiTax.adultResident g.household i
        some (charge .pit "Income tax on business profit" a.selfEmployment id (fun p => businessTax resident a.wages p)
          (event := s!"adult {i + 1}") (level := .central)
          (statute := "Income Tax Act 2023 Schedule 1 as applied by the Tax Division individual return 2023, Boxes 29, 31, 34: the business profit joins the chargeable income on the individual scale (non-resident 30 %)")) }

/-- Employer share of the Kiribati Provident Fund contribution on an adult's basic wages (2026).
Official KPF statutory-body pages (`kpf.com.ki`, read 4 Dec 2026):
- `index.php/contact/definition-of-employer`: «2. Deduct from employees basic wages a 7.5% and including employers
  portion of 7.5% which equivalent to 15% to be remitted to KPF every month».
- `index.php/fa/faq`: «employee share from Basic Salary/Wage of $120 * 7.5% is equal to $9.00 • employer share for
  the deduction made is $9.00 • both shares as a compulsory rate of 15% is equivalent to $18.00».
- `index.php/members/voluntary-scheme`: self-employed individuals use the voluntary scheme only (`selfEmployment` excluded).
- 2026 Budget Speech (`mfed.gov.ki`): names no provident-fund rate change.
Whole-AUD floor per adult matches `employeeSocial` in `KiTax/Basic.lean`. Full text of the Kiribati Provident Fund
Ordinance / Act (Cap. 78A) was unreachable (PacLII/ILO/SSA 403; `kiribatilaws.gov.ki` NXDOMAIN); citizenship, age
and statutory employment exemptions are not separately modelled. -/
def kpfEmployer (wages : Int) : Int :=
  (pos wages * 75) / 1000

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard kpfEmployer 0 == 0 ∧ kpfEmployer 120 == 9 ∧ kpfEmployer 10000 == 750 ∧ kpfEmployer 38750 == 2906 ∧ kpfEmployer 77500 == 5812 ∧ kpfEmployer 155000 == 11625 ∧ kpfEmployer 387500 == 29062

def kpfEmployerFamily26 : Family :=
  { name := "2200 Kiribati Provident Fund employer contribution", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.household.adults.zipIdx.filterMap fun (a, i) =>
        if a.wages ≤ 0 then none else
        some (charge .sscEmployer "Kiribati Provident Fund (employer 7.5 %)" a.wages id kpfEmployer
          (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
          (statute := "Kiribati Provident Fund: employer share 7.5 % of basic wages (kpf.com.ki definition-of-employer & FAQ, read 4 December 2026; 2026 Budget Speech; Cap. 78A full text unreachable)")) }

def model : GlobalModel :=
  { KiGlobal.model.forYear plan with
    families := (KiGlobal.model.forYear plan).families ++ [businessFamily26, kpfEmployerFamily26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (KiGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end KiGlobal.Y2026

namespace KiGlobal
open TaxKernel TaxKernel.Global

/-- KI with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end KiGlobal
