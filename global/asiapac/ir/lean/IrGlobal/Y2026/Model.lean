import IrGlobal.Model
import IrGlobal.Cover
import TaxKernel.Global2
import IrGlobal.Y2026.Vat26

/-! # IR: 2026 year key
The 2025 rules are carried forward, 2026 unverified. Existing unsupported notes remain visible.
-/
namespace IrGlobal.Y2026
open TaxKernel TaxKernel.Global
def baseline : GlobalModel := IrGlobal.Cover.model
def plan : YearPlan :=
  { year := 2026,
    pit := .same "carried forward, 2026 unverified (Y26 y26b): the 2025 rule is applied on the 2026 key; no 2026 official rule was read",
    families := fun n => if n == "5111 VAT" then .replace [IrGlobal.Y2026.Vat26.family] else .same "carried forward, 2026 unverified (Y26 y26b): the 2025 rule is applied on the 2026 key; no 2026 official rule was read",
    notes := ["IR: carried forward, 2026 unverified (Y26 y26b)"],
    -- rc 1 Dec 2026: VAT 10 % on household purchases with the art. 9 exemptions (Y2026/Vat26.lean)
    keepUnsupported := false,
    unsupported := fun args g => (baseline.unsupported args g).filter (· != "IR VAT outside the 1404 standard clothing basket not modelled") ++ IrGlobal.Y2026.Vat26.notes g }
/-- Direct Taxes Act art. 131 as amended on 31.4.1394 (text as published by the Majlis and the Ministry of Economic
Affairs and Finance news services; the consolidated Act was not reached): the taxable income of natural persons is
taxed 15 % up to 500,000,000 rials, 20 % from there to 1,000,000,000 rials and 25 % above. Art. 101 with Budget Law
1404 Part One Note 1(ث): 2,000,000,000 rials of a person's yearly business income are exempt (one exemption per
person). Business income is assessed on its own, person by person, apart from salary. The reduction of the rate for
a rise in declared income (note to art. 131) is not applied. -/
def businessTax (income : Int) : Int :=
  (Schedule.ofList [(0, 1500), (500000000, 2000), (1000000000, 2500)]).tax {} (pos (income - 2000000000))

def businessFamily26 : Family :=
  { name := "1100 Income tax on business income of an individual", covers := [.pit],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.household.adults.zipIdx.filterMap fun (a, i) =>
        if a.selfEmployment ≤ 0 then none else
        some (charge .pit "Income tax on business income (art. 131: 15 / 20 / 25 %)" a.selfEmployment
          (fun v => pos (v - 2000000000)) (fun _ => businessTax a.selfEmployment)
          (event := s!"adult {i + 1}") (level := .central)
          (statute := "Direct Taxes Act arts. 93, 94, 101, 131 (amendment of 31.4.1394); Budget Law 1404 Part One Note 1(ث) (exemption 2,000,000,000 rials)")) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard businessTax 2553750000 == 85750000
#guard businessTax 2000000000 == 0

def model : GlobalModel :=
  { baseline.forYear plan with
    families := (baseline.forYear plan).families ++ [businessFamily26],
    unsupported := fun args g => ((baseline.forYear plan).unsupported args g).filter
      (· != "business income (DTA art. 131 rates; art. 101 exemption 2,000,000,000 rials by Note 1(ث)): not modelled") }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard model.year == "2026"
#guard (baseline.families.filter plan.isUnknown).map (·.name) == []
end IrGlobal.Y2026

namespace IrGlobal
open TaxKernel TaxKernel.Global
def dated : DatedModel := { base := Y2026.baseline, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem dated_base : dated.base = Y2026.baseline := rfl
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 Y2026.baseline args line :=
  DatedModel.line_2025 dated args line h
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]
end IrGlobal
