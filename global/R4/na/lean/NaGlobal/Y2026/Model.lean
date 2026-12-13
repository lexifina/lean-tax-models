import NaGlobal.Place
import NaGlobal.Model
import NaGlobal.Y2026.Vehicle
import NaGlobal.Y2026.Social
import NaGlobal.Y2026.Consumption
import NaGlobal.Y2026.Pit
import NaGlobal.Y2026.Interns
import NaGlobal.Y2026.Req73Intern17E
import TaxKernel.Keys
import TaxKernel.KeyRead
import NaGlobal.FamilyIds

/-!
# Namibia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/na.json` entry 8 (GN 191 of 2023 Annexure B; RFA licence fee table from 1.8.2026; reviewer D). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/na_cfg.json`.

| 2025 family | 2026 |
|---|---|
| 5200 licence fees (new family) | GN 191/2023 table to 31.7.2026, RFA table from 1.8.2026 (B) | `Y2026.Vehicle` |
| PIT (1.x) | changed (B): income tax unchanged (reviewer R6 na pit); employee MSD at N$12 500 (reviewer R6 na 2; builder B7) | `Y2026.Pit` |
| 2200 MSD employer | changed (A): ceiling N$11 000 to February, N$12 500 from 1.3.2026 (GN 236 of 2026; builder B7) | `Y2026.Social` |
| 5121 excise | changed (A): GN 111 of 2026 amounts from 25.2.2026 (beer, unfortified wine, whisky, cigarettes; builder B7) | `Y2026.Consumption` |
| VAT, normal tax and non-resident withholding, stamp and transfer duties, VET levies, customs | unchanged (B): .same (reviewer R6 na 0, 3-6, 9, 10, 12-14; builder B7) | |
| land tax (1), ECF (7) | not modelled in 2025 (grade C): nothing to carry | |
-/

namespace NaGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  -- 2025 fix (2026-11-22): the 2025 model now has this family (GN 191 of 2023); the 2026 dated family replaces it
  | "5200 annual motor vehicle licence fees" => .replace NaGlobal.Y2026.vehicleFamilies26
  | "5111 Value-Added Tax" => .same "Reviewer R6 (B): the Legal Assistance Centre lists of every Namibian Government Gazette of 2025 and 2026 (read 23.11.2026, to Gazette No. 9067) show as Acts only Acts 1-5 of 2025 (NSFAF Amendment, Appropriation, Judiciary Amendment, Roads, Appropriation Amendment) and Act 1 of 2026 (Appropriation); tax notices only VAT interest-rate determinations and Customs and Excise Schedule amendments; no VET-levy, ECF, stamp or transfer-duty notice: Value-Added Tax Act 10 of 2000 s. 6 (1) (VAT standard rate): 15 % unchanged (builder B7, B)"
  | "1200 Normal tax on companies" => .replace [Req73Intern17E.family.reuse 2026 "Reviewer R6 (B): the Legal Assistance Centre lists of every Namibian Government Gazette of 2025 and 2026 (read 23.11.2026, to Gazette No. 9067) show as Acts only Acts 1-5 of 2025 (NSFAF Amendment, Appropriation, Judiciary Amendment, Roads, Appropriation Amendment) and Act 1 of 2026 (Appropriation); tax notices only VAT interest-rate determinations and Customs and Excise Schedule amendments; no VET-levy, ECF, stamp or transfer-duty notice: Income Tax Act 24 of 1981 Sch. 4 para. 3 (1) (a) (normal tax on companies): 30 %; Income Tax Act 24 of 1981 ss. 35A, 35B, 45 (withholding on payments to non-residents (management fees, NRST, interest)): as the 2025 model unchanged (builder B7, B)"]
  | "4400 Stamp duty on transfer deeds of immovable property purchased by natural persons (N$10 per N$1 000 above N$600 000)" => .same "Reviewer R6 (B): the Legal Assistance Centre lists of every Namibian Government Gazette of 2025 and 2026 (read 23.11.2026, to Gazette No. 9067) show as Acts only Acts 1-5 of 2025 (NSFAF Amendment, Appropriation, Judiciary Amendment, Roads, Appropriation Amendment) and Act 1 of 2026 (Appropriation); tax notices only VAT interest-rate determinations and Customs and Excise Schedule amendments; no VET-levy, ECF, stamp or transfer-duty notice: Stamp Duties Act 15 of 1993 Sch. 1 item 16 (stamp duty on transfer deeds (natural persons)): as the 2025 model unchanged (builder B7, B)"
  | "4400 Stamp duty on transfer deeds of immovable property purchased by persons other than natural persons (N$12 per N$1 000)" => .same "Reviewer R6 (B): the Legal Assistance Centre lists of every Namibian Government Gazette of 2025 and 2026 (read 23.11.2026, to Gazette No. 9067) show as Acts only Acts 1-5 of 2025 (NSFAF Amendment, Appropriation, Judiciary Amendment, Roads, Appropriation Amendment) and Act 1 of 2026 (Appropriation); tax notices only VAT interest-rate determinations and Customs and Excise Schedule amendments; no VET-levy, ECF, stamp or transfer-duty notice: Stamp Duties Act 15 of 1993 Sch. 1 item 16 (stamp duty on transfer deeds (other persons)): as the 2025 model unchanged (builder B7, B)"
  | "3000 Vocational Education and Training levy (1 % of the annual payroll of employers with a payroll of N$1 000 000 or more)" => .same "Reviewer R6 (B): the Legal Assistance Centre lists of every Namibian Government Gazette of 2025 and 2026 (read 23.11.2026, to Gazette No. 9067) show as Acts only Acts 1-5 of 2025 (NSFAF Amendment, Appropriation, Judiciary Amendment, Roads, Appropriation Amendment) and Act 1 of 2026 (Appropriation); tax notices only VAT interest-rate determinations and Customs and Excise Schedule amendments; no VET-levy, ECF, stamp or transfer-duty notice: Vocational Education and Training Act 1 of 2008 s. 35; GN 67 of 2021 (VET levy 1 % of payroll): 1 % unchanged (builder B7, B)"
  | "3000 VET levy (employer of household wages)" => .same "Reviewer R6 (B): the Legal Assistance Centre lists of every Namibian Government Gazette of 2025 and 2026 (read 23.11.2026, to Gazette No. 9067) show as Acts only Acts 1-5 of 2025 (NSFAF Amendment, Appropriation, Judiciary Amendment, Roads, Appropriation Amendment) and Act 1 of 2026 (Appropriation); tax notices only VAT interest-rate determinations and Customs and Excise Schedule amendments; no VET-levy, ECF, stamp or transfer-duty notice: Vocational Education and Training Act 1 of 2008 s. 35; GN 67 of 2021 (VET levy on household wages): 1 % unchanged (builder B7, B)"
  | "4400 Transfer duty on acquisitions by natural persons (marginal bands, nil to N$600 000)" => .same "Reviewer R6 (B): the Legal Assistance Centre lists of every Namibian Government Gazette of 2025 and 2026 (read 23.11.2026, to Gazette No. 9067) show as Acts only Acts 1-5 of 2025 (NSFAF Amendment, Appropriation, Judiciary Amendment, Roads, Appropriation Amendment) and Act 1 of 2026 (Appropriation); tax notices only VAT interest-rate determinations and Customs and Excise Schedule amendments; no VET-levy, ECF, stamp or transfer-duty notice: Transfer Duty Act 14 of 1993 s. 2 (1) (a) (transfer duty, natural persons (marginal bands)): as the 2025 model unchanged (builder B7, B)"
  | "4400 Transfer duty on acquisitions by persons other than natural persons (12 %)" => .same "Reviewer R6 (B): the Legal Assistance Centre lists of every Namibian Government Gazette of 2025 and 2026 (read 23.11.2026, to Gazette No. 9067) show as Acts only Acts 1-5 of 2025 (NSFAF Amendment, Appropriation, Judiciary Amendment, Roads, Appropriation Amendment) and Act 1 of 2026 (Appropriation); tax notices only VAT interest-rate determinations and Customs and Excise Schedule amendments; no VET-levy, ECF, stamp or transfer-duty notice: Transfer Duty Act 14 of 1993 s. 2 (1) (c) (transfer duty, other persons): as the 2025 model unchanged (builder B7, B)"
  | "5123 customs import duties" => .same "Reviewer R6 (B): WTO IDB applied tariff notified by Namibia for 2026 (member C516, HS 2022) compared row by row with the 2025 notification the model uses: 89 national lines (87 in 2025), 3 MFN and 46 preference rows differ, none of them computed by the model: 1701.99.00 sugar 234.89 -> 436.38 c/kg (specific; not a model line), 3004.90 split into 3004.90.20/.30 at 0 % (the model's 3004.90 line is free), the 46 preference rows are AfCFTA (not a model column); every modelled MFN line and the SACU, EU/UK and EFTA columns unchanged (builder B7, B)"
  | "2200 Maternity Leave, Sick Leave and Death Benefit Fund, employer contribution (0,9 % up to N$11 000 a month)" => .replace [NaGlobal.Y2026.msd26]
  | "5121 Excise duties (SACU common excise tariff, Schedule 1 Part 2)" => .replace [NaGlobal.Y2026.excise26]
  | "6000 Land tax (commercial agricultural land) (reviewer K4)" => .same "reviewer RW1 2026-11-23: Conflict settled. The rate notice is GN 290 of 1.11.2017 (Gazette 6459, read: \"a single farm owned by a Namibian national, 0.40% of the unimproved site value per hectare; ... foreign national, 1.40%\"; +0.25 points for each further farm, schedule to 1.65 % (6th farm, Namibian) and 2.65 % (6th farm, foreign); GN 193 of 2004 repealed). The 0.75 % / 1.75 % in Deloitte 2026 and in the earlier entry are the pre-2017 rates of GN 193/2004; Parliament approved the cut in 2017 (Hon. Dienda contribution, NBC News). Regulations GN 285/2018 leave the rate to s. 76(1)(b) notices; the LAC quarterly index for Oct-Dec 2017 lists GN 290 as the determination, the 2018 indexes list no other, and reviewer R6 screened every Gazette of 2025-26 (no land-tax rate notice), so 0.40 % / 1.40 % applied in 2025 and 2026. Indexes 2019-2024 were not retrievable (grade A for the text, B for no later notice). (reviewer K4)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (NaGlobal.Y2026.Pit.k26.computeWith args c).toJson)
      "Reviewer R6 na pit (B): the Legal Assistance Centre lists of every Government Gazette of 2025 and 2026 (to No. 9067) show no Income Tax amendment Act, so Schedule 4, s. 34A and the retirement cap stand for the year of assessment 1.3.2026-28.2.2027 (the Act not re-read); employee MSD at the maximum basic wage N$12 500 a month (GN 236 of 2026, with effect from 1.3.2026; reviewer R6 na 2, A): Y2026/Pit.lean k26 (builder B7)",
    families := familyYear,
    extra := [],
    absent := [],
    notes := ["Namibia 2026: kernel 2.10.0 dated model; family statuses in NaGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => NaGlobal.K4Attr1.notes26 g ++ NaGlobal.Y2026.vehicleUnsupported26 g ++ Req73Intern17E.unsupported g }

/-- Municipal assessment rates on a home (2 Dec 2026). Local Authorities Act, 1992 (Act No. 23 of 1992) s. 73 (1)
read with s. 76: each local authority council levies a rate on the rateable property in its area on the valuation
shown on the valuation roll. The rates are each council's. Booked here: the Municipality of Windhoek, General Notice
No. 442 of 2026 (Government Gazette No. 8963 of 1 July 2026, lac.org.na, read 2 Dec 2026), «Assessment rate tariffs
for Windhoek - residential», 2026/2027, per dollar of valuation a year: on site value 0.0131651040, on improvement
value 0.0078003241 (monthly 0.0010970920 and 0.0006500270; 2025/2026: 0.0126587538 and 0.0075003116). The site value
is the asset's `landValue`; the rest of the assessed (else market) value is the improvement value. Without
`landValue` the whole value is rated as improvements, the lower of the two rates. The 2026/2027 tariff, in force from
1 July 2026, is booked for twelve months. An asset whose `region` names another local authority is not rated (its
tariff is not held) and is listed. The interim tariff for Brakwater and the extended boundary areas, non-residential
tariffs and pensioner rebates are not applied. -/
def naAssetJson (g : CanonGlobal) (i : Nat) : Lean.Json := (TaxKernel.K.«assets».arr g.raw).toList.getD i Lean.Json.null

def naWindhoek (a : Asset) : Bool := NaGlobal.NaPlace.ofText a.region == NaGlobal.NaPlace.unstated || NaGlobal.NaPlace.ofText a.region == NaGlobal.NaPlace.windhoek || NaGlobal.NaPlace.ofText a.region == NaGlobal.NaPlace.windhoek

def assessmentRates26 : Family :=
  { name := "4100 Municipal assessment rates (Windhoek, residential)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.assets.zipIdx.filterMap fun (a, i) =>
        if a.kind != .home || !naWindhoek a then none else
        let v := pos a.statutoryValue
        let site := min v (pos (TaxKernel.K.«landValue».int (naAssetJson g i)))
        let due := divR .down (site * 131651040 + (v - site) * 78003241) 10000000000
        if due ≤ 0 then none else
        some (flatCharge .propertyRecurrent "Assessment rates (site value 1.3165 %, improvements 0.7800 % a year)" due (event := s!"asset {i + 1}") (level := .local)
          (base := v)
          (statute := "Local Authorities Act 23 of 1992 ss. 73 (1), 76; Municipality of Windhoek General Notice 442 of 2026 (Government Gazette 8963, 1 July 2026): residential, site value 0.0131651040 and improvement value 0.0078003241 per dollar a year")) }

def assessmentNotes26 (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  (if g.assets.any (fun a => a.kind == .home && !naWindhoek a) then
    ["4100 Municipal assessment rates: a home outside Windhoek is not rated (the tariff of its local authority is not held)"] else []) ++
  (if g.assets.any (fun a => a.kind == .home && naWindhoek a) then
    ["4100 Municipal assessment rates: Windhoek residential tariff 2026/2027 for twelve months; site value from the asset's landValue, without it the whole value is rated as improvements (the lower rate)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((assessmentRates26.run [] { id := "h", household := { id := "h" }, assets := [{ kind := .home, value := 2000000 }] } []).map (·.due)) == [15600]

def model : GlobalModel :=
  { NaGlobal.model.forYear plan with
    families := (NaGlobal.model.forYear plan).families ++ [assessmentRates26],
    unsupported := fun args g => (NaGlobal.model.forYear plan).unsupported args g ++ assessmentNotes26 g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (NaGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard NaGlobal.model.families.all fun f => (f.name == "1200 Normal tax on companies") == (f.id == some NaGlobal.FamilyIds.fam1200NormalTaxOnCompanies)
#guard model.families.all fun f => (f.name == "1200 Normal tax on companies") == (f.id == some NaGlobal.FamilyIds.fam1200NormalTaxOnCompanies)
#guard NaGlobal.model.families.all fun f => (f.name == "2200 Maternity Leave, Sick Leave and Death Benefit Fund, employer contribution (0,9 % up to N$11 000 a month)") == (f.id == some NaGlobal.FamilyIds.fam2200MaternityLeaveSickLeaveAndDeathBe)
#guard model.families.all fun f => (f.name == "2200 Maternity Leave, Sick Leave and Death Benefit Fund, employer contribution (0,9 % up to N$11 000 a month)") == (f.id == some NaGlobal.FamilyIds.fam2200MaternityLeaveSickLeaveAndDeathBe)
#guard NaGlobal.model.families.all fun f => (f.name == "3000 VET levy (employer of household wages)") == (f.id == some NaGlobal.FamilyIds.fam3000VetLevyEmployerOfHouseholdWages)
#guard model.families.all fun f => (f.name == "3000 VET levy (employer of household wages)") == (f.id == some NaGlobal.FamilyIds.fam3000VetLevyEmployerOfHouseholdWages)
#guard NaGlobal.model.families.all fun f => (f.name == "3000 Vocational Education and Training levy (1 % of the annual payroll of employers with a payroll of N$1 000 000 or more)") == (f.id == some NaGlobal.FamilyIds.fam3000VocationalEducationAndTrainingLev)
#guard model.families.all fun f => (f.name == "3000 Vocational Education and Training levy (1 % of the annual payroll of employers with a payroll of N$1 000 000 or more)") == (f.id == some NaGlobal.FamilyIds.fam3000VocationalEducationAndTrainingLev)
#guard NaGlobal.model.families.all fun f => (f.name == "4400 Stamp duty on transfer deeds of immovable property purchased by natural persons (N$10 per N$1 000 above N$600 000)") == (f.id == some NaGlobal.FamilyIds.fam4400StampDutyOnTransferDeedsOfImmovab)
#guard model.families.all fun f => (f.name == "4400 Stamp duty on transfer deeds of immovable property purchased by natural persons (N$10 per N$1 000 above N$600 000)") == (f.id == some NaGlobal.FamilyIds.fam4400StampDutyOnTransferDeedsOfImmovab)
#guard NaGlobal.model.families.all fun f => (f.name == "4400 Stamp duty on transfer deeds of immovable property purchased by persons other than natural persons (N$12 per N$1 000)") == (f.id == some NaGlobal.FamilyIds.fam4400StampDutyOnTransferDeedsOfImmovab2)
#guard model.families.all fun f => (f.name == "4400 Stamp duty on transfer deeds of immovable property purchased by persons other than natural persons (N$12 per N$1 000)") == (f.id == some NaGlobal.FamilyIds.fam4400StampDutyOnTransferDeedsOfImmovab2)
#guard NaGlobal.model.families.all fun f => (f.name == "4400 Transfer duty on acquisitions by natural persons (marginal bands, nil to N$600 000)") == (f.id == some NaGlobal.FamilyIds.fam4400TransferDutyOnAcquisitionsByNatur)
#guard model.families.all fun f => (f.name == "4400 Transfer duty on acquisitions by natural persons (marginal bands, nil to N$600 000)") == (f.id == some NaGlobal.FamilyIds.fam4400TransferDutyOnAcquisitionsByNatur)
#guard NaGlobal.model.families.all fun f => (f.name == "4400 Transfer duty on acquisitions by persons other than natural persons (12 %)") == (f.id == some NaGlobal.FamilyIds.fam4400TransferDutyOnAcquisitionsByPerso)
#guard model.families.all fun f => (f.name == "4400 Transfer duty on acquisitions by persons other than natural persons (12 %)") == (f.id == some NaGlobal.FamilyIds.fam4400TransferDutyOnAcquisitionsByPerso)
#guard NaGlobal.model.families.all fun f => (f.name == "5111 Value-Added Tax") == (f.id == some NaGlobal.FamilyIds.fam5111ValueAddedTax)
#guard model.families.all fun f => (f.name == "5111 Value-Added Tax") == (f.id == some NaGlobal.FamilyIds.fam5111ValueAddedTax)
#guard NaGlobal.model.families.all fun f => (f.name == "5121 Excise duties (SACU common excise tariff, Schedule 1 Part 2)") == (f.id == some NaGlobal.FamilyIds.fam5121ExciseDutiesSacuCommonExciseTarif)
#guard model.families.all fun f => (f.name == "5121 Excise duties (SACU common excise tariff, Schedule 1 Part 2)") == (f.id == some NaGlobal.FamilyIds.fam5121ExciseDutiesSacuCommonExciseTarif)
#guard NaGlobal.model.families.all fun f => (f.name == "5200 annual motor vehicle licence fees") == (f.id == some NaGlobal.FamilyIds.fam5200VehicleLicenceFees)
#guard model.families.all fun f => (f.name == "5200 annual motor vehicle licence fees") == (f.id == some NaGlobal.FamilyIds.fam5200VehicleLicenceFees)
end NaGlobal.Y2026

namespace NaGlobal
open TaxKernel TaxKernel.Global

/-- Namibia with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end NaGlobal
