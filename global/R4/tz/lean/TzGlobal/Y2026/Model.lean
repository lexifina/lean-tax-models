import TzGlobal.Model
import TzGlobal.Y2026.Consumption
import TzGlobal.Y2026.Corporate
import TaxKernel.Keys
import TaxKernel.KeyRead
import TzGlobal.FamilyIds

/-!
# Tanzania: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/tz.json` (research F: Finance Act 2026 via Internet Archive). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/tz_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unchanged (A; NSSF B) | `.same` |
| 5121 excise | changed from 1.7.2026 (FA 2026 s. 10, A) | `Y2026.Consumption` |
| 1200 CIT + non-resident WHT | minimum 1 % whole year; WHT unchanged for modelled kinds (B) | `Y2026.Corporate` |
| VAT, stamp duties, MV, NSSF, SDL, dividend/interest WHT | unchanged | `.same` |
| WCF, customs | unknown | |
-/

namespace TzGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Value Added Tax" =>
    .same "VAT Act Cap. 148 s. 5 (1) 18 %: Finance Act 2026 (No. 2 of 2026, in force 1.7.2026; TRA PDF via Internet Archive 22.7.2026, read by research F) Part XXVI (ss. 91-97) leaves s. 5 (1); s. 91 rewrites only the s. 5 (5) withholding-agent share (not modelled) (B)"
  | "4400 Stamp duty on conveyances on sale (immovable property)" =>
    .same "Stamp Duty Act Cap. 189 Schedule item 22 (a)-(b): Finance Act 2026 (No. 2 of 2026, in force 1.7.2026; TRA PDF via Internet Archive 22.7.2026, read by research F) s. 69 amends items 11, 13, 20, 22 (c), 44, 59 only (A)"
  | "4400 Stamp duty on transfers of shares (unlisted)" =>
    .same "Stamp Duty Act Cap. 189 Schedule item 61: untouched by Finance Act 2026 (No. 2 of 2026, in force 1.7.2026; TRA PDF via Internet Archive 22.7.2026, read by research F) s. 69 (A)"
  | "5200 Motor vehicle charges on first registration (licence fee by engine capacity, registration tax; HIV Response Levy from 1 July 2025 grade C)" =>
    .same "Motor Vehicle (Tax on Registration and Transfer) Act First Schedule para 3 (a): Finance Act 2026 (No. 2 of 2026, in force 1.7.2026; TRA PDF via Internet Archive 22.7.2026, read by research F) s. 57 changes only the TZS 95 000 of para 4 (A)"
  | "2200 NSSF statutory contribution, employer's part (10 %)" =>
    .same "NSSF Act Cap. 50 First Schedule 10 %: Finance Act 2026 (No. 2 of 2026, in force 1.7.2026; TRA PDF via Internet Archive 22.7.2026, read by research F) has no NSSF Act part; other 2026 acts not checked (B)"
  | "3000 Skills and Development Levy (3,5 % of gross monthly emoluments)" =>
    .same "VET Act Cap. 82 s. 14 3,5 %: Finance Act 2026 (No. 2 of 2026, in force 1.7.2026; TRA PDF via Internet Archive 22.7.2026, read by research F) s. 98 amends only the s. 19 (1) (a) exemption wording (A)"
  | "1100 Final withholding tax on dividends to resident individuals (10 %)" =>
    .same "ITA Cap. 332 First Schedule para 4 (b) (i) 10 %: untouched by Finance Act 2026 (No. 2 of 2026, in force 1.7.2026; TRA PDF via Internet Archive 22.7.2026, read by research F) s. 27 (A)"
  | "1100 Final withholding tax on interest to resident individuals (10 %)" =>
    .same "ITA Cap. 332 First Schedule para 4 (b) (ii) 10 %: untouched by Finance Act 2026 (No. 2 of 2026, in force 1.7.2026; TRA PDF via Internet Archive 22.7.2026, read by research F) s. 27 (A)"
  | "5121 excise duty (Cap. 147 Fourth Schedule, FA 2025)" => .replace TzGlobal.Y2026.exciseFamilies26
  | "1200 corporate income tax" => .replace TzGlobal.Y2026.corporateFamilies26
  | "2200 Workers Compensation Fund contribution, private-sector employer (0,5 %)" =>
    .same "WCF contribution 0.5 % for private-sector employers as for 2025 (WCF site, Internet Archive 21.7.2026) (reviewer M5, B)"
  | "5123 customs import duties" =>
    .same "EAC CET: the URA FY 2026/27 booklet's EAC FY 2026/27 decisions touch no modelled line (reviewer M5, B)"
  | _ => .unknown

/-- Non-resident employee, 2026. TRA, Taxes and Duties at a Glance 2025/2026 (official secondary; the Act's text is
not held): "Remunerations paid to a non-resident employee of a resident employer is subject to withholding tax of
15%."; "The total income of non-resident individual is chargeable at the rate of 30%"; "A non-resident individual
whose income for the year of income consists exclusively of income from employment is exempted to file a return of
income." A single adult with `resident = false` and no business, pension or taxable gain pays 15 % of wages, final;
otherwise (a couple, or other ordinary income: the 30 % rule and the credit for the 15 % are not resolved) the
resident computation is kept and flagged. -/
def nrEmploymentRate : Int := 1500

def adultNonResident (j : Lean.Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«resident».name with | .ok (.bool false) => true | _ => false

def pit26 (c : HouseholdLine) : Out :=
  let o := TzTax.out c
  let js := TaxKernel.K.«adults».arr c.raw
  let nr (i : Nat) : Bool := match js[i]? with | some j => adultNonResident j | none => false
  if !((List.range c.adults.length).any nr) then o else
  match c.adults with
  | [a] =>
    if a.selfEmployment == 0 && a.pension == 0 && c.capitalGains ≤ 0 then
      let t := divR .down (nrEmploymentRate * pos a.wages) BP
      let u := o.unsupported ++ ["non-resident employee: 15 % final withholding on wages (TRA 2025/26 guide); NSSF kept"]
      { o with incomeTax := t, unsupported := u }
    else { o with unsupported := o.unsupported ++ ["non-resident individual with income other than employment: 30 % rate not applied (credit for the 15 % withholding not resolved)"] }
  | _ => { o with unsupported := o.unsupported ++ ["non-resident adult in a couple: 15 % / 30 % non-resident rates not applied"] }

def rawNR : Lean.Json := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("resident", Lean.Json.bool false)]])]
def hNR : HouseholdLine := { id := "n", adults := [{ age := 40, wages := 12000000 }], raw := rawNR }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (pit26 hNR).incomeTax = 1800000

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (pit26 c).toJson) "ITA Cap. 332 First Schedule para 1 (1) (resident individual rates): untouched by Finance Act 2026 (No. 2 of 2026, in force 1.7.2026; TRA PDF via Internet Archive 22.7.2026, read by research F) Part IX (A); NSSF 10 % employee share unchanged (no NSSF Act part in FA 2026, B); year of income = calendar year 2026",
    families := familyYear,
    absent := [],
    notes := ["Tanzania 2026: kernel 2.10.0 dated model; family statuses in TzGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => TzGlobal.consumptionNotes g ++ TzGlobal.otherNotes g ++ TzGlobal.Y2026.corporateNotes26 g }

/-- Property rate on a building (2 Dec 2026). Local Government Authorities (Rating) Act, Cap. 289 s. 16 (1), flat
amounts per building in city, municipal, town and district council areas, as amended by the Finance Act, 2021
(twelve thousand / sixty thousand) and by the Finance Act, 2023 (No. 7 of 2023) s. 38 (a): «deleting the words
"twelve thousand" wherever they appear in paragraphs (a) and (b) and substituting for them the words "eighteen
thousand"; and ... "sixty thousand" ... "ninety thousand"» (tra.go.tz, read 2 Dec 2026; the Finance Acts 2024, 2025
and 2026 do not change the amounts): eighteen thousand shillings for an ordinary building, ninety thousand
shillings for each storey in a storey building. A `home` or `realEstate` asset is one ordinary building; a storey
building states its storeys in the asset's `tzStoreys` (two or more: ninety thousand shillings each). The exemptions
of the Act are not applied. -/
def tzAssetJson (g : CanonGlobal) (i : Nat) : Lean.Json := (TaxKernel.K.«assets».arr g.raw).toList.getD i Lean.Json.null

def propertyRate26 : Family :=
  { name := "4100 Property rate (per building)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      g.assets.zipIdx.filterMap fun (a, i) =>
        if !(a.kind == .home || a.kind == .realEstate) then none else
        let st := TaxKernel.K.«tzStoreys».int (tzAssetJson g i)
        let due := if st ≥ 2 then 90000 * st else 18000
        some (flatCharge .propertyRecurrent (if st ≥ 2 then "Property rate (storey building, per storey)" else "Property rate (ordinary building)") due
          (event := s!"asset {i + 1}") (level := .local) (base := a.statutoryValue)
          (statute := "Local Government Authorities (Rating) Act Cap. 289 s. 16 (1) as amended by the Finance Act 2023 s. 38: 18,000 shillings an ordinary building, 90,000 shillings each storey of a storey building")) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((propertyRate26.run [] { id := "h", household := { id := "h" }, assets := [{ kind := .home, value := 100000000 }] } []).map (·.due)) == [18000]

def model : GlobalModel :=
  { TzGlobal.model.forYear plan with
    families := (TzGlobal.model.forYear plan).families ++ [propertyRate26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (TzGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard TzGlobal.model.families.all fun f => (f.name == "statutory corrections (household heads)") == (f.id == some TzGlobal.FamilyIds.statutoryCorrectionsHouseholdHeads)
#guard model.families.all fun f => (f.name == "statutory corrections (household heads)") == (f.id == some TzGlobal.FamilyIds.statutoryCorrectionsHouseholdHeads)
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard TzGlobal.model.families.all fun f => (f.name == "3000 Skills and Development Levy (3,5 % of gross monthly emoluments)") == (f.id == some TzGlobal.FamilyIds.fam3000SkillsAndDevelopmentLevy35OfGross)
#guard model.families.all fun f => (f.name == "3000 Skills and Development Levy (3,5 % of gross monthly emoluments)") == (f.id == some TzGlobal.FamilyIds.fam3000SkillsAndDevelopmentLevy35OfGross)
#guard TzGlobal.model.families.all fun f => (f.name == "4400 Stamp duty on conveyances on sale (immovable property)") == (f.id == some TzGlobal.FamilyIds.fam4400StampDutyOnConveyancesOnSaleImmov)
#guard model.families.all fun f => (f.name == "4400 Stamp duty on conveyances on sale (immovable property)") == (f.id == some TzGlobal.FamilyIds.fam4400StampDutyOnConveyancesOnSaleImmov)
#guard TzGlobal.model.families.all fun f => (f.name == "4400 Stamp duty on transfers of shares (unlisted)") == (f.id == some TzGlobal.FamilyIds.fam4400StampDutyOnTransfersOfSharesUnlis)
#guard model.families.all fun f => (f.name == "4400 Stamp duty on transfers of shares (unlisted)") == (f.id == some TzGlobal.FamilyIds.fam4400StampDutyOnTransfersOfSharesUnlis)
#guard TzGlobal.model.families.all fun f => (f.name == "5111 Value Added Tax") == (f.id == some TzGlobal.FamilyIds.fam5111ValueAddedTax)
#guard model.families.all fun f => (f.name == "5111 Value Added Tax") == (f.id == some TzGlobal.FamilyIds.fam5111ValueAddedTax)
-- provenance: property (L057 reviewer D17: on the base and year models, the typed ids read in Consumption/ResidentInterest select exactly the families their printed names did)
#guard TzGlobal.model.families.all fun f => (f.name == "5121 excise duty (Cap. 147 Fourth Schedule, FA 2025)") == (f.id == some TzGlobal.FamilyIds.fam5121ExciseDuty)
#guard model.families.all fun f => (f.name == "5121 excise duty (Cap. 147 Fourth Schedule, FA 2025)") == (f.id == some TzGlobal.FamilyIds.fam5121ExciseDuty)
#guard TzGlobal.model.families.all fun f => (f.name == "1100 Final withholding tax on interest to resident individuals (10 %)") == (f.id == some TzGlobal.FamilyIds.fam1100FinalWhtInterestResidents)
#guard model.families.all fun f => (f.name == "1100 Final withholding tax on interest to resident individuals (10 %)") == (f.id == some TzGlobal.FamilyIds.fam1100FinalWhtInterestResidents)
#guard TzGlobal.model.families.any (·.id == some TzGlobal.FamilyIds.fam5121ExciseDuty) && TzGlobal.model.families.any (·.id == some TzGlobal.FamilyIds.fam1100FinalWhtInterestResidents)
end TzGlobal.Y2026

namespace TzGlobal
open TaxKernel TaxKernel.Global

/-- Tanzania with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end TzGlobal
