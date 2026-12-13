import CaGlobal.Model
import CaGlobal.Y2026.Customs
import CaGlobal.Y2026.Corporate
import CaGlobal.Y2026.Transfers
import CaGlobal.Y2026.Capital
import CaGlobal.Y2026.PitLine
import CaGlobal.Y2026.Social
import CaGlobal.Y2026.CompanySocial
import CaGlobal.Y2026.Consumption
import CaGlobal.Y2026.Excise
import CaGlobal.Y2026.Req03QuebecAbatement
import CaGlobal.Y2026.Req84NsIndexation
import CaGlobal.FamilyIds

/-!
# Canada: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/ca.json` (Justice Laws consolidations current to 2026-10-29; ETA and ITA XML re-read by builder 2: y2026/build/b2/ca_s3/law/). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ca_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | changed (B) | federal s. 117 (2) 14 %, s. 117.1 factor 0.020; EI 2026, Ontario brackets/surtax/BPA (B); CPP YMPE, other Ontario amounts at 2025 values |
| GST/HST (Ontario) | unchanged (B) | ETA s. 165, Sch. VIII |
| 1200 federal CIT, Part XIII | kept (filter), Ontario CIT dropped C | ITA 123, 123.4, 124, 125, 212 |
| capital gains (stacked on the 1.x PIT), excises, customs, EHT, LTT, MLTT, property tax | unknown | |
| 2200 employer EI | changed (Y2026/Social.lean): 1.4 x 1.63 % to 68,900; employer CPP C (YMPE not read) | EI Act s. 68, ESDC |
-/

namespace CaGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((CaGlobal.model0.families.filter fun f => ["1200 federal and Ontario CIT, Part XIII"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Ontario"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def repeatRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j
def repeatInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := repeatRaw g.raw, household := { g.household with year := 2025, raw := repeatRaw g.household.raw } }

def repeatCompanySsc : Family := CaGlobal.Y2026.CompanySocial.family

def familyYear (n : String) : FamilyYear :=
  match n with
  | "5121 federal tobacco and alcohol duties" => .replace [Consumption.dutyF26]
  | "GST/HST (Ontario)" =>
    .same "ETA s. 165 (1) 5 % and s. 165 (2) with Schedule VIII 'Ontario 8%' in the Justice Laws consolidation current to 2026-10-29 (B: the zero-rating and exempt schedules not re-read)"
  | "2200 employer CPP and EI" => .replace (CaGlobal.Y2026.Social.families ++ [repeatCompanySsc])
  | "2200 WSIB premiums" => .replace [CaGlobal.Y2026.Social.wsibF26]
  | "1200 federal and Ontario CIT, Part XIII" =>
    .replace CaGlobal.Y2026.Corporate.families
  | "3000 Ontario Employer Health Tax" =>
    .same "Employer Health Tax Act current consolidation (e-Laws Word download, in force from 27.11.2025): rate table up to 1.95 % above $400,000 (notes end 2013) and exemption amount $1,000,000 for 2020-2028 (“A” (c) of the exemption formula) unchanged; the 2025 amendments (2025, c. 10, Sched. 4; c. 15, S ... (Reviewer H6; bulk builder, A)"
  | "4400 Ontario land transfer tax" =>
    .same "Land Transfer Tax Act current consolidation (e-Laws Word download, in force from 24.4.2026): s. 2 (1) (a) 0.5/1/1.5/2 % bands at $55,000, $250,000, $400,000 and (b) +0.5 % above $2,000,000 for one or two single family residences (2016, c. 37, Sched. 13); (Reviewer H6; bulk builder, B)"
  | "5121 excises" => .replace CaGlobal.Y2026.Excise.families
  | "5123 customs import duties (Customs Tariff)" =>
    .replace CaGlobal.Y2026.Customs.families
  | "4400 Ontario Non-Resident Speculation Tax" =>
    .same "Land Transfer Tax Act (Ont.) s. 2 (2.1) & O. Reg. 182/17: 25 % rate effective 25 Oct 2022, unchanged in 2026 (Ontario Ministry of Finance, updated 2026-05-04)"
  | "4400 Toronto Municipal Land Transfer Tax" =>
    .replace CaGlobal.Y2026.Transfers.mlttFamilies
  | "4400 Toronto Municipal Non-Resident Speculation Tax" =>
    .same "City of Toronto Council item 2024.EX11.1: 10 % MNRST effective 1 Jan 2025, unchanged in 2026 (City of Toronto MLTT/MNRST Rates page, modified 2026-04-07)" 
  | "4100 Toronto property tax (residential)" =>
    .replace CaGlobal.Y2026.Transfers.propFamilies
  | "1100 minimum tax (declared ordinary return)" => .replace [CaGlobal.MinimumTax.family (fun args c => pitLine26 args c.raw)]
  | "1100 capital income and gains (all disposals) stacked on the 1.x model" =>
    .replace CaGlobal.Y2026.Capital.families
  | "5112 Retail sales tax (Ontario RST on insurance premiums) (reviewer G2)" => .replace [CaGlobal.G2Vat12.family26]
  | "4300 Estate administration tax (Ontario) (reviewer Y2)" => .same "NEEDS25 (reviewer RW2): RW2: Estate Administration Tax Act, 1998 (Ontario) s. 2 (6): $15 for each $1,000 or part by which the estate exceeds $50,000; nil when the estate is $50,000 or less; consolidation from 16.5.2024 unchanged through 2025 and 2026. (reviewer Y2)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "ITA s. 117 (2) 14 % after 2025 and s. 117.1 factor 0.020 (RESEARCH_ERRATA ca pit, A): federal brackets, BPA, CEA, age amount, CWB indexed; EI 1.63 % / MIE 68,900 (ESDC, A); Ontario brackets 53,891 / 107,785, surtax 5,818 / 7,446, BPA 12,989 (secondary, B); CPP YMPE / YAMPE and Ontario credit amounts read for 2026 (CRA annual tables/TD1ON/T4127); RRSP dollar limit $33,810 (ITA146(1), CRA2026-10-28); OCB/OSTC payment-year and RRSP prior-income/room conventions remain; owner provenance: owners/CA/FIXES.md",
    families := familyYear,
    extra := [CaGlobal.Y2026.Req03QuebecAbatement.family, CaGlobal.Y2026.Req84NsIndexation.family],
    absent := [],
    notes := ["Canada 2026: kernel 2.10.0 dated model; family statuses in CaGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => CaGlobal.Y2Estate22.notes26 g ++ CaGlobal.G2Vat12.notes26 g ++ CaGlobal.Consumption.dutyNotes g ++ CaGlobal.Corporate.unsupported args g ++ CaGlobal.Y2026.Social.unsupported args g ++ CaGlobal.Y2026.CompanySocial.unsupported g ++ CaGlobal.Y2026.Excise.unsupported26 g ++ (CaGlobal.Y2026.Customs.customsUnknown26 g ++ CaGlobal.Y2026.Corporate.unsupported26 g ++ CaGlobal.Y2026.Transfers.unsupported26 g ++ CaGlobal.Capital.unsupported args g ++ CaGlobal.MinimumTax.unsupported g) ++ CaGlobal.Y2026.Req03QuebecAbatement.unsupported g ++ CaGlobal.Y2026.Req84NsIndexation.unsupported g }

def model : GlobalModel := CaGlobal.Cover.wrapModel 2026 (CaGlobal.model0.forYear plan)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (CaGlobal.model0.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard CaGlobal.model0.families.all fun f => (f.name == "1100 capital income and gains (all disposals) stacked on the 1.x model") == (f.id == some CaGlobal.FamilyIds.fam1100CapitalIncomeAndGainsAllDisposals)
#guard model.families.all fun f => (f.name == "1100 capital income and gains (all disposals) stacked on the 1.x model") == (f.id == some CaGlobal.FamilyIds.fam1100CapitalIncomeAndGainsAllDisposals)
#guard CaGlobal.model0.families.all fun f => (f.name == "1200 federal and Ontario CIT, Part XIII") == (f.id == some CaGlobal.FamilyIds.fam1200FederalAndOntarioCitPartXiii)
#guard model.families.all fun f => (f.name == "1200 federal and Ontario CIT, Part XIII") == (f.id == some CaGlobal.FamilyIds.fam1200FederalAndOntarioCitPartXiii)
#guard CaGlobal.model0.families.all fun f => (f.name == "4400 Ontario land transfer tax") == (f.id == some CaGlobal.FamilyIds.fam4400OntarioLandTransferTax)
#guard model.families.all fun f => (f.name == "4400 Ontario land transfer tax") == (f.id == some CaGlobal.FamilyIds.fam4400OntarioLandTransferTax)
-- provenance: property (L057 reviewer D17: on the base and year models, the typed id read in BcTransfer.select / select26 selects exactly the families its printed name did)
#guard CaGlobal.model0.families.all fun f => (f.name == "4400 Toronto Municipal Land Transfer Tax") == (f.id == some CaGlobal.FamilyIds.fam4400TorontoMunicipalLandTransferTax)
#guard model.families.all fun f => (f.name == "4400 Toronto Municipal Land Transfer Tax") == (f.id == some CaGlobal.FamilyIds.fam4400TorontoMunicipalLandTransferTax)
#guard CaGlobal.model0.families.any (·.id == some CaGlobal.FamilyIds.fam4400TorontoMunicipalLandTransferTax) && model.families.any (·.id == some CaGlobal.FamilyIds.fam4400TorontoMunicipalLandTransferTax)
end CaGlobal.Y2026

namespace CaGlobal
open TaxKernel TaxKernel.Global

/-- Canada with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end CaGlobal
