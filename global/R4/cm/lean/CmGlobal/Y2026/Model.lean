import CmGlobal.Model
import CmGlobal.Y2026.Property
import CmGlobal.Y2026.Lf2026
import CmGlobal.Y2026.Req39TsrTiers
import CmGlobal.Y2026.Req34StayDeposit
import CmGlobal.Y2026.Req41StampReusePenalty
import CmGlobal.Y2026.Req43CitInstalment
import CmGlobal.Y2026.Req63Book3LocalIgs
import CmGlobal.Y2026.Req66Book3C37C38
import CmGlobal.Y2026.Req96WritCopyFormatFine
import CmGlobal.Y2026.FamilyBenefits
import CmGlobal.FamilyIds

/-!
# Cameroon: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/cm.json` (loi de finances 2026, DGI circular). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/cm_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | same (A): CGI edition officielle 2026 arts. 29, 34, 69-71, C 86, Loi 77-10 as the 1.x; CNPS employee 4.2 % B (reviewer R4 cm pit; builder B5) |
| 4100 taxe fonciere | changed: 0,2 % / 0,3 % slices above 500 M / 1 000 M F | `Y2026.Property` |
| 5120 taxe environnementale; 1200 TSR tiers, administered-margin minimum | CGI 2026 art. 228 septies-decies; art. 225 ter 10 % / 3 % on the payment's tsrTier; art. 21 (1) c., 22 (2), 23 | `Y2026.Lf2026` |
| VAT, excise, IS, IRCM, succession, gifts, stamp, registration, timbre automobile | unchanged (LF 2026 circular, B) |
| patente, CFC/FNE, CNPS | unknown |
-/

namespace CmGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Taxe sur la valeur ajoutée + centimes additionnels communaux" =>
    .same "LF 2026 (DGI circular, B): 17,5 % + CAC (19,25 %) unchanged; the new 10 % rate on social-housing operations (CGI art. 142 (3)) is not modelled (no input)"
  | "5121 droit d'accises (CGI art. 142)" =>
    .same "LF 2026 (DGI circular, B): tobacco excise rates not touched (changes only for digital bouquets, local wines/spirits, imported alcohol mixes, clean-energy vehicles)"
  | "1200 impôt sur les sociétés" => .replace CmGlobal.Y2026.Req39TsrTiers.corporate26WithoutTsr
  | "4300 Droits de mutation par décès (progressive 2 / 3 / 5 %)" =>
    .same "LF 2026 (DGI circular, B): no succession-duty measure"
  | "4300 Droits de mutation entre vifs à titre gratuit (5 / 10 / 20 % by relationship)" =>
    .same "LF 2026 (DGI circular, B): no gift-duty measure"
  | "4400 Droit de timbre gradué on the land title of an immovable bought (25 000 to 400 000 F by value)" =>
    .same "LF 2026 (DGI circular, B): no stamp-duty measure"
  | "5200 Droit de timbre automobile (annual, by fiscal horsepower; vehicles other than public transport)" =>
    .same "LF 2026 (DGI circular, B): no droit de timbre automobile measure"
  | "1100 IRCM on dividends (15 % final + 10 % communal additional centimes)" =>
    .same "LF 2026 (DGI circular, B): IRCM 15 % + CAC on dividends not among the changes"
  | "1100 IRCM on interest (15 % final + 10 % CAC)" =>
    .same "LF 2026 (DGI circular, B): IRCM rate unchanged (art. 111 (2) extends an exemption for certain bonds, not modelled)"
  | "4400 Registration duty on transfers of urban built property (intermediate rate 10 %)" =>
    .same "LF 2026 (DGI circular, B): no registration-duty measure"
  | "4400 Registration duty on transfers of urban unbuilt land (average rate 5 %)" =>
    .same "LF 2026 (DGI circular, B): no registration-duty measure"
  | "5200 Contribution des patentes (rate on turnover by enterprise size, with floor and cap)" =>
    .same "CGI official edition 2026 (DGI, 15.5.2026) art. C 13 identical to the 2024 edition; LF 2026 patente changes (C 10 (2), C 11 (9), C 15-7) touch no modelled parameter (reviewer M5, A; entry B)"
  | "3000 Employer contributions to the Crédit Foncier (1,5 %) and the Fonds National de l'Emploi (1 %)" =>
    .same "CFC/FNE law art. 6 and CGI official edition 2026 (DGI, 15.5.2026) identical to the 2024 edition (reviewer M5, A; entry B)"
  | "2200 CNPS family benefits, employer (7 % up to 750 000 F a month)" =>
    .same "PwC Cameroon corporate other taxes (Last reviewed 14.8.2026): employer and employee contribute to the CNPS at 11.2 % and 4.2 %, base capped at XAF 750,000 a month; industrial accidents 1.75 %, 2.5 % or 5 % by risk group. (Reviewer R13; builder B13, B)"
  | "2200 CNPS old-age, invalidity and death pensions, employer share (4,2 % up to 750 000 F a month)" =>
    .same "PwC Cameroon corporate other taxes (Last reviewed 14.8.2026): employer and employee contribute to the CNPS at 11.2 % and 4.2 %, base capped at XAF 750,000 a month; industrial accidents 1.75 %, 2.5 % or 5 % by risk group. (Reviewer R13; builder B13, B)"
  | "2200 CNPS work accidents and occupational diseases, employer (1,75 %, risk group A)" =>
    .same "PwC Cameroon corporate other taxes (Last reviewed 14.8.2026): employer and employee contribute to the CNPS at 11.2 % and 4.2 %, base capped at XAF 750,000 a month; industrial accidents 1.75 %, 2.5 % or 5 % by risk group. Work accidents group A 1.75 % (B 2.5 %, C 5 %): as modelled. (Reviewer R13; builder B13, B)"
  | "4100 Taxe sur la propriété foncière (0,1 % of the declared value of land and buildings)" => .replace CmGlobal.Y2026.families26
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Reviewer R4 cm pit (A): CGI edition officielle 2026 (impots.cm PDF of 15.5.2026, updated to 1.1.2026, LF 2026 included; world/B08-central-africa-fr/cm/law/cgi2026.pdf) gives art. 69 (10/15/25/35 %), art. 29 abattement 500 000, art. 34 frais 30 % capped 4 800 000, art. 70, art. 71 CAC 10 %, Loi 77-10 CFC 1 %, the RAV table and art. C 86 TDL as the 1.x model; LF 2026 IRPP changes (ride-hailing drivers, 35 % abattement on exceptional income, rent withholding 10 %) are outside the modelled cases; employee CNPS 4.2 % (Decret 2016/072) B (builder B5)",
    families := familyYear,
    extra := [CmGlobal.Y2026.Lf2026.envTaxFamily, CmGlobal.Y2026.Req34StayDeposit.family, CmGlobal.Y2026.Req41StampReusePenalty.family, CmGlobal.Y2026.Req39TsrTiers.family, CmGlobal.Y2026.Req43CitInstalment.family, CmGlobal.Y2026.Req63Book3LocalIgs.family, CmGlobal.Y2026.Req66Book3C37C38.family, CmGlobal.Y2026.Req96WritCopyFormatFine.family],
    absent := [{ oecd := .wealth, why := "CGI edition officielle 2026 (DGI, updated to 1.1.2026, full text held): no tax on net wealth (full-text search impot sur la fortune / patrimoine net: none); not levied in 2026, as in 2025. (builder B13)" }],
    notes := ["Cameroon 2026: kernel 2.10.0 dated model; family statuses in CmGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => CmGlobal.consumptionNotes g ++ CmGlobal.Y2026.propertyOwnerNotes g
      ++ CmGlobal.shareholderInterestNotes g ++ CmGlobal.Y2026.Lf2026.unsupported g ++ CmGlobal.Y2026.Req34StayDeposit.unsupported g ++ CmGlobal.Y2026.Req41StampReusePenalty.unsupported g ++ CmGlobal.Y2026.Req39TsrTiers.unsupported g ++ CmGlobal.Y2026.Req43CitInstalment.unsupported g ++ CmGlobal.Y2026.Req63Book3LocalIgs.unsupported g ++ CmGlobal.Y2026.Req66Book3C37C38.unsupported g ++ CmGlobal.Y2026.Req96WritCopyFormatFine.unsupported g } -- CGI art. 7B: report the uncomputed shareholder-interest conditions in 2026.

def model : GlobalModel := (CmGlobal.model.forYear plan).withBenefits [CmGlobal.Y2026.FamilyBenefits.rule]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (CmGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard CmGlobal.model.families.all fun f => (f.name == "1200 impôt sur les sociétés") == (f.id == some CmGlobal.FamilyIds.fam1200ImpotSurLesSocietes)
#guard model.families.all fun f => (f.name == "1200 impôt sur les sociétés") == (f.id == some CmGlobal.FamilyIds.fam1200ImpotSurLesSocietes)
end CmGlobal.Y2026

namespace CmGlobal
open TaxKernel TaxKernel.Global

/-- Cameroon with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end CmGlobal
