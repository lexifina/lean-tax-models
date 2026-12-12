import CiGlobal.Model
import CiGlobal.Y2026.Property
import CiGlobal.Y2026.Consumption

/-!
# Cote d'Ivoire: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: y2026/research/ci.json (research F: projet d'annexe fiscale 2026 via Internet Archive). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ci_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unchanged (B; CNPS employee flagged) | .same |
| VAT, BIC, vignette, owner-occupied IPF, transfer duty, IRVM, IRC, successions | unchanged (B) | .same |
| IPF built rented | changed (B): individuals 9 % kept; companies 11 % / 13 % (annexe fiscale 2026 art. 18, 34, projet) listed C | `Y2026.Property` |
| IPF unbuilt (art. 34 cap needs the 2024 assessment), employer contributions, CNPS | unknown | |
| Cigarette excise declared legal base | domestic 2026 branch (enacted art. 26), imported origin/base pending | `Y2026.Consumption` |
-/

namespace CiGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Taxe sur la valeur ajoutée" =>
    .same "CGI 18 % / 9 % not amended (arts. 5, 18, 38 change scope and deductions only): Projet d'annexe fiscale 2026 (DGBF upload 12/2025, Internet Archive 20260813; capture cut at 5 MB, the note de presentation listing all 41 articles complete); enacted LF n. 2025-987 (19.12.2025) not read (research F, B)"
  | "1200 Impôt sur les bénéfices industriels et commerciaux (sociétés)" =>
    .same "BIC 25 % not amended (arts. 7, 23, 25, 35, 39); art. 37 reinsurance and art. 33 online-platform profits tax not in the model: Projet d'annexe fiscale 2026 (DGBF upload 12/2025, Internet Archive 20260813; capture cut at 5 MB, the note de presentation listing all 41 articles complete); enacted LF n. 2025-987 (19.12.2025) not read (research F, B)"
  | "5200 Taxe sur les véhicules à moteur (vignette: annual, by power and age)" =>
    .same "no article on the vignette: Projet d'annexe fiscale 2026 (DGBF upload 12/2025, Internet Archive 20260813; capture cut at 5 MB, the note de presentation listing all 41 articles complete); enacted LF n. 2025-987 (19.12.2025) not read (research F, B)"
  | "4100 Impôt sur le patrimoine foncier, owner-occupied main home (0,5 % of market value)" =>
    .same "art. 34 leaves the 0,5 % owner-occupied rate: Projet d'annexe fiscale 2026 (DGBF upload 12/2025, Internet Archive 20260813; capture cut at 5 MB, the note de presentation listing all 41 articles complete); enacted LF n. 2025-987 (19.12.2025) not read (research F, B)"
  | "4400 Droit de mutation à titre onéreux d'immeubles (4 %)" =>
    .same "only art. 29 touches registration (fixed duty on judicial acts); the 4 % transfer duty is not amended: Projet d'annexe fiscale 2026 (DGBF upload 12/2025, Internet Archive 20260813; capture cut at 5 MB, the note de presentation listing all 41 articles complete); enacted LF n. 2025-987 (19.12.2025) not read (research F, B)"
  | "1100 IRVM on dividends received by individuals (17 %)" =>
    .same "art. 4 sets only valuation methods for IRVM on share disposals; 17 % not amended: Projet d'annexe fiscale 2026 (DGBF upload 12/2025, Internet Archive 20260813; capture cut at 5 MB, the note de presentation listing all 41 articles complete); enacted LF n. 2025-987 (19.12.2025) not read (research F, B)"
  | "1100 Impôt sur le revenu des créances on individuals' bank deposit interest (13,5 %)" =>
    -- CGI V2026 art. 193(2)(b): « Compte courant - Particuliers : 13,5 % »; art. 214 lists savings exemptions.
    -- https://cgici.com/V2026/page-57.html SHA-256 2db366c70fad9501d1e2a236a6456913821ca36abe3843888d847c5da6591cd7.
    .same "CGI V2026 arts. 192(4), 193(2)(b), 214: domestic-bank individual current accounts 13,5 %; DGI-linked V2026 pages 56, 57, 63"
  | "4300 Droits de mutation à titre gratuit (successions and gifts: 1-5 % direct line and spouse after F 100 m; 6-12 % others)" =>
    .same "no article on succession or gift duties: Projet d'annexe fiscale 2026 (DGBF upload 12/2025, Internet Archive 20260813; capture cut at 5 MB, the note de presentation listing all 41 articles complete); enacted LF n. 2025-987 (19.12.2025) not read (research F, B)"
  | "3000 Contributions à la charge des employeurs, local staff (contribution nationale 1,2 %, taxe d'apprentissage 0,4 %, FPC 1,2 %)" =>
    -- CGI 2026 art. 146: "Personnel local"; "Total 2,8 %" (1,2 % + 0,4 % + 1,2 %).
    -- DGI-linked CGI V2026, https://cgici.com/V2026/page-32.html, SHA-256 d86a715fe721106569d38cc96eaaeb363eb33a74b6cf6349db145d8631627941.
    .same "CGI 2026 art. 146 (loi n° 2024-1109 du 18 déc. 2024, annexe fiscale art. 16-3): personnel local total 2,8 %; DGI-linked V2026 page 32"
  | "2200 CNPS old-age insurance, employer share (7,7 % up to the retirement ceiling)" =>
    .same "CNPS communiqué du 11 janvier 2023, citant décret n° 2022-986: plafond retraite 3 375 000 FCFA par mois dès le 1er janvier 2023; SMIG 75 000 en 2025 et 2026 selon les pages gouvernementales datées"
  | "2200 CNPS family benefits 5 %, maternity 0,75 % and work accidents 2 % (employer only, up to 75 000 F a month)" =>
    .same "CNPS communiqué du 11 janvier 2023, citant décret n° 2022-986: plafond des autres branches 75 000 FCFA par mois dès le 1er janvier 2023; SMIG 75 000 en 2025 et 2026 selon les pages gouvernementales datées"
  | "2300 Independent worker social contributions (declared category base)" =>
    -- Arrêté n° 2020-065/MEPS/CAB arts. 4-7: « Artisans 45 000 5 400 »; « Commerçants 30 000 3 600 »;
    -- décret n° 2020-308 art. 6: « fixé à 12% du revenu forfaitaire mensuel déclaré ».
    .same "2025/2026: merchant or artisan declared monthly base and months of affiliation, arrêté 2020-065 arts. 4-7; décret 2020-308 art. 6"
  | "4100 Impôt sur le patrimoine foncier, built property producing rent (9 % of rental value)" => .replace CiGlobal.Y2026.propertyFamilies26
  | "5121 Taxe spécifique sur les boissons et les tabacs" => .replace CiGlobal.Y2026.exciseFamilies26
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "ITS, contribution nationale and IGR: no article of the 2026 annexe fiscale touches them: Projet d'annexe fiscale 2026 (DGBF upload 12/2025, Internet Archive 20260813; capture cut at 5 MB, the note de presentation listing all 41 articles complete); enacted LF n. 2025-987 (19.12.2025) not read (research F, B); CNPS employee contribution 2026 not re-read (kept, flagged)",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "2026-11-23: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, CIV, general government S13, heading 4200, % of GDP): 2022 0.000, 2023 0.000, 2024 0.000; nil (under 0.001 % o ... (builder X3)" }],
    notes := ["Cote d'Ivoire 2026: kernel 2.10.0 dated model; family statuses in CiGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl", "2026 impôt sur le patrimoine foncier des propriétés non bâties not computed: CGI art. 165(1), as amended by annexe fiscale 2026 art. 34(3), limits the amount using the tax issued for 2024, which is absent from this input", "CI 2026 domestic cigarette declared-base charge: CGI arts. 418, 419, 1085, 1133 and enacted fiscal annex art. 26; imported origin/base pending"],
    keepUnsupported := false,
    -- CGI 2026 arts. 34(1), 45 retain the turnover-based business regimes; DGI-linked https://cgici.com/V2026/page-5.html (SHA256 e297ab967de21438bea5740a88b637c960418f472b514d75cedde487f10f8dc9) and page-6.html (SHA256 b3bbeacda64a32a22b7147ea2e077a9f2fdb8024acdc8cd3875a53737e0e296b).
    -- CGI 2026 arts. 193(2)(a,b), 214: an unclassified aggregate interest receipt needs its payer, account kind and savings status before an IRC rate is assessed.
    unsupported := fun args g => CiGlobal.Y2026.propertyNotes26 g ++ CiGlobal.Y2026.exciseNotes26 g ++ CiGlobal.capitalNotes g ++ CiGlobal.selfEmploymentNotes g }

def model : GlobalModel := CiGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (CiGlobal.model.families.filter plan.isUnknown).map (·.name) == ["4100 Impôt sur le patrimoine foncier des propriétés non bâties (1 % of market value)"]
#guard model.year == "2026"

end CiGlobal.Y2026

namespace CiGlobal
open TaxKernel TaxKernel.Global

/-- Cote d'Ivoire with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end CiGlobal
