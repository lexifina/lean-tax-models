import SnGlobal.Model
import SnGlobal.Y2026.Consumption

/-!
# Senegal: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: y2026/research/sn.json (research F: REF annexed to the LF 2026 via Internet Archive). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/sn_cfg.json`.
The 4100 and two 2200 source notes use `evidence2026` in `R4/specs/pkgs/sn.json` (owner supplement to the historical research).

| 2025 family | 2026 |
|---|---|
| 5121 tabacs, alcools | changed (Loi 2025-17 via the REF, B; commencement flagged) | Y2026.Consumption |
| every other tax, PIT | unknown (research C) | |
-/

namespace SnGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5121 taxes spécifiques (CGI livre II titre II)" => .replace SnGlobal.Y2026.exciseFamilies26
  | "5111 Taxe sur la valeur ajoutée" =>
    .same "Reviewer R5 (B): Loi 2025-17 (JO 7853, 2.10.2025) read in full amends only CGI arts. 413, 434, 439, 516 and inserts arts. 212 quater/quinquies, 220 ter, 394-399; the PLF 2026 changes no CGI article (art. 19 cashew export duty only); DGID rates page (2.11.2026) lists only Loi 2025-17 and LFI 2025 as recent measures; adopted LFI 2026 not read; CGI arts. 361, 369 not touched. (Reviewer R5; builder B6, B)"
  | "1100 Retenue à la source sur les produits des actions (IRVM)" =>
    .same "Loi 2025-17 (JO 7853, 2.10.2025) read in full: it inserts CGI arts. 212 quater/quinquies (gambling), 220 ter and 394-399 (money transfers) and amends arts. 413, 434, 439 (alcohol, tobacco, other drinks) and 516 (stamp); it does not touch arts. 164-175 (IR, RCM withholding). (Reviewer R5; builder B6, B)"
  | "1100 Retenue à la source sur les intérêts de comptes de dépôt" =>
    .same "Loi 2025-17 (JO 7853, 2.10.2025) read in full: it inserts CGI arts. 212 quater/quinquies (gambling), 220 ter and 394-399 (money transfers) and amends arts. 413, 434, 439 (alcohol, tobacco, other drinks) and 516 (stamp); it does not touch arts. 164-175 (IR, RCM withholding). (Reviewer R5; builder B6, B)"
  | "3000 Contribution forfaitaire à la charge de l'employeur" =>
    .same "Reviewer R5 (B): Loi 2025-17 (JO 7853, 2.10.2025) read in full amends only CGI arts. 413, 434, 439, 516 and inserts arts. 212 quater/quinquies, 220 ter, 394-399; the PLF 2026 changes no CGI article (art. 19 cashew export duty only); DGID rates page (2.11.2026) lists only Loi 2025-17 and LFI 2025 as recent measures; adopted LFI 2026 not read; CGI art. 267 not touched. (Reviewer R5; builder B6, B)"
  | "2200 CSS family benefits 7 % and work accidents 1 % (employer, up to 63 000 F a month)" =>
    .same "APIX, édition janvier 2026, p. 64, and CLEISS, 1 January 2026: same family and risk rates and ceiling. Loi 2026-19, arts. 73–75: branch ceilings and risk rates depend on implementing instruments. Post-Code schedule not verified."
  | "2200 IPRES general pension scheme, employer share (8,4 % up to 432 000 F a month)" =>
    .same "APIX, édition janvier 2026, p. 64, and CLEISS, 1 January 2026: same general pension rate and ceiling. Loi 2026-19, arts. 73 et 212: regulatory ceiling and annual call rate. Post-Code board decision not verified."
  | "4100 Contribution foncière" =>
    .same "DGID, Lois et règlements (2 Nov 2026): « CFPB 5 % Contribution Foncière des Propriétés Bâties ». The ordinary built-property rate is corroborated. The model does not apply primary-residence exemptions. The table does not confirm the 2026 terms of those exemptions or the unbuilt-property schedule. The adopted 2026 finance law (JO 7873) is not a consolidated CGI."
  | "4400 Droit d'enregistrement (ventes d'immeubles)" =>
    .same "Reviewer R5 (B): Loi 2025-17 (JO 7853, 2.10.2025) read in full amends only CGI arts. 413, 434, 439, 516 and inserts arts. 212 quater/quinquies, 220 ter, 394-399; the PLF 2026 changes no CGI article (art. 19 cashew export duty only); DGID rates page (2.11.2026) lists only Loi 2025-17 and LFI 2025 as recent measures; adopted LFI 2026 not read; CGI art. 472 II 1° not touched. (Reviewer R5; builder B6, B)"
  | "4300 Droits de mutation à titre gratuit (successions, donations)" =>
    .same "Reviewer R5 (B): Loi 2025-17 (JO 7853, 2.10.2025) read in full amends only CGI arts. 413, 434, 439, 516 and inserts arts. 212 quater/quinquies, 220 ter, 394-399; the PLF 2026 changes no CGI article (art. 19 cashew export duty only); DGID rates page (2.11.2026) lists only Loi 2025-17 and LFI 2025 as recent measures; adopted LFI 2026 not read; CGI art. 472 I, II 7°, IV 5° not touched. (Reviewer R5; builder B6, B)"
  | "5200 Contribution économique locale (CEL: rental value of premises + value added; replaced the patente in 2019)" =>
    .same "CGI arts. 329–330, 335–338: the 2026 value-added assessment uses the preceding exercise (2025), not 2026 profit. Loi n° 2025-19, art. 3 (JO 7873 du 8 janvier 2026), continues collection of territorial taxes under the laws in force. The rate and cap are standing CGI provisions, not annual index amounts."
  | "5200 Taxe spéciale sur les voitures particulières des personnes morales (annual, by fiscal horsepower; companies only)" =>
    .same "Reviewer R5 (B): Loi 2025-17 (JO 7853, 2.10.2025) read in full amends only CGI arts. 413, 434, 439, 516 and inserts arts. 212 quater/quinquies, 220 ter, 394-399; the PLF 2026 changes no CGI article (art. 19 cashew export duty only); DGID rates page (2.11.2026) lists only Loi 2025-17 and LFI 2025 as recent measures; adopted LFI 2026 not read; CGI arts. 550-554 not touched. (Reviewer R5; builder B6, B)"
  | "5200 Droit de timbre on the registration certificate (carte grise) of a motor vehicle (2 000 F per fiscal horsepower)" =>
    .same "Reviewer R5 (B): Loi 2025-17 (JO 7853, 2.10.2025) read in full amends only CGI arts. 413, 434, 439, 516 and inserts arts. 212 quater/quinquies, 220 ter, 394-399; the PLF 2026 changes no CGI article (art. 19 cashew export duty only); DGID rates page (2.11.2026) lists only Loi 2025-17 and LFI 2025 as recent measures; adopted LFI 2026 not read; CGI art. 524 not touched. (Reviewer R5; builder B6, B)"
  | "1200 impôt sur les sociétés" =>
    .same "Reviewer R5 (B): Loi 2025-17 (JO 7853, 2.10.2025) read in full amends only CGI arts. 413, 434, 439, 516 and inserts arts. 212 quater/quinquies, 220 ter, 394-399; the PLF 2026 changes no CGI article (art. 19 cashew export duty only); DGID rates page (2.11.2026) lists only Loi 2025-17 and LFI 2025 as recent measures; adopted LFI 2026 not read; CGI arts. 16-1, 36, 38-40 not touched.; CGI arts. 173, 202-3, 203, 208 not touched. (Reviewer R5; builder B6, B)"
  | "5123 customs import duties" =>
    .same "WTO IDB applied tariff notified by Senegal for 2026 (HS 2022) read with research_m/idb5.py --year 2026 (cache customs/cache/idb/C686_2026, 73 requests) for the 22 HS6 of the customs pack: all 50 national lines present in both years; every MFN row (50) and preferential row (44) identical to the 2 ... (Reviewer R6; builder B7, B)"
  | "4400 Droit de timbre des quittances (paiements en espèces)" => .same "CGI art. 516 as amended by Loi 2025-17 art. 9 (1 % of the whole cash payment) applies all 2026; reviewer R5: no other 2026 CGI change found (adopted LFI 2026 not read) (kernel maintainer K1)"
  | "4400 Droit de timbre des quittances (reviewer K3)" => .replace [SnGlobal.K3Records13.family26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Reviewer R5 sn pit (B): Loi 2025-17 (JO 7853, 2.10.2025) read in full does not touch CGI arts. 164-175 (IR, RCM withholding); the PLF 2026 holds no CGI change; the DGID rates page (2.11.2026) shows the art. 173-1 barème as in the CGI of January 2025; adopted LFI 2026 not read; the 1.x (SnTax) has no year branch (builder B6)",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "Reviewer R5 (B): CGI (whole code) has no net wealth tax and Loi 2025-17 (JO 7853, 2.10.2025, read in full) creates only gambling and money-transfer levies; the PLF 2026 changes no CGI article; adopted LFI 2026 not read (builder B6, apply_same)" }],
    notes := ["Senegal 2026: kernel 2.10.0 dated model; family statuses in SnGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => SnGlobal.K3Records13.notes26 g ++ SnGlobal.Flows.notes g ++ SnGlobal.celNotes g ++ SnGlobal.Y2026.exciseNotes26 g }

def model : GlobalModel := SnGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (SnGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end SnGlobal.Y2026

namespace SnGlobal
open TaxKernel TaxKernel.Global

/-- Senegal with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end SnGlobal
