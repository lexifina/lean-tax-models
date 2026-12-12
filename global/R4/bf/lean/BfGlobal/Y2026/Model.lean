import BfGlobal.Model
import TaxKernel.Global2
import BfGlobal.Y2026.Notes
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Burkina Faso: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/bf.json` (reviewer R5 rows bf pit, 0-2, 5-13, 15-17 unchanged B; bf 4 changed B, not buildable) by builder B6; reviewer R6 rows bf 3 changed A, 14 and 20 unchanged B by builder B7. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/bf_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unchanged (B): IUTS arts. 111-113, IRF 125-126, IRCM 140 not amended by LF 2025-26 (reviewer R5 bf pit) |
| TVA, TSB/tabacs, IS, patentes, TVM, IRCM, IRF, plus-values, TPA, contribution foncière (built), mutations | unchanged (B): .same (reviewer R5 bf 0-2, 5, 7-13, 15, 16) |
| non-resident withholding (BF 3) | changed (A): art. 212 (LFR 2025 art. 6) 20 % kept; 10 % road freight listed, not separable (reviewer R6; builder B7) |
| contribution foncière unbuilt (14), customs (20) | unchanged (B): .same (reviewer R6; builder B7) |
| taxe additionnelle sur les terrains non mis en valeur (LFR 2025 art. 7) | listed, not computed: no plot area, use or zone input (builder B7) |
| CNSS (18) | unknown (grade C) |
-/

namespace BfGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((BfGlobal.model.families.filter fun f => ["5111 Taxe sur la valeur ajoutée", "5200 Contribution des patentes (tableau A fixed duty by turnover + 8 % of rental value)", "5200 Taxe sur les véhicules à moteur (four wheels and more, by fiscal horsepower)", "1100 IRCM on dividends and other income from securities (12,5 %)", "1100 IRCM on interest on deposit and current accounts (25 % halved: 12,5 %)", "1100 Impôt sur les revenus fonciers (18 % / 25 % on monthly rent after a 50 % abatement)", "1100 Taxe sur les plus-values immobilières (10 % of the gain)", "3000 Taxe patronale et d'apprentissage (3 % of wages)", "4100 Contribution foncière, built property used as housing (0,1 % of cadastral value)", "4400 Droit de mutation à titre onéreux d'immeubles (5 %)", "4300 Droits de mutation à titre gratuit (successions and gifts, tariff by bands per degree)", "5121 Taxe sur les boissons et taxe sur les tabacs", "1200 Impôt sur les sociétés", "4100 Contribution foncière, unbuilt property (0,2 % of cadastral value)", "5123 customs import duties"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["CNSS employer contributions (16 %: pensions 8,5 %, occupational risks 1,5 %, family benefits 6 %; ceiling 800 000 F a month)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "6000 Contribution des micro-entreprises (forfait, zone A)" => .replace [BfGlobal.cmeForfait] -- CGI 2026 arts. 533-2/536, pp. 215-216.
  | "6000 Contribution des micro-entreprises (déclaratif, zone A)" => .replace [BfGlobal.cmeDeclarative] -- CGI 2026 arts. 533-1/536, pp. 215-216.
  | "5111 Taxe sur la valeur ajoutée" => .replace ((BfGlobal.model.families.filter (·.name == "5111 Taxe sur la valeur ajoutée")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNSS employer contributions (16 %: pensions 8,5 %, occupational risks 1,5 %, family benefits 6 %; ceiling 800 000 F a month)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Reviewer R5 (B): LF 2026 (loi 021-2025/ALT, JO spécial 1 of 2.1.2026, OCR of all 40 pp.) amends from 1.1.2026 only CGI arts. 62, 207, 221, 239-4, 242-5, 283, 308-2, 310, 329-2, 334-4, 382-1, 428-3, 520, 529, 548, 553-2, 589, 599-1, 614, 757, 772, 794, 800 and Loi 009-2023 arts. 5, 7; LF 2025 amended arts. 49, 75, 139, 153, 199, 206, 207, 213, 215, 221, 222, 299, 307; the adopted LFR 2025 (bill: arts. 122, 212, 279-1 to 279-9, 307, 356, 622, 634-1) not read; CGI art. 317 as rewritten by LF 2025 (loi n° 042-2024/ALT) art. 31 from 1.1.2025 (10 % also on national air transport: reviewer R6 erratum; not separable from the transport line, listed) is not amended by LFR 2025 or LF 2026. (Reviewer R5; builder B6, B)" } })
  | "5200 Contribution des patentes (tableau A fixed duty by turnover + 8 % of rental value)" => .replace ((BfGlobal.model.families.filter (·.name == "5200 Contribution des patentes (tableau A fixed duty by turnover + 8 % of rental value)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNSS employer contributions (16 %: pensions 8,5 %, occupational risks 1,5 %, family benefits 6 %; ceiling 800 000 F a month)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Reviewer R5 (B): LF 2026 (loi 021-2025/ALT, JO spécial 1 of 2.1.2026, OCR of all 40 pp.) amends from 1.1.2026 only CGI arts. 62, 207, 221, 239-4, 242-5, 283, 308-2, 310, 329-2, 334-4, 382-1, 428-3, 520, 529, 548, 553-2, 589, 599-1, 614, 757, 772, 794, 800 and Loi 009-2023 arts. 5, 7; LF 2025 amended arts. 49, 75, 139, 153, 199, 206, 207, 213, 215, 221, 222, 299, 307; the adopted LFR 2025 (bill: arts. 122, 212, 279-1 to 279-9, 307, 356, 622, 634-1) not read; CGI arts. 237, 240-241 not amended. (Reviewer R5; builder B6, B)" } })
  | "5200 Taxe sur les véhicules à moteur (four wheels and more, by fiscal horsepower)" => .replace ((BfGlobal.model.families.filter (·.name == "5200 Taxe sur les véhicules à moteur (four wheels and more, by fiscal horsepower)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNSS employer contributions (16 %: pensions 8,5 %, occupational risks 1,5 %, family benefits 6 %; ceiling 800 000 F a month)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Reviewer R5 (B): LF 2026 (loi 021-2025/ALT, JO spécial 1 of 2.1.2026, OCR of all 40 pp.) amends from 1.1.2026 only CGI arts. 62, 207, 221, 239-4, 242-5, 283, 308-2, 310, 329-2, 334-4, 382-1, 428-3, 520, 529, 548, 553-2, 589, 599-1, 614, 757, 772, 794, 800 and Loi 009-2023 arts. 5, 7; LF 2025 amended arts. 49, 75, 139, 153, 199, 206, 207, 213, 215, 221, 222, 299, 307; the adopted LFR 2025 (bill: arts. 122, 212, 279-1 to 279-9, 307, 356, 622, 634-1) not read; CGI arts. 295-1, 295-5 not amended. (Reviewer R5; builder B6, B)" } })
  | "1100 IRCM on dividends and other income from securities (12,5 %)" => .replace ((BfGlobal.model.families.filter (·.name == "1100 IRCM on dividends and other income from securities (12,5 %)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNSS employer contributions (16 %: pensions 8,5 %, occupational risks 1,5 %, family benefits 6 %; ceiling 800 000 F a month)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Reviewer R5 (B): LF 2026 (loi 021-2025/ALT, JO spécial 1 of 2.1.2026, OCR of all 40 pp.) amends from 1.1.2026 only CGI arts. 62, 207, 221, 239-4, 242-5, 283, 308-2, 310, 329-2, 334-4, 382-1, 428-3, 520, 529, 548, 553-2, 589, 599-1, 614, 757, 772, 794, 800 and Loi 009-2023 arts. 5, 7; LF 2025 amended arts. 49, 75, 139, 153, 199, 206, 207, 213, 215, 221, 222, 299, 307; the adopted LFR 2025 (bill: arts. 122, 212, 279-1 to 279-9, 307, 356, 622, 634-1) not read; CGI art. 140 2) not amended. (Reviewer R5; builder B6, B)" } })
  | "1100 IRCM on interest on deposit and current accounts (25 % halved: 12,5 %)" => .replace ((BfGlobal.model.families.filter (·.name == "1100 IRCM on interest on deposit and current accounts (25 % halved: 12,5 %)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNSS employer contributions (16 %: pensions 8,5 %, occupational risks 1,5 %, family benefits 6 %; ceiling 800 000 F a month)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Reviewer R5 (B): LF 2026 (loi 021-2025/ALT, JO spécial 1 of 2.1.2026, OCR of all 40 pp.) amends from 1.1.2026 only CGI arts. 62, 207, 221, 239-4, 242-5, 283, 308-2, 310, 329-2, 334-4, 382-1, 428-3, 520, 529, 548, 553-2, 589, 599-1, 614, 757, 772, 794, 800 and Loi 009-2023 arts. 5, 7; LF 2025 amended arts. 49, 75, 139, 153, 199, 206, 207, 213, 215, 221, 222, 299, 307; the adopted LFR 2025 (bill: arts. 122, 212, 279-1 to 279-9, 307, 356, 622, 634-1) not read; CGI art. 140 1) not amended. (Reviewer R5; builder B6, B)" } })
  | "1100 Impôt sur les revenus fonciers (18 % / 25 % on monthly rent after a 50 % abatement)" => .replace ((BfGlobal.model.families.filter (·.name == "1100 Impôt sur les revenus fonciers (18 % / 25 % on monthly rent after a 50 % abatement)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNSS employer contributions (16 %: pensions 8,5 %, occupational risks 1,5 %, family benefits 6 %; ceiling 800 000 F a month)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Reviewer R5 (B): LF 2026 (loi 021-2025/ALT, JO spécial 1 of 2.1.2026, OCR of all 40 pp.) amends from 1.1.2026 only CGI arts. 62, 207, 221, 239-4, 242-5, 283, 308-2, 310, 329-2, 334-4, 382-1, 428-3, 520, 529, 548, 553-2, 589, 599-1, 614, 757, 772, 794, 800 and Loi 009-2023 arts. 5, 7; LF 2025 amended arts. 49, 75, 139, 153, 199, 206, 207, 213, 215, 221, 222, 299, 307; the adopted LFR 2025 (bill: arts. 122, 212, 279-1 to 279-9, 307, 356, 622, 634-1) not read; CGI arts. 125-126 not amended. (Reviewer R5; builder B6, B)" } })
  | "1100 Taxe sur les plus-values immobilières (10 % of the gain)" => .replace ((BfGlobal.model.families.filter (·.name == "1100 Taxe sur les plus-values immobilières (10 % of the gain)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNSS employer contributions (16 %: pensions 8,5 %, occupational risks 1,5 %, family benefits 6 %; ceiling 800 000 F a month)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Reviewer R5 (B): LF 2026 (loi 021-2025/ALT, JO spécial 1 of 2.1.2026, OCR of all 40 pp.) amends from 1.1.2026 only CGI arts. 62, 207, 221, 239-4, 242-5, 283, 308-2, 310, 329-2, 334-4, 382-1, 428-3, 520, 529, 548, 553-2, 589, 599-1, 614, 757, 772, 794, 800 and Loi 009-2023 arts. 5, 7; LF 2025 amended arts. 49, 75, 139, 153, 199, 206, 207, 213, 215, 221, 222, 299, 307; the adopted LFR 2025 (bill: arts. 122, 212, 279-1 to 279-9, 307, 356, 622, 634-1) not read; CGI arts. 161-166 not amended. (Reviewer R5; builder B6, B)" } })
  | "3000 Taxe patronale et d'apprentissage (3 % of wages)" => .replace ((BfGlobal.model.families.filter (·.name == "3000 Taxe patronale et d'apprentissage (3 % of wages)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNSS employer contributions (16 %: pensions 8,5 %, occupational risks 1,5 %, family benefits 6 %; ceiling 800 000 F a month)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Reviewer R5 (B): LF 2026 (loi 021-2025/ALT, JO spécial 1 of 2.1.2026, OCR of all 40 pp.) amends from 1.1.2026 only CGI arts. 62, 207, 221, 239-4, 242-5, 283, 308-2, 310, 329-2, 334-4, 382-1, 428-3, 520, 529, 548, 553-2, 589, 599-1, 614, 757, 772, 794, 800 and Loi 009-2023 arts. 5, 7; LF 2025 amended arts. 49, 75, 139, 153, 199, 206, 207, 213, 215, 221, 222, 299, 307; the adopted LFR 2025 (bill: arts. 122, 212, 279-1 to 279-9, 307, 356, 622, 634-1) not read; CGI arts. 228-229 not amended. (Reviewer R5; builder B6, B)" } })
  | "4100 Contribution foncière, built property used as housing (0,1 % of cadastral value)" => .replace ((BfGlobal.model.families.filter (·.name == "4100 Contribution foncière, built property used as housing (0,1 % of cadastral value)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNSS employer contributions (16 %: pensions 8,5 %, occupational risks 1,5 %, family benefits 6 %; ceiling 800 000 F a month)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Reviewer R5 (B): LF 2026 (loi 021-2025/ALT, JO spécial 1 of 2.1.2026, OCR of all 40 pp.) amends from 1.1.2026 only CGI arts. 62, 207, 221, 239-4, 242-5, 283, 308-2, 310, 329-2, 334-4, 382-1, 428-3, 520, 529, 548, 553-2, 589, 599-1, 614, 757, 772, 794, 800 and Loi 009-2023 arts. 5, 7; LF 2025 amended arts. 49, 75, 139, 153, 199, 206, 207, 213, 215, 221, 222, 299, 307; the adopted LFR 2025 (bill: arts. 122, 212, 279-1 to 279-9, 307, 356, 622, 634-1) not read; CGI arts. 270-271, 275-276 not amended. (Reviewer R5; builder B6, B)" } })
  | "4400 Droit de mutation à titre onéreux d'immeubles (5 %)" => .replace ((BfGlobal.model.families.filter (·.name == "4400 Droit de mutation à titre onéreux d'immeubles (5 %)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNSS employer contributions (16 %: pensions 8,5 %, occupational risks 1,5 %, family benefits 6 %; ceiling 800 000 F a month)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Reviewer R5 (B): LF 2026 (loi 021-2025/ALT, JO spécial 1 of 2.1.2026, OCR of all 40 pp.) amends from 1.1.2026 only CGI arts. 62, 207, 221, 239-4, 242-5, 283, 308-2, 310, 329-2, 334-4, 382-1, 428-3, 520, 529, 548, 553-2, 589, 599-1, 614, 757, 772, 794, 800 and Loi 009-2023 arts. 5, 7; LF 2025 amended arts. 49, 75, 139, 153, 199, 206, 207, 213, 215, 221, 222, 299, 307; the adopted LFR 2025 (bill: arts. 122, 212, 279-1 to 279-9, 307, 356, 622, 634-1) not read; CGI arts. 409-410 not amended. Art. 428-3 (public petroleum orders registered gratis) does not touch it. (Reviewer R5; builder B6, B)" } })
  | "4300 Droits de mutation à titre gratuit (successions and gifts, tariff by bands per degree)" => .replace ((BfGlobal.model.families.filter (·.name == "4300 Droits de mutation à titre gratuit (successions and gifts, tariff by bands per degree)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNSS employer contributions (16 %: pensions 8,5 %, occupational risks 1,5 %, family benefits 6 %; ceiling 800 000 F a month)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Reviewer R5 (B): LF 2026 (loi 021-2025/ALT, JO spécial 1 of 2.1.2026, OCR of all 40 pp.) amends from 1.1.2026 only CGI arts. 62, 207, 221, 239-4, 242-5, 283, 308-2, 310, 329-2, 334-4, 382-1, 428-3, 520, 529, 548, 553-2, 589, 599-1, 614, 757, 772, 794, 800 and Loi 009-2023 arts. 5, 7; LF 2025 amended arts. 49, 75, 139, 153, 199, 206, 207, 213, 215, 221, 222, 299, 307; the adopted LFR 2025 (bill: arts. 122, 212, 279-1 to 279-9, 307, 356, 622, 634-1) not read; CGI art. 478 not amended. (Reviewer R5; builder B6, B)" } })
  | "5121 Taxe sur les boissons et taxe sur les tabacs" => .replace ((BfGlobal.model.families.filter (·.name == "5121 Taxe sur les boissons et taxe sur les tabacs")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNSS employer contributions (16 %: pensions 8,5 %, occupational risks 1,5 %, family benefits 6 %; ceiling 800 000 F a month)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Reviewer R5 (B): LF 2026 (loi 021-2025/ALT, JO spécial 1 of 2.1.2026, OCR of all 40 pp.) amends from 1.1.2026 only CGI arts. 62, 207, 221, 239-4, 242-5, 283, 308-2, 310, 329-2, 334-4, 382-1, 428-3, 520, 529, 548, 553-2, 589, 599-1, 614, 757, 772, 794, 800 and Loi 009-2023 arts. 5, 7; LF 2025 amended arts. 49, 75, 139, 153, 199, 206, 207, 213, 215, 221, 222, 299, 307; the adopted LFR 2025 (bill: arts. 122, 212, 279-1 to 279-9, 307, 356, 622, 634-1) not read; CGI arts. 358-359, 365 not amended. (Reviewer R5; builder B6, B)" } })
  | "1200 Impôt sur les sociétés" => .replace ((BfGlobal.model.families.filter (·.name == "1200 Impôt sur les sociétés")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNSS employer contributions (16 %: pensions 8,5 %, occupational risks 1,5 %, family benefits 6 %; ceiling 800 000 F a month)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Reviewer R5 (B): LF 2026 (loi 021-2025/ALT, JO spécial 1 of 2.1.2026, OCR of all 40 pp.) amends from 1.1.2026 only CGI arts. 62, 207, 221, 239-4, 242-5, 283, 308-2, 310, 329-2, 334-4, 382-1, 428-3, 520, 529, 548, 553-2, 589, 599-1, 614, 757, 772, 794, 800 and Loi 009-2023 arts. 5, 7; LF 2025 amended arts. 49, 75, 139, 153, 199, 206, 207, 213, 215, 221, 222, 299, 307; the adopted LFR 2025 (bill: arts. 122, 212, 279-1 to 279-9, 307, 356, 622, 634-1) not read; CGI arts. 23-24, 87 not amended.; art. 62 (cap on head-office and technical-assistance fees) and the Loi 009-2023 special contribution base change, not the rates (the model takes add-backs as given) (Reviewer R5; builder B6, B); non-resident withholding (BF 3): CGI art. 212 as amended by LFR 2025 (loi n° 014-2025/ALT, promulgated 23.10.2025, official ALT PDF) art. 6: 20 % kept, 10 % on sums paid exclusively for road freight of goods (not separable from services: 20 % applied, listed); art. 140 (IRCM 12,5 % / 25 %) not amended by LF 2025, LFR 2025 or LF 2026 (Reviewer R6; builder B7, A)" } })
  | "4100 Contribution foncière, unbuilt property (0,2 % of cadastral value)" => .replace ((BfGlobal.model.families.filter (·.name == "4100 Contribution foncière, unbuilt property (0,2 % of cadastral value)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNSS employer contributions (16 %: pensions 8,5 %, occupational risks 1,5 %, family benefits 6 %; ceiling 800 000 F a month)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Reviewer R6 (B): Reviewer R6: amendment screen of the CGI for 2026: LFR 2025 (loi n° 014-2025/ALT, adopted 14.10.2025, promulgated 23.10.2025, official ALT PDF, OCR of all 39 pp.) amends only CGI arts. 122 1), 212, 279-1 to 279-8 (new chapter 7), chapter renumbering, 307 11) and 29), 356, 622, 634-1 2) (arts. 5-14), and repeals LF 2025 arts. 59, 60, 78-87 (budget tables); LF 2025 arts. 29-57 (R6 OCR pp. 31-60) amend arts. 310, 316, 317, 319, 329, 330, 334, 394, 421, 429, 444, 490, 519, 525, 566, 567, 634, 651, 731, 802; LF 2026 (R5, ... Arts. 272-276 (0,2 % of the cadastral value) not amended; the new taxe additionnelle (arts. 279-1 to 279-8) is listed, not computed (no plot area, use or zone input) (builder B7, B)" } })
  | "5123 customs import duties" => .replace ((BfGlobal.model.families.filter (·.name == "5123 customs import duties")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["CNSS employer contributions (16 %: pensions 8,5 %, occupational risks 1,5 %, family benefits 6 %; ceiling 800 000 F a month)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Reviewer R6 (B): Reviewer R6: WTO IDB applied tariff notified by Burkina Faso for 2026 (HS 2022) read with research_m/idb5.py --year 2026 (cache customs/cache/idb/C854_2026, 73 requests) for the 22 HS6 of the customs pack: all 50 national lines present in both years, every MFN row identical to the 2025 notification the model uses (research_r/cmp_all_r6.py C854: 0 differences; no preferential rows). Grade B as in 2025 (IDB data; a change during 2026 after the notification would not show). | earlier: pass 3 brief: not read. Unlock: Loi de finances 2026 / CGI 2026 (Burkina Faso Journal officiel) (builder B7, B)" } })
  | "4400 Droit de timbre (reviewer Z1)" => .same "reviewer RS 2026-11-23: Reviewer RS: official DGI CGI 2023 (updated to LF 2023; research src bf/rs/cgi2023.txt) arts. 505-525 read. R5 screened LF 2025 and LF 2026 (among the stamp articles only art. 520 is amended, by LF 2026 art. 26) but the LF 2024 and LFR 2025 texts were not read, so the tariff is grade B. Dimension stamp 400 F per A4 sheet, 800 F above A4 (art. 509); bills 3 F per 1 000 F or part (art. 510); cheques and transfer orders exempt from the bill stamp, cheque forms 25 F each borne by the requester (art. 521); receipts borne by the debtor (art. 519): bands, no stamp below 1 000 F; art. 520 exempts receipts for sums paid by cheque, bank or postal transfer, salary receipts, public accountants. LF 2026 art. 26 rewrites art. 520 and adds receipts of deposits or payments made by electronic money from 1.1.2026. (reviewer Z1)"
  | "2200 CNSS employer contributions (16 %: pensions 8,5 %, occupational risks 1,5 %, family benefits 6 %; ceiling 800 000 F a month)" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Reviewer R5 bf pit (B): LF 2026 (loi 021-2025/ALT, JO spécial 1 of 2.1.2026, OCR of all 40 pp.) amends no IUTS article (CGI arts. 111-113, per R5's errata correction of its pit row, which cited 104-117), no IRF rate (arts. 125-126) and no IRCM rate (art. 140); art. 221 changes withholding on payments to individuals, not the IUTS; LF 2025 amended none of them; the adopted LFR 2025 not read; the CNSS employee contribution (décret 2023-0129) not re-read; the 1.x (BfTax) has no year branch (builder B6)",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "Reviewer R5 (B): the CGI has no net wealth tax (2025 model: CGI 2023 full text) and neither LF 2025 nor LF 2026 (loi 021-2025/ALT, JO spécial 1 of 2.1.2026, OCR of all 40 pp.) creates one; adopted LFR 2025 not read (builder B6)" }],
    notes := ["Burkina Faso 2026: kernel 2.10.0 dated model; family statuses in BfGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => BfGlobal.Z1Records4.notes26 g ++ notes26 g ++ droppedNotes args g }

/-- Taxe de résidence on the owner-occupied main home (2 Dec 2026). Code général des impôts 2026, arts. 258 to 263:
a yearly tax on the occupier of a dwelling, at a fixed tariff of 1 000 to 32 000 francs according to the zone (A, B
or C) and the level of comfort of the dwelling (electricity supply and running water); the home so taxed is exempt
from the contribution foncière (art. 271). The zone and the comfort level are not inputs: the tariff that applies is
the asset's `bfTaxeResidence` (francs, kept within 1 000 to 32 000) and, where that is absent, the lowest tariff,
1 000 francs. One charge for each `home` asset of a household. -/
def bfAssetJson (g : CanonGlobal) (i : Nat) : Lean.Json := (TaxKernel.K.«assets».arr g.raw).toList.getD i Lean.Json.null

def taxeResidence26 : Family :=
  { name := "4100 Taxe de résidence", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.assets.zipIdx.filterMap fun (a, i) =>
        if a.kind != .home then none else
        let t := TaxKernel.K.«bfTaxeResidence».int (bfAssetJson g i)
        let due := if t ≤ 0 then 1000 else min 32000 (max 1000 t)
        some (flatCharge .propertyRecurrent "Taxe de résidence (tarif fixe)" due (event := s!"asset {i + 1}") (level := .local)
          (base := a.statutoryValue)
          (statute := "CGI 2026 arts. 258-263: fixed tariff of 1 000 to 32 000 francs by zone and comfort level; the lowest tariff where bfTaxeResidence is not given")) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((taxeResidence26.run [] { id := "h", household := { id := "h" }, assets := [{ kind := .home, value := 30000000 }] } []).map (·.due)) == [1000]

def model : GlobalModel :=
  { BfGlobal.model.forYear plan with
    families := (BfGlobal.model.forYear plan).families ++ [taxeResidence26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (BfGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end BfGlobal.Y2026

namespace BfGlobal
open TaxKernel TaxKernel.Global

/-- Burkina Faso with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end BfGlobal
