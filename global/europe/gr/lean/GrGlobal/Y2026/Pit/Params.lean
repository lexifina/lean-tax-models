import TaxKernel
import TaxKernel.WellFormed

-- Copied from the vendored 1.x `GRTax/Params.lean` by y2026/tools/pit_copy.py (namespace GRTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Greece 2025: parameters, each with its source

Money is in **euro cents** (Int): the Greek return (εκκαθαριστικό) computes tax to the cent. Rates are basis points.

Statute: Κώδικας Φορολογίας Εισοδήματος (ΚΦΕ), ν. 4172/2013, read in the official administrative codification of
the Ministry of National Economy and Finance (ΥΠΕΘΟΟ, ΑΔΑ Ε7ΔΠΗ-Φ32, 06.04.2026,
https://diavgeia.gov.gr/doc/Ε7ΔΠΗ-Φ32; local copy `law/src/kfe_codif.txt`). That codification prints the text as in
force after ν. 5246/2025 (tax year 2026) and gives every earlier wording, with the years it applied to, in its
footnotes; the 2025 wordings used below are those footnotes (cited "codif. fn N", with the page). Global law holds
only the 2013 text and this codification, so its "as in force on 2025-06-30" answer is the 2013 text (FINDINGS F9).
-/

namespace GRTax26
open TaxKernel

/-- Euros to cents. -/
def eur (x : Int) : Int := 100 * x

/-! ## Art. 15 par. 1: the scale for wages, pensions and business profits -/

/-- ΚΦΕ art. 15 par. 1 as replaced by ν. 4646/2019 art. 6, "εφαρμόζεται για εισοδήματα που αποκτώνται από
01.01.2020" until the tax year 2025 (codif. fn 78, p. 190-191): "0-10.000 9% / 10.001-20.000 22% /
20.001-30.000 28% / 30.001-40.000 36% / 40.001 44%". Thresholds in cents. -/
def scale2020 : Schedule :=
  Schedule.ofList [(0, 900), (eur 10000, 2200), (eur 20000, 2800), (eur 30000, 3600), (eur 40000, 4400)]

-- provenance: property (well-formedness of the parameter record)
theorem scale2020_valid : TaxKernel.Schedule.wf scale2020 = true := by decide

/-- ΚΦΕ art. 15 par. 1(α) as replaced by ν. 5246/2025 art. 3 par. 1, for income "από το φορολογικό έτος 2026"
(codif. fn 78): "0-10.000 9% 10.000,01 - 20.000 20% 20.000,01 - 30.000 26% 30.000,01 - 40.000 34%
40.000,01 - 60.000 39% >60.000 44%". Used only for `year = 2026` (versioned-law comparisons). -/
def scale2026base : List (Int × Int) :=
  [(0, 900), (eur 10000, 2000), (eur 20000, 2600), (eur 30000, 3400), (eur 40000, 3900), (eur 60000, 4400)]

/-- ΚΦΕ art. 15 par. 1(β)-(ε) (2026): second band 18/16/9 % with 1/2/3 children, 0 % for the first two bands with
4+ children; third band 24/22/20/18 % for 1-4 children, "μειώνεται περαιτέρω κατά δύο ποσοστιαίες μονάδες (2%) για
κάθε επιπλέον εξαρτώμενο τέκνο άνω των τεσσάρων"; under 25: 0 % and 26-30: 9 % on the first two bands. -/
def scale2026 (kids : Nat) (age : Nat) : Schedule :=
  let b2 : Int := if kids ≥ 4 then 0 else if kids = 3 then 900 else if kids = 2 then 1600 else if kids = 1 then 1800 else 2000
  let b1 : Int := if kids ≥ 4 then 0 else 900
  let b3 : Int := if kids = 0 then 2600 else if kids ≤ 4 then 2600 - 200 * (kids : Int) else max 0 (1800 - 200 * ((kids : Int) - 4))
  let young : Option Int := if age ≤ 25 then some 0 else if age ≤ 30 then some (if kids ≥ 4 then 0 else 900) else none
  let (b1, b2) := match young with | some r => (min b1 r, min b2 r) | none => (b1, b2)
  Schedule.ofList [(0, b1), (eur 10000, b2), (eur 20000, b3), (eur 30000, 3400), (eur 40000, 3900), (eur 60000, 4400)]

def scaleFor (year : Nat) (kids : Nat) (age : Nat) : Schedule :=
  if year ≥ 2026 then scale2026 kids age else scale2020

/-! ## Art. 16: μείωση φόρου (the tax reduction) -/

/-- ΚΦΕ art. 16 par. 1, second sentence as replaced by ν. 5045/2023 art. 43, "η ισχύς του αρχίζει από το
φορολογικό έτος 2024" (codif. fn 98-100, p. 196-197): 777 € without children; "εννιακόσια (900) ευρώ ... ένα (1)
εξαρτώμενο τέκνο, ... χίλια εκατόν είκοσι (1.120) ... δύο (2) ..., ... χίλια τριακόσια σαράντα (1.340) ... τρία (3)
..., ... χίλια πεντακόσια ογδόντα (1.580) ... τέσσερα (4) ... και ... χίλια επτακόσια ογδόντα (1.780) ευρώ για πέντε
(5) εξαρτώμενα τέκνα". Third sentence, left as written by ν. 4646/2019: "Για κάθε επιπλέον εξαρτώμενο τέκνο μετά
το τέταρτο, η μείωση του φόρου αυξάνεται κατά διακόσια είκοσι (220) ευρώ". Five children: the listed 1,780
(the explicit amount); six or more: 1,780 + 220 per child after the fifth (the reading AADE applies; the literal
"after the fourth" would give 1,800 for five: FINDINGS F2). -/
def credit2024 (kids : Nat) : Int :=
  match kids with
  | 0 => eur 777 | 1 => eur 900 | 2 => eur 1120 | 3 => eur 1340 | 4 => eur 1580
  | n + 5 => eur 1780 + eur 220 * (n : Int)

/-- The literal reading of the third sentence for five or more children: 1,580 + 220 per child after the
fourth (F2). -/
def credit2024literal (kids : Nat) : Int :=
  if kids ≥ 5 then eur 1580 + eur 220 * ((kids : Int) - 4) else credit2024 kids

/-- ΚΦΕ art. 16 par. 1 as replaced by ν. 4646/2019 art. 9 for income from 01.01.2020 (tax years 2020-2023;
codif. fn 98, p. 197): 777 / "οκτακόσια δέκα (810)" / 900 / 1,120 / 1,340 for 0-4 children, + 220 per child after
the fourth. -/
def credit2020 (kids : Nat) : Int :=
  match kids with
  | 0 => eur 777 | 1 => eur 810 | 2 => eur 900 | 3 => eur 1120
  | n + 4 => eur 1340 + eur 220 * (n : Int)

/-- ΚΦΕ art. 16 par. 1 from tax year 2024: the second sentence lists 1,780 € for five children, the unchanged third
sentence adds 220 € "Για κάθε επιπλέον εξαρτώμενο τέκνο μετά το τέταρτο" (for each child after the fourth), which
for five children gives 1,580 + 220 = 1,800 €. Two readings, both computable (readings.json GR-1):
* `listed` (default): the listed amounts govern, + 220 € per child after the fifth (`credit2024`);
* `literal`: the third sentence as written, 1,580 + 220 € per child after the fourth (`credit2024literal`).
They differ by 20 € for every family with five or more children. Resolved for `listed` by the tax administration:
AADE circular Ο.3047/04.08.2023 (κοινοποίηση of ν. 5045/2023 art. 43; copy `gr/law/aade_O3047_2023_taxheaven_20261211`,
sha256 bd463bec…, as reproduced by Taxheaven because aade.gr refuses scripted fetches) prints par. 1 as amended with
"... και σε χίλια επτακόσια ογδόντα (1.780) ευρώ για πέντε (5) εξαρτώμενα τέκνα. Για κάθε επιπλέον εξαρτώμενο τέκνο
μετά το πέμπτο, η μείωση του φόρου αυξάνεται κατά διακόσια είκοσι (220) ευρώ για κάθε επόμενο τέκνο", while the
official codification (ΑΔΑ Ε7ΔΠΗ-Φ32, 06.04.2026) keeps "μετά το τέταρτο" in the third sentence (readings.json GR-1). -/
inductive Art16Reading where
  | listed
  | literal
  deriving Repr, DecidableEq

def creditFull (year : Nat) (kids : Nat) (em : Bool := false) (r : Art16Reading := .listed) : Int :=
  -- ν. 5045/2023 art. 43, ΦΕΚ Α' 136/29.7.2023; commencement is art. 72(5):
  -- «Η ισχύς του άρθρου 43 αρχίζει από το φορολογικό έτος 2024».
  -- The existing em input selects credit2024 for 2023 as a dataset convention.
  if year ≥ 2024 || (em && year = 2023) then
    (match r with | .listed => credit2024 kids | .literal => credit2024literal kids)
  else credit2020 kids

/-- ΚΦΕ art. 16 par. 2 (ν. 4646/2019 art. 9, unchanged in 2024-2025): "Για φορολογητέο εισόδημα από μισθωτές
υπηρεσίες και συντάξεις, το οποίο υπερβαίνει το ποσό των δώδεκα χιλιάδων (12.000) ευρώ, το ποσό της μείωσης
μειώνεται κατά είκοσι (20) ευρώ ανά χίλια (1.000) ευρώ ... Οι προβλέψεις του προηγούμενου εδαφίου δεν εφαρμόζονται
για φορολογούμενους με πέντε (5) εξαρτώμενα τέκνα και άνω." 20 per 1,000 = 2 per 100, applied continuously (as
the OECD's BTC and the εκκαθαριστικό do), rounded down to the cent. -/
def creditTaper (year : Nat) (kids : Nat) (em : Bool := false) : Taper :=
  if kids ≥ 5 then Taper.fixed (creditFull year kids em)
  else { full := creditFull year kids em, start := eur 12000, num := 2, den := 100 }

/-! ## Art. 11: dependent children -/

/-- ΚΦΕ art. 11 par. 1(β): "άγαμα τέκνα, εφόσον: είναι ανήλικα έως 18 ετών ή είναι ενήλικα έως 25 ετών και
φοιτούν ..." (students, registered unemployed, conscripts). The canonical household gives ages only: children under
18 count; children 18-24 count when the input says `gr_childrenInEducation: true`. Par. 2: not a dependant if own
taxable income > 3,000 € (children are assumed to have none). -/
def dependantAgeLimit : Nat := 18
def studentAgeLimit : Nat := 25

/-! ## Art. 40: capital income; art. 39: rents; art. 42: shares -/

/-- ΚΦΕ art. 40 par. 1 (ν. 4646/2019 art. 24, from 1.1.2020; codif. fn 267): "Τα μερίσματα φορολογούνται με
συντελεστή πέντε τοις εκατό (5%)." Withheld at source, final (art. 64). -/
def dividendRate : Int := 500
/-- ΚΦΕ art. 40 par. 2: "Οι τόκοι φορολογούνται με συντελεστή δεκαπέντε τοις εκατό (15%)". -/
def interestRate : Int := 1500
/-- ΚΦΕ art. 40 par. 4 as in force for 2020-2025 (ν. 4646/2019 art. 7 par. 2; codif. fn 269, p. 251): "0 -
12.000 15% / 12.001 – 35.000 35% / 35.001 - 45%" (rents taxed separately, "αυτοτελώς"). -/
def rentScale2020 : Schedule := Schedule.ofList [(0, 1500), (eur 12000, 3500), (eur 35000, 4500)]

-- provenance: property (well-formedness of the parameter record)
theorem rentScale2020_valid : TaxKernel.Schedule.wf rentScale2020 = true := by decide
/-- ΚΦΕ art. 40 par. 4 from the tax year 2026 (ν. 5246/2025 art. 8): "0 - 12.000 15% / 12.000,01 – 24.000 25% /
24.000,01 – 36.000 35% / >36.000 45%". -/
def rentScale2026 : Schedule := Schedule.ofList [(0, 1500), (eur 12000, 2500), (eur 24000, 3500), (eur 36000, 4500)]

-- provenance: property (well-formedness of the parameter record)
theorem rentScale2026_valid : TaxKernel.Schedule.wf rentScale2026 = true := by decide
def rentScale (year : Nat) : Schedule := if year ≥ 2026 then rentScale2026 else rentScale2020
/-- ΚΦΕ art. 39 (as codified, par. on deductions): gross rent is reduced by "πέντε τοις εκατό (5%) για δαπάνες
επισκευής, συντήρησης, ανακαίνισης". -/
def rentDeduction : Int := 500
/-- ΚΦΕ art. 42 par. 1-2: a gain on listed shares is taxed at 15 % (art. 43) only for a holding "τουλάχιστον
μισό τοις εκατό (0,5%)" of the company's capital; the canonical `capitalGains` (long-held listed shares, a portfolio
holding) is therefore exempt unless `gr_substantialHolding: true`. -/
def gainRate : Int := 1500

/-! ## Art. 15 par. 6: the card-spending requirement -/

/-- ΚΦΕ art. 15 par. 6(β): required card spending "τριάντα τοις εκατό (30%) του πραγματικού εισοδήματος που
προέρχεται από μισθωτή εργασία – συντάξεις και επιχειρηματική δραστηριότητα και μέχρι είκοσι χιλιάδες (20.000)
ευρώ δαπανών"; the tax is increased by the shortfall "πολλαπλασιαζόμενης με συντελεστή είκοσι δύο τοις εκατό
(22%)". Applied only when the input gives `gr_cardSpending1/2` (euros); otherwise the requirement is assumed met. -/
def cardShare : Int := 3000
def cardCap : Int := eur 20000
def cardPenaltyRate : Int := 2200

/-! ## Art. 28Α: minimum presumed income of a sole trader (ν. 5073/2023 art. 15, tax years 2023+) -/

/-- ΚΦΕ art. 28Α par. 2(α): the presumed minimum is "το ετήσιο ποσό του μικτού κατώτατου μισθού ... όπως ισχύει
κατά την τελευταία ημέρα του αντίστοιχου φορολογικού έτους, προσαυξανόμενου κατά δέκα τοις εκατό (10%)" for each
three-year period after the second; capped at 50,000 €. Published year-end monthly wages for 2025/2026 are supplied below. Counted business years remain factual inputs; other years retain the explicit monthly-wage input. -/
def presumedCap : Int := eur 50000

/-- ΚΦΕ art. 28Α(2)(α): wage in force on the last day of the tax year.
2025 decision 8233, Gazette B1476/27.03.2025: «στα οκτακόσια ογδόντα ευρώ (880,00 €)»; «ισχύει από 1 Απριλίου 2025».
https://ia37rg02wpsa01.blob.core.windows.net/fek/02/2025/20250201476.pdf SHA256 3f9aefe4d75d24eb9935300adaba189be4f72b4b09c125f95b1f1beb832177e8.
2026 decision 8934, Gazette B1759/27.03.2026: «στα εννιακόσια είκοσι ευρώ (920,00 €)»; «άρχεται από 1 Απριλίου 2026».
https://ia37rg02wpsa01.blob.core.windows.net/fek/02/2026/20260201759.pdf SHA256 c0f55d9a6a552e52c5adbc08cd9c5229240efee137fe3d34e0f087a31d69aa6e. -/
def publishedMinWageMonthly (year : Nat) : Option Int :=
  if year = 2025 then some 880 else if year = 2026 then some 920 else none


/-! ## Employee social contributions (e-ΕΦΚΑ), dependent employment, KPK 101 -/

/-- Employee contribution rate 2025: 13.37 % of all earnings. Evidence: (1) e-ΕΦΚΑ Εγκύκλιος 40/2024 (ΑΔΑ
97ΙΝ46ΜΑΠΣ-73Λ) on ν. 5162/2024 art. 12 (amending ν. 4387/2016 art. 41 par. 1): from 01/01/2025 the health
in-kind rate "μειώνονται ... κατά μισή (0,50) ποσοστιαία μονάδα ... για ασφαλισμένο", giving 1.65 % in kind +
0.40 % in cash = 2.05 % for the employee; (2) the OECD Taxing Wages records for Greece give exactly 13.87 % in 2023
and 2024 and 13.37 % in 2025 (EECSSC / GEBT, all eight household types). The split of the other 11.32 % (main
pension, supplementary pension, ΔΥΠΑ) is not verified here from a primary text. Audit round 8: e-ΕΦΚΑ Εγκύκλιος
5/2024 (`improve-central/refs/gr/egk5_2024.pdf`) states the branch totals from 01.01.2024, "για κύρια σύνταξη ... το
ποσοστό ασφαλιστικών εισφορών του κλάδου ανέρχεται σε 13,33%" and "για υγειονομική περίθαλψη ... 6,95% (παροχές σε
είδος 6,45%, σε χρήμα 0,50%)", but not the employee/employer split, so the employee shares stay unverified. -/
def employeeRate (year : Nat) : Int := if year ≥ 2025 then 1337 else 1387

/-- Monthly ceiling of insurable earnings, ν. 4387/2016 art. 38 par. 2: "Το ανώτατο όριο ασφαλιστέων αποδοχών για
τον υπολογισμό της μηνιαίας ασφαλιστικής εισφοράς των μισθωτών και των εργοδοτών" (e-ΕΦΚΑ Εγκύκλιος 8/2024;
from 01.01.2025 7.572,62 € μηνιαίως, e-ΕΦΚΑ Εγκύκλιος 3/2025). Annual wages are spread over 12 calendar months
(matching `GrGlobal/Y2026/Social.lean`), so the annual ceiling is 12 × `monthlyCeilingFor year` (ν. 4387/2016 art. 38 par. 2). -/
def monthlyCeiling : Int := 757262
def payments : Int := 12 -- ν. 4387/2016 art. 38 par. 2: 12 monthly ceilings per calendar year

/-- Earlier years (improvement round 3, copies in `improve-central/refs/gr/`): ν. 4387/2016 art. 38 par. 2 as
quoted in e-ΕΦΚΑ Εγκύκλιος 8/13.02.2024 (ΑΔΑ 68Φ346ΜΑΠΣ-ΘΞ4, `egk8_2024.pdf`): "Το ανώτατο όριο ασφαλιστέων
αποδοχών ... ορίζεται στο ποσό των έξι χιλιάδων πεντακοσίων (6.500) ευρώ, αναπροσαρμοζόμενο από την 1.1.2023 έως
31.12.2024 κατ' έτος με διαπιστωτική πράξη ... κατά το ποσοστό μεταβολής του μέσου ετήσιου γενικού δείκτη τιμών
καταναλωτή του προηγούμενου έτους": 2022 €6.500; 2023 €7.126,94 (Δ.15/Δ'/9801/30.01.2023, ΦΕΚ Β' 1063/24.02.2023, as
cited in e-ΕΦΚΑ Εγκύκλιος 5/2024, `egk5_2024.pdf`); 2024 €7.373,53 (Δ.15/Δ'/3201/16.1.2024, ΦΕΚ Β' 410/22.1.2024:
"προσαυξάνεται κατά 3,46% και διαμορφώνεται στο ποσό των 7.373,53 ευρώ", Εγκύκλιος 8/2024); 2025 as above. -/
-- Y2026: monthly ceiling from 1.1.2026 7.761,94 (ν. 4387/2016 art. 38 par. 2 as adjusted, ΦΕΚ Β' 318/2026; reviewer R2 gr 9, A; builder B3)
def monthlyCeilingFor (year : Nat) : Int :=
  if year ≤ 2022 then 650000 else if year = 2023 then 712694 else if year = 2024 then 737353 else if year = 2026 then 776194 else monthlyCeiling

def efka (year : Nat) : Contribution :=
  { name := "EFKA", sched := Schedule.flat (employeeRate year), ceiling := payments * monthlyCeilingFor year,
    round := Rule.unitHalfUp }

/-! ## Tax year 2022 (improvement round 2, 2026-11-19) -/

/-- January-May 2022: ν. 4387/2016 art. 97 as in force (e-ΕΦΚΑ Γενικό Έγγραφο 226245/17.05.2022, ΑΔΑ
Ψ27Ζ46ΜΑΠΣ-ΖΞΖ, copy `improve-central/refs/gr/efka_226245_2022.txt`): "από 01.06.2022 ... Το συνολικό
ποσοστό εισφορών διαμορφώνεται/μειώνεται σε 6% (από 6,50%), επιμεριζόμενο εξίσου ... σε ασφαλισμένο και εργοδότη"
(supplementary pension branch): the employee's share falls from 3.25 % to 3 % on 1 June 2022. The other branches are
taken at the 2023 total (`employeeRate 2023` = 13.87 %, whose evidence is stated above): 14.12 % before June 2022,
13.87 % from June. -/
def employeeRate2022H1 : Int := 1412

/-- The share of a year's pay at the January-May rate: of the 12 calendar months of `payments`, January-May is
5 / 12 (before 01.06.2022 under ν. 4387/2016 art. 97, e-ΕΦΚΑ Γενικό Έγγραφο 226245/17.05.2022). -/
def oldRateNum : Int := 5 -- ν. 4387/2016 art. 97: Jan-May 2022 (5 of 12 months)
def oldRateDen : Int := 12

def efka2022H1 : Contribution :=
  { name := "EFKA 2022 Jan-May", sched := Schedule.flat employeeRate2022H1,
    ceiling := divR .down (payments * monthlyCeilingFor 2022 * oldRateNum) oldRateDen, round := Rule.unitHalfUp }

-- provenance: property (well-formedness of the parameter record)
theorem efka2022H1_valid : TaxKernel.Contribution.wf efka2022H1 = true := by decide
def efka2022H2 : Contribution :=
  { name := "EFKA 2022 Jun-Dec", sched := Schedule.flat 1387,
    ceiling := payments * monthlyCeilingFor 2022 - divR .down (payments * monthlyCeilingFor 2022 * oldRateNum) oldRateDen,
    round := Rule.unitHalfUp }

-- provenance: property (well-formedness of the parameter record)
theorem efka2022H2_valid : TaxKernel.Contribution.wf efka2022H2 = true := by decide

/-- Convention (`--oecd`, not statute): the OECD spreads the year's pay evenly over 12 months, so 5/12 of it is
at the January-May rate (OECD Taxing Wages 2022 convention; the bonuses are not dated). -/
def oldRateNumOecd : Int := 5
def oldRateDenOecd : Int := 12

/-- Convention (`--eurostat`, NOT statute): Eurostat earn_net ESMS 3.4, "Income tax and social security contributions
parameters refer to the beginning of the fiscal year, i.e. changes occurring later during the year are ignored"
(tests/data/_methodology/earn_net_esms.htm, sha256 89ab2734...): the rate of 1 January applies all year. Only 2022
has a mid-year change (14.12 % until 31 May); 2023-2025 have none, so the flag changes nothing there. -/
def efka2022Jan : Contribution :=
  { name := "EFKA 2022 (rate of 1 January)", sched := Schedule.flat employeeRate2022H1,
    ceiling := payments * monthlyCeilingFor 2022, round := Rule.unitHalfUp }

-- provenance: property (well-formedness of the parameter record)
theorem efka2022Jan_valid : TaxKernel.Contribution.wf efka2022Jan = true := by decide

/-- Convention (`--euromod`, NOT statute; round 15): EUROMOD's legislative parameters are those in force on 30 June of
the policy year ("Legislative parameters of the tax system are referred in EM to 30 June": EUROMOD "Nowcasting prices"
note, Feb 2025, sections 1.3-1.4, software/euromod/model/Documentation, sha256 64eb954e350abd1c...;
tests/convention_policy.json "euromod_convention_mode", GR entry). No GR country report is available locally, so the
general rule applies: the rate in force on 30 June 2022 (13.87 %, after the 1 June 2022 cut of the supplementary
pension share, e-ΕΦΚΑ 226245/17.05.2022) for the whole of 2022. 2023-2025 have no mid-year EFKA change. -/
def efka2022Jun : Contribution :=
  { name := "EFKA 2022 (rate of 30 June)", sched := Schedule.flat 1387,
    ceiling := payments * monthlyCeilingFor 2022, round := Rule.unitHalfUp }

-- provenance: property (well-formedness of the parameter record)
theorem efka2022Jun_valid : TaxKernel.Contribution.wf efka2022Jun = true := by decide

/-- The employee contribution of the year on annual wages `w` (cents). -/
def efkaAmount (year : Nat) (w : Int) (oecd : Bool := false) (es : Bool := false) (em : Bool := false) : Int :=
  if year = 2022 && es then efka2022Jan.amount w else
  if year = 2022 && em then efka2022Jun.amount w else  -- ν. 4387/2016 art. 97; EUROMOD 30-June convention: rate of 30 June
  if year = 2022 then
    -- ν. 4387/2016 art. 97: split Jan-May (14.12%) / Jun-Dec (13.87%)
    let w1 := if oecd then divR .down (w * oldRateNumOecd) oldRateDenOecd else divR .down (w * oldRateNum) oldRateDen
    efka2022H1.amount w1 + efka2022H2.amount (w - w1)
  else (efka year).amount w

/-- ν. 5078/2023 art.114, replacing ν.4387/2016 art.20(3)(a),(4):
«εφτά ... (7,7%) επί των ασφαλιστέων αποδοχών κύριας ασφάλισης» and
«δύο ... (2,3%) επί των ασφαλιστέων αποδοχών επικουρικής ασφάλισης»;
annual total «δεν μπορεί να υπερβαίνει το δωδεκαπλάσιο της εθνικής σύνταξης».
Official FEK A211/20.12.2023 pp.6520-6521: https://api.et.gr/apilaw/1/2023/5078/pdf.
National-pension amounts: e-ΕΦΚΑ old-age amount FAQ, updated30.01.2026,
«Από 1/1/2024 ... 426,17€», «Από 1/1/2025 έως 31/12/2025 ... 436,40€»,
«Από 1/1/2026 ... 446,87€». Held URL, hashes and conditions:
jobs/owngr/X-e3049874_LAW.md. Amounts below are cents.
Ordinary full-year insured wages; exceptions are supplied under art.20(5)-(6). -/
def pensionResource (year : Nat) (w pension : Int) (exempt noSupplementary : Bool) : Int :=
  let national : Int := if year = 2024 then 42617 else if year = 2025 then 43640 else if year = 2026 then 44687 else 0
  if pension ≤ 0 || w ≤ 0 || exempt || national = 0 then 0 else
  let insured := min (pos w) (payments * monthlyCeilingFor year)
  let rate : Int := if noSupplementary then 770 else 770 + 230
  min (12 * national) (divR .halfUp (insured * rate) BP)

/-- ΚΦΕ art. 43Α par. 3 (scale as in the codification, the ν. 4472/2017 replacement having been repealed by ν.
4618/2019 before it applied; codif. fn 316): "0 – 12.000 0% / 12.001 - 20.000 2,20% / 20.001 - 30.000 5,00% /
30.001 - 40.000 6,50% / 40.001 - 65.000 7,50% / 65.001 - 220.000 9,00% / >220.000 10,00%". -/
def solidarityScale : Schedule :=
  Schedule.ofList [(0, 0), (eur 12000, 220), (eur 20000, 500), (eur 30000, 650), (eur 40000, 750),
    (eur 65000, 900), (eur 220000, 1000)]

-- provenance: property (well-formedness of the parameter record)
theorem solidarityScale_valid : TaxKernel.Schedule.wf solidarityScale = true := by decide

/-- ΚΦΕ art. 72 par. 74 (codif. fn 308): "Για το φορολογικό έτος 2022 απαλλάσσονται από την ειδική εισφορά
αλληλεγγύης του άρθρου 43Α τα εισοδήματα που προβλέπονται στο άρθρο αυτό, με εξαίρεση τα εισοδήματα από μισθωτή
εργασία στον δημόσιο τομέα και τις συντάξεις. ... Η ειδική εισφορά αλληλεγγύης του άρθρου 43Α καταργείται για όλα
τα εισοδήματα του άρθρου αυτού που αποκτώνται από την 1η.1.2023 και εφεξής." So in 2022 only pensions and
public-sector wages (net of contributions) bear it; nothing from 2023. -/
def solidarity (year : Nat) (base : Int) : Int :=
  if year = 2022 then solidarityScale.tax Rule.unitHalfUp (pos base) else 0

/-! ## Child benefit (επίδομα παιδιού, OPEKA form A21), ν. 4512/2018 art. 214 -/

/-- ν. 4512/2018 art. 214 par. 4 (ΦΕΚ Α' 5/17.01.2018, p. 170): equivalence scale "πρώτος γονέας: στάθμιση 1,
δεύτερος γονέας: στάθμιση 1/2, κάθε εξαρτώμενο τέκνο: στάθμιση 1/4. Ειδικά για τις μονογονεϊκές οικογένειες, το
πρώτο εξαρτώμενο τέκνο έχει στάθμιση 1/2". In quarters. -/
def scaleQuarters (parents : Nat) (kids : Nat) : Int :=
  if kids = 0 then 4 * (parents : Int) else
  if parents ≥ 2 then 4 + 2 + (kids : Int) else 4 + 2 + ((kids : Int) - 1)

/-- Art. 214 par. 5-6: categories of equivalised income "έως έξι χιλιάδες (6.000)", "από 6.001 έως 10.000",
"από 10.001 έως 15.000"; monthly amounts 70/42/28 € for each of the first two children and 140/84/56 € for "το
τρίτο και κάθε εξαρτώμενο τέκνο πέραν του τρίτου" (amounts confirmed unchanged on the OPEKA page
https://www.opeka.gr/oikogeneies/epidoma-paidiou-a21/, read 2026-11-19). Returns the annual benefit in cents. -/
def childBenefitAnnual (equivCents : Int) (kids : Nat) : Int :=
  let (a, b) : Int × Int :=
    if equivCents ≤ eur 6000 then (70, 140) else if equivCents ≤ eur 10000 then (42, 84)
    else if equivCents ≤ eur 15000 then (28, 56) else (0, 0)
  let k : Int := kids
  eur 12 * (a * min k 2 + b * pos (k - 2))

/-- Art. 214 par. 8: children count while unmarried and "δεν υπερβαίνουν το 18ο έτος" (to 24 in tertiary
education). -/
def benefitAgeLimit : Nat := 18

/- PwC Greece (last reviewed 08 Sep 2026). Personal income: "From tax year 2026 onwards ... Income tax scale (rental)":
first 12,000 at 15 (1,800), next 12,000 at 25 (total 4,800 at 24,000), next 12,000 at 35 (total 9,000 at 36,000), above
36,000 at 45; 40,000: 9,000 + 45% x 4,000 = 10,800. Income determination: "Dividends are subject to a withholding tax
(WHT) of 5%". Other taxes: "As of 1 January 2025, the social security contributions amount to 13.37% at the level of
the employee"; "cap ... is set at EUR 7,761.94 from 1 January 2026". Amounts in cents, schedule ticks = cents x BP. -/
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries Greece, 2026)
#guard rentScale2026.ticks (eur 12000) = eur 1800 * BP ∧ rentScale2026.ticks (eur 24000) = eur 4800 * BP ∧ rentScale2026.ticks (eur 36000) = eur 9000 * BP ∧ rentScale2026.ticks (eur 40000) = eur 10800 * BP ∧ dividendRate = 500 ∧ employeeRate 2026 = 1337 ∧ monthlyCeilingFor 2026 = 776194

end GRTax26

-- B3 band statute tests: begin (expected values: marginal-band arithmetic on the band starts and rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/n4646_2019_text-layer_greece-law.txt: "τελεία, τίθεται κόμμα και προστίθενται νέα εδάφια ιβ), ιγ) και ιδ) ως εξής: «ιβ) η αποζημίωση για αγορά μηνιαίων ή ετήσιων καρτών απεριορίστων διαδρομών μέσων μαζικής με- ταφοράς, ιγ) η αγοραία αξία της παραχώρησης ενός οχήματος μηδενικών ή χαμηλών ρύπων έως 50 g CO2/Km και με Λιανική Τιμή Προ Φόρων (ΛΤΠΦ) έως σαράντα χιλιάδες (40.000) ευρώ, προς έναν εργαζόμενο ή εταίρο ή μέτοχο από ένα", quoted; bands as printed: from 0: 9 %; from 10,000: 22 %; from 20,000: 28 %; from 30,000: 36 %; from 40,000: 44 %; money x100): exact ticks (rate x amount) at each band start - 1, the start, + 1 and 10 % above the top start
#guard GRTax26.scale2020.ticks 999999 == 899999100
#guard GRTax26.scale2020.ticks 1000000 == 900000000
#guard GRTax26.scale2020.ticks 1000001 == 900002200
#guard GRTax26.scale2020.ticks 1999999 == 3099997800
#guard GRTax26.scale2020.ticks 2000000 == 3100000000
#guard GRTax26.scale2020.ticks 2000001 == 3100002800
#guard GRTax26.scale2020.ticks 2999999 == 5899997200
#guard GRTax26.scale2020.ticks 3000000 == 5900000000
#guard GRTax26.scale2020.ticks 3000001 == 5900003600
#guard GRTax26.scale2020.ticks 3999999 == 9499996400
#guard GRTax26.scale2020.ticks 4000000 == 9500000000
#guard GRTax26.scale2020.ticks 4000001 == 9500004400
#guard GRTax26.scale2020.ticks 4400000 == 11260000000
-- provenance: statute (law/kfe_art040_v20251219_greece-law.md: ", για τους οποίους ο συντελεστής ορίζεται σε πέντε τοις εκατό (5%). 268 3. Τα δικαιώματα φορολογούνται με συντελεστή είκοσι (20%). 4. 269Το εισόδημα από ακίνητη περιουσία φορολογείται αυτοτελώς, σύμφωνα με την ακόλουθη κλίμακα: Εισόδημα από ακίνητη περιουσία (ευρώ) Συντελεστής % 0 - 12.000 15% 12.000,01 – 24.000 25% 24.000,01 – 36.000 35% >36.000 45% Για τα εισοδήματα από ακίνητη περιουσ", quoted; bands as printed: from 0: 15 %; from 12,000: 25 %; from 24,000: 35 %; from 36,000: 45 %; money x100): exact ticks (rate x amount) at each band start - 1, the start, + 1 and 10 % above the top start
#guard GRTax26.rentScale2026.ticks 1199999 == 1799998500
#guard GRTax26.rentScale2026.ticks 1200000 == 1800000000
#guard GRTax26.rentScale2026.ticks 1200001 == 1800002500
#guard GRTax26.rentScale2026.ticks 2399999 == 4799997500
#guard GRTax26.rentScale2026.ticks 2400000 == 4800000000
#guard GRTax26.rentScale2026.ticks 2400001 == 4800003500
#guard GRTax26.rentScale2026.ticks 3599999 == 8999996500
#guard GRTax26.rentScale2026.ticks 3600000 == 9000000000
#guard GRTax26.rentScale2026.ticks 3600001 == 9000004500
#guard GRTax26.rentScale2026.ticks 3960000 == 10620000000
-- B3 band statute tests: end
