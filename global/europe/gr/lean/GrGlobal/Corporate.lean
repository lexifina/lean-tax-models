import GrGlobal.Pit
import TaxKernel.Global2

/-!
# GR 2025: Φόρος εισοδήματος νομικών προσώπων (1200) and withholding on payments abroad

Source: ΦΕΚ Α' 78/18.05.2021 (ν. 4799/2021), Εθνικό Τυπογραφείο et.gr DownloadFeksApi fek_pdf=20210100078.
* άρθρο 120: "Η περ. α' της παρ. 1 του άρθρου 58 του Κ.Φ.Ε. (ν. 4172/2013, Α' 167) τροποποιείται ως προς τον φορολογικό συντελεστή"
* "1. α) Τα κέρδη από επιχειρηματική δραστηριότητα που αποκτούν τα νομικά πρόσωπα και οι νομικές οντότητες ... φορολογικού έτους 2021 και εφεξής ο συντελεστής του προηγούμενου εδαφίου μειώνεται σε είκοσι δύο τοις εκατό (22%)."
* "β) Τα πιστωτικά ιδρύματα ... του άρθρου 27Α, φορολογούνται με συντελεστή είκοσι εννέα τοις εκατό (29%)."


## 1200 Παρακράτηση φόρου (ΚΦΕ άρθρο 64): dividend, interest, royalty, services
Source: PwC Worldwide Tax Summaries, Greece, Corporate - Withholding taxes, accessed 2025-06-23 (archived copy).
* rates in the older source: 5 % on dividends; 15 % on interest; 20 % on royalties; 20 % on technical, management and consulting fees
* generic service payments need the fee-class condition below, and company recipients also need the residence condition; an unspecified payment is left without a cited rule.

Official 2025/2026 source for this classification: Ministry of Finance consolidated ΚΦΕ, ADA Ε7ΔΠΗ-Φ32, version 6 April 2026, https://diavgeia.gov.gr/doc/%CE%957%CE%94%CE%A0%CE%97-%CE%A632; held owngr/gr_kfe_codif_20260406_check.pdf SHA-256 167f10cf4bf77f297d3dc9736a090c3a1c0d922cd617985478a30edc78441f39. Article 62(1)(δ): “αμοιβές για τεχνικές υπηρεσίες, αμοιβές διοίκησης, αμοιβές για συμβουλευτικές υπηρεσίες και άλλες αμοιβές για παρόμοιες υπηρεσίες” “όταν ο λήπτης της αμοιβής είναι φυσικό πρόσωπο”. Article 62(2): entities resident “στην Ελλάδα ή σε κράτος - μέλος της Ε.Ε. ή του Ε.Ο.Χ.” “δεν υπόκεινται σε παρακράτηση φόρου”. Article 62(3): entities resident outside those states receiving the listed fees “υπόκειται σε παρακράτηση φόρου”. Recipient residence and the service class are not both given by the generic company-payment input; no general zero rule follows. Footnotes 383–384 date this residence split to 7 June 2017.
-/

namespace GrGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Φόρος εισοδήματος νομικών προσώπων",   sched := Schedule.flat 2200 }

def citStatute : String := "ΚΦΕ (ν. 4172/2013) άρθρο 58 παρ. 1 α) (22 % from tax year 2021), as replaced by ν. 4799/2021 άρθρο 120"

/-- ν. 4172/2013 (ΚΦΕ, consolidated ADA Ε7ΔΠΗ-Φ32, 06.04.2026) άρθρα 62 παρ. 1-3 και 64 παρ. 1 α)-δ):
dividends 5 % («για μερίσματα πέντε τοις εκατό (5%)»), interest 15 % («για τόκους δεκαπέντε τοις εκατό (15%)»),
royalties 20 % («για δικαιώματα (royalties) και λοιπές πληρωμές είκοσι τοις εκατό (20%)»),
technical/management/consulting and similar service fees 20 % («για αμοιβές για τεχνικά έργα, αμοιβές διοίκησης,
αμοιβές για συμβουλευτικές ή παρόμοιες υπηρεσίες είκοσι τοις εκατό (20%)», art. 64(1)(δ)):
0 % to EU/EEA resident legal entities (art. 62(2): «δεν υπόκεινται σε παρακράτηση φόρου»),
20 % to non-EU/EEA resident legal entities (art. 62(3): «υπόκειται σε παρακράτηση φόρου»),
20 % to individuals (art. 62(1)(δ): «όταν ο λήπτης της αμοιβής είναι φυσικό πρόσωπο»). -/
def p8wht : StateWht :=
  { name := "Παρακράτηση φόρου (ΚΦΕ άρθρο 64)", rules := [
    StateRule.plain { kind := .dividend, toCompany := none, minStakeBp := 0, rateBp := 500, statute := "ν. 4172/2013 (ΚΦΕ) άρθρο 64: dividends 5 %" },
    StateRule.plain { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 1500, statute := "ΚΦΕ άρθρο 64: interest 15 %" },
    StateRule.plain { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 2000, statute := "ΚΦΕ άρθρο 64: royalties 20 %" },
    { rule := { kind := .services, toCompany := some true, minStakeBp := 0, rateBp := 0, statute := "ν. 4172/2013 (ΚΦΕ) άρθρο 62 παρ. 2: EU/EEA resident legal entities exempt from WHT on service fees (0 %)" },
      tests := [.euEea true], ifUnknown := .gradeC },
    { rule := { kind := .services, toCompany := some true, minStakeBp := 0, rateBp := 2000, statute := "ν. 4172/2013 (ΚΦΕ) άρθρα 62 παρ. 3 και 64 παρ. 1 δ): technical, management and consulting fees to non-EU/EEA legal entities 20 %" },
      tests := [.euEea false], ifUnknown := .gradeC },
    StateRule.plain { kind := .services, toCompany := some false, minStakeBp := 0, rateBp := 2000, statute := "ν. 4172/2013 (ΚΦΕ) άρθρα 62 παρ. 1 δ) και 64 παρ. 1 δ): technical, management and consulting fees to individuals 20 %" }] }

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1200 Φόρος εισοδήματος νομικών προσώπων", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then [cit.citCharge g.company citStatute] else []) },
   { name := "1200 Παρακράτηση φόρου (ΚΦΕ άρθρο 64) (8)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then p8wht.charges g else []) }]

def absent : List Absent :=
  []

def notes : List String := ["GR 1200: amending act ν. 4799/2021 read (22 % for tax year 2021 onwards); the consolidated ΚΦΕ as in force in 2025 not reached (later amendments of άρθρο 58 not checked)", "GR 1200 withholding (dividend, interest, royalty, services): 2025-06-23"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  p8wht.notes g
  ++ (if g.entity == .company && g.company.interestExpense > 0 then ["interest limitation (ATAD art. 4 transposition) not modelled"] else [])
  ++ (if g.entity == .company then ["group regimes, CFC, transfer pricing and treaties out of scope"] else [])

#guard cit.citTax { profit := 100000, turnover := 10000000 } == 22000
#guard cit.citTax { profit := 1000000, turnover := 10000000 } == 220000
#guard (p8wht.chargeOf { kind := .dividend, amount := 100000, toCompany := true, stakeBp := 0 } {} 0).due == 5000
#guard (p8wht.chargeOf { kind := .dividend, amount := 100000, toCompany := false, stakeBp := 0 } {} 0).due == 5000
#guard (p8wht.chargeOf { kind := .interest, amount := 100000, toCompany := true, stakeBp := 0 } {} 0).due == 15000
#guard (p8wht.chargeOf { kind := .interest, amount := 100000, toCompany := false, stakeBp := 0 } {} 0).due == 15000
#guard (p8wht.chargeOf { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 0 } {} 0).due == 20000
#guard (p8wht.chargeOf { kind := .royalty, amount := 100000, toCompany := false, stakeBp := 0 } {} 0).due == 20000
#guard (p8wht.chargeOf { kind := .services, amount := 100000, toCompany := true, stakeBp := 0 } {} 0).due == 0
#guard (p8wht.chargeOf { kind := .services, amount := 100000, toCompany := true, stakeBp := 0 } { euEea := some true } 0).due == 0
#guard (p8wht.chargeOf { kind := .services, amount := 100000, toCompany := true, stakeBp := 0 } { euEea := some false } 0).due == 20000
#guard (p8wht.chargeOf { kind := .services, amount := 100000, toCompany := false, stakeBp := 0 } {} 0).due == 20000

end GrGlobal.Corporate
