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

/-- ν. 4172/2013 (ΚΦΕ) άρθρο 64 domestic rates -/
def p8wht : Wht :=
  { name := "Παρακράτηση φόρου (ΚΦΕ άρθρο 64)", rules := [
    { kind := .dividend, toCompany := none, minStakeBp := 0, rateBp := 500, statute := "ν. 4172/2013 (ΚΦΕ) άρθρο 64: dividends 5 %" },   { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 1500, statute := "ΚΦΕ άρθρο 64: interest 15 %" },   { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 2000, statute := "ΚΦΕ άρθρο 64: royalties 20 %" }] }

/-- ΚΦΕ άρθρο 64 with treaty-reduced rates (kernel 2.4.0 StateWht).
Source: OECD Corporate Tax Statistics, treaty-based WHT rates,
https://sdmx.oecd.org/public/rest/data/OECD.CTP.TPS,DSD_WHT@DF_WHT_TREATY,1.0/all?format=csvfilewithlabels
(read 2026-11-26; held in xbtest/grids/xb_oecd_wht_treaty_grid/cases_dev.jsonl).
GR–RO interest (10 %): also confirmed from ANAF, https://static.anaf.ro/static/10/Anaf/AsistentaContribuabili_r/Conventii/Grecia.htm
(source_quote "Article 11(2): impozitul … nu va depăşi 10 la sută din suma brută a dobînzilor").
Treaty applies when `treaty: true` on the payment; absent treaty fact books the domestic rate (ifUnknown := .general). -/
def p10grSw : StateWht :=
  { name := p8wht.name, rules :=
    -- Interest treaty rates below domestic 15 % (ΚΦΕ άρθρο 64)
    [ { rule := { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 500,  statute := "GR-AL treaty art. 11: interest 5 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=ALB;MEASURE=WHT_INT;TIME_PERIOD=2026;OBS_VALUE=5" },  tests := [.inStates ["AL"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "GR-BG treaty art. 11: interest 10 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=BGR;MEASURE=WHT_INT;TIME_PERIOD=2026;OBS_VALUE=10" }, tests := [.inStates ["BG"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "GR-CY treaty art. 11: interest 10 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=CYP;MEASURE=WHT_INT;TIME_PERIOD=2026;OBS_VALUE=10" }, tests := [.inStates ["CY"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "GR-DE treaty art. 11: interest 10 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=DEU;MEASURE=WHT_INT;TIME_PERIOD=2026;OBS_VALUE=10" }, tests := [.inStates ["DE"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "GR-EE treaty art. 11: interest 10 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=EST;MEASURE=WHT_INT;TIME_PERIOD=2026;OBS_VALUE=10" }, tests := [.inStates ["EE"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "GR-FI treaty art. 11: interest 10 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=FIN;MEASURE=WHT_INT;TIME_PERIOD=2026;OBS_VALUE=10" }, tests := [.inStates ["FI"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "GR-HU treaty art. 11: interest 10 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=HUN;MEASURE=WHT_INT;TIME_PERIOD=2026;OBS_VALUE=10" }, tests := [.inStates ["HU"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "GR-IL treaty art. 11: interest 10 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=ISR;MEASURE=WHT_INT;TIME_PERIOD=2026;OBS_VALUE=10" }, tests := [.inStates ["IL"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 500,  statute := "GR-KW treaty art. 11: interest 5 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=KWT;MEASURE=WHT_INT;TIME_PERIOD=2026;OBS_VALUE=5" },  tests := [.inStates ["KW"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "GR-LT treaty art. 11: interest 10 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=LTU;MEASURE=WHT_INT;TIME_PERIOD=2026;OBS_VALUE=10" }, tests := [.inStates ["LT"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 800,  statute := "GR-LU treaty art. 11: interest 8 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=LUX;MEASURE=WHT_INT;TIME_PERIOD=2026;OBS_VALUE=8" },  tests := [.inStates ["LU"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "GR-LV treaty art. 11: interest 10 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=LVA;MEASURE=WHT_INT;TIME_PERIOD=2026;OBS_VALUE=10" }, tests := [.inStates ["LV"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "GR-MA treaty art. 11: interest 10 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=MAR;MEASURE=WHT_INT;TIME_PERIOD=2026;OBS_VALUE=10" }, tests := [.inStates ["MA"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "GR-MD treaty art. 11: interest 10 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=MDA;MEASURE=WHT_INT;TIME_PERIOD=2026;OBS_VALUE=10" }, tests := [.inStates ["MD"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 800,  statute := "GR-MT treaty art. 11: interest 8 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=MLT;MEASURE=WHT_INT;TIME_PERIOD=2026;OBS_VALUE=8" },  tests := [.inStates ["MT"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "GR-MX treaty art. 11: interest 10 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=MEX;MEASURE=WHT_INT;TIME_PERIOD=2026;OBS_VALUE=10" }, tests := [.inStates ["MX"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "GR-NO treaty art. 11: interest 10 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=NOR;MEASURE=WHT_INT;TIME_PERIOD=2026;OBS_VALUE=10" }, tests := [.inStates ["NO"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "GR-PL treaty art. 11: interest 10 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=POL;MEASURE=WHT_INT;TIME_PERIOD=2026;OBS_VALUE=10" }, tests := [.inStates ["PL"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "GR-RO treaty art. 11(2): interest 10 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=ROU;MEASURE=WHT_INT;TIME_PERIOD=2026;OBS_VALUE=10; confirmed ANAF Grecia.htm art. 11(2)" }, tests := [.inStates ["RO"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 700,  statute := "GR-SG treaty art. 11: interest 7 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=SGP;MEASURE=WHT_INT;TIME_PERIOD=2026;OBS_VALUE=7" },  tests := [.inStates ["SG"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "GR-UZ treaty art. 11: interest 10 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=UZB;MEASURE=WHT_INT;TIME_PERIOD=2026;OBS_VALUE=10" }, tests := [.inStates ["UZ"], .treaty true], ifUnknown := .general }
    -- Royalty treaty rates below domestic 20 % (ΚΦΕ άρθρο 64)
    , { rule := { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "GR-CA treaty art. 12: royalties 10 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=CAN;MEASURE=WHT_ROY;TIME_PERIOD=2026;OBS_VALUE=10" }, tests := [.inStates ["CA"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 0,    statute := "GR-CY treaty art. 12: royalties 0 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=CYP;MEASURE=WHT_ROY;TIME_PERIOD=2026;OBS_VALUE=0" },  tests := [.inStates ["CY"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "GR-CZ treaty art. 12: royalties 10 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=CZE;MEASURE=WHT_ROY;TIME_PERIOD=2026;OBS_VALUE=10" }, tests := [.inStates ["CZ"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "GR-EE treaty art. 12: royalties 10 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=EST;MEASURE=WHT_ROY;TIME_PERIOD=2026;OBS_VALUE=10" }, tests := [.inStates ["EE"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "GR-FI treaty art. 12: royalties 10 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=FIN;MEASURE=WHT_ROY;TIME_PERIOD=2026;OBS_VALUE=10" }, tests := [.inStates ["FI"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "GR-HU treaty art. 12: royalties 10 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=HUN;MEASURE=WHT_ROY;TIME_PERIOD=2026;OBS_VALUE=10" }, tests := [.inStates ["HU"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 500,  statute := "GR-IT treaty art. 12: royalties 5 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=ITA;MEASURE=WHT_ROY;TIME_PERIOD=2026;OBS_VALUE=5" },  tests := [.inStates ["IT"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "GR-LT treaty art. 12: royalties 10 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=LTU;MEASURE=WHT_ROY;TIME_PERIOD=2026;OBS_VALUE=10" }, tests := [.inStates ["LT"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 700,  statute := "GR-LU treaty art. 12: royalties 7 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=LUX;MEASURE=WHT_ROY;TIME_PERIOD=2026;OBS_VALUE=7" },  tests := [.inStates ["LU"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "GR-LV treaty art. 12: royalties 10 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=LVA;MEASURE=WHT_ROY;TIME_PERIOD=2026;OBS_VALUE=10" }, tests := [.inStates ["LV"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "GR-MA treaty art. 12: royalties 10 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=MAR;MEASURE=WHT_ROY;TIME_PERIOD=2026;OBS_VALUE=10" }, tests := [.inStates ["MA"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 800,  statute := "GR-MD treaty art. 12: royalties 8 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=MDA;MEASURE=WHT_ROY;TIME_PERIOD=2026;OBS_VALUE=8" },  tests := [.inStates ["MD"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 800,  statute := "GR-MT treaty art. 12: royalties 8 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=MLT;MEASURE=WHT_ROY;TIME_PERIOD=2026;OBS_VALUE=8" },  tests := [.inStates ["MT"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "GR-MX treaty art. 12: royalties 10 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=MEX;MEASURE=WHT_ROY;TIME_PERIOD=2026;OBS_VALUE=10" }, tests := [.inStates ["MX"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 700,  statute := "GR-RO treaty art. 12: royalties 7 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=ROU;MEASURE=WHT_ROY;TIME_PERIOD=2026;OBS_VALUE=7" },  tests := [.inStates ["RO"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 700,  statute := "GR-RU treaty art. 12: royalties 7 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=RUS;MEASURE=WHT_ROY;TIME_PERIOD=2026;OBS_VALUE=7" },  tests := [.inStates ["RU"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 700,  statute := "GR-SG treaty art. 12: royalties 7 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=SGP;MEASURE=WHT_ROY;TIME_PERIOD=2026;OBS_VALUE=7" },  tests := [.inStates ["SG"], .treaty true], ifUnknown := .general }
    , { rule := { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "GR-SK treaty art. 12: royalties 10 %; OECD WHT dataset REF_AREA=GRC;COUNTERPART_AREA=SVK;MEASURE=WHT_ROY;TIME_PERIOD=2026;OBS_VALUE=10" }, tests := [.inStates ["SK"], .treaty true], ifUnknown := .general }
    ] ++ p8wht.rules.map StateRule.plain, round := p8wht.round }

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1200 Φόρος εισοδήματος νομικών προσώπων", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then [cit.citCharge g.company citStatute] else []) },
   { name := "1200 Παρακράτηση φόρου (ΚΦΕ άρθρο 64) (8)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then p10grSw.charges g else []) }]

def absent : List Absent :=
  []

def notes : List String := ["GR 1200: amending act ν. 4799/2021 read (22 % for tax year 2021 onwards); the consolidated ΚΦΕ as in force in 2025 not reached (later amendments of άρθρο 58 not checked)", "GR 1200 withholding (dividend, interest, royalty, services): 2025-06-23"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company && g.company.interestExpense > 0 then ["interest limitation (ATAD art. 4 transposition) not modelled"] else [])
  ++ (if g.entity == .company then ["group regimes, CFC and transfer pricing not modelled"] else [])

#guard cit.citTax { profit := 100000, turnover := 10000000 } == 22000
#guard cit.citTax { profit := 1000000, turnover := 10000000 } == 220000
#guard p8wht.amount { kind := .dividend, amount := 100000, toCompany := true, stakeBp := 0 } == 5000
#guard p8wht.amount { kind := .dividend, amount := 100000, toCompany := false, stakeBp := 0 } == 5000
#guard p8wht.amount { kind := .interest, amount := 100000, toCompany := true, stakeBp := 0 } == 15000
#guard p8wht.amount { kind := .interest, amount := 100000, toCompany := false, stakeBp := 0 } == 15000
#guard p8wht.amount { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 0 } == 20000
#guard p8wht.amount { kind := .royalty, amount := 100000, toCompany := false, stakeBp := 0 } == 20000
#guard p8wht.amount { kind := .services, amount := 100000, toCompany := true, stakeBp := 0 } == 0
#guard (p8wht.ruleFor { kind := .services, amount := 100000, toCompany := true, stakeBp := 0 }).isNone
#guard p8wht.amount { kind := .services, amount := 100000, toCompany := false, stakeBp := 0 } == 0
#guard (p8wht.ruleFor { kind := .services, amount := 100000, toCompany := false, stakeBp := 0 }).isNone

end GrGlobal.Corporate
