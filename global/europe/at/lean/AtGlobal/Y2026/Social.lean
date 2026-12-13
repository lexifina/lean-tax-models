import AtGlobal.Social
import AtGlobal.Y2026.Pit.Household
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-! # Austria 2026: 2200 employer KV and PV on the 2026 Höchstbeitragsgrundlage (builder 5; FLAF, AV, IESG, UV and WBF added by reviewer G3, 2026-11-23)

RESEARCH_ERRATA (at, SV-Werte 2026, reviewer C2, A): BGBl. II Nr. 263/2025, tägliche Höchstbeitragsgrundlage 215,00 ->
231,00 € (monthly 6 930 €, Sonderzahlungen 13 860 € by ASVG § 45 (3), § 54): 12 x 6 930 + 13 860 = 97 020 € a year;
Geringfügigkeitsgrenze 551,10 € unchanged (ASVG § 810 (3)). a reviewer (at 17, 18): ASVG § 51 Dienstgeber 3,78 % (KV)
and 12,55 % (PV) untouched 2025-01-01..2026-11-22 (A). The family's other parts (FLAF-DB, AV, IESG, UV, WBF,
Kommunalsteuer): reviewer G3 adds them for 2026 (research at 19 (FLAF 3,7 % ab 2025, A) and at 20 (UV 1,1 %, A; IESG-Zuschlag 0,10 %, B); AV 2,95 % (AMPFG § 2 since 1.1.2024) and WBF 0,5 % (WBFBG § 3) as read by reviewer H2): the
2025 rates, with the 2026 Höchstbeitragsgrundlage 97 020 € as ceiling of AV, IESG and UV, and 12 x 6 930 = 83 160 € for the WBF (allgemeine Beitragsgrundlage, no Sonderzahlungen). -/

/-! nc1: FLAG1967 §41(4)(f), official RIS Fassung vom26.11.2026,
https://www.ris.bka.gv.at/GeltendeFassung.wxe?Abfrage=Bundesnormen&Gesetzesnummer=10008220&FassungVom=2026-11-26
source SHA2564a2078b77645a910dc1bbdad8e2a0268e7907e5b47be92ab3ed1c501b21dd45f.
Operative words: "Arbeitslöhne von Personen, die ab dem Kalendermonat gewährt
werden, der dem Monat folgt, in dem sie das60.Lebensjahr vollendet haben".
§41(5): "Ab dem Kalenderjahr2025 beträgt der Beitrag3,7v.H.der Beitragsgrundlage".
2026 rate unchanged. Household wages only; full-year age61+ qualifies,
age60 needs atFlafAgeExemptFullYear=true to declare every paid month follows
the birthdaymonth. Partial-year timing and mixed company workforce remain
uncomputed. 2025 retains its existing constant-age profile and outputs.
-/

/-! 27November2026: IESG§12(2) employer surcharge.
Original words in2025/2026: "Für Personen, die das 63. Lebensjahr vollendet
haben, ist ab Beginn des folgenden Kalendermonates kein Zuschlag zu entrichten."
2025 official RIS§12, version1January2025:
https://www.ris.bka.gv.at/NormDokument.wxe?Abfrage=Bundesnormen&Gesetzesnummer=10008418&FassungVom=2025-01-01&Paragraf=12
SHA256 fd26d5026c8babff9260c6ceb34e52e379ee1327fc2fc92bc5e1956072b59185.
2026 official RIS§12, version1January2026:
https://www.ris.bka.gv.at/NormDokument.wxe?Abfrage=Bundesnormen&Gesetzesnummer=10008418&FassungVom=2026-01-01&Paragraf=12
SHA256 e2ea30a102518cba179e5a5c7f631eabd8617ff4d59bbebe5647178ba4089983.
§29: "gilt für Personen, die nach dem 31. Dezember 1952 geboren sind";
the older cohort retains§12(2) at31December2012, "das 60. Lebensjahr vollendet".
https://www.ris.bka.gv.at/NormDokument.wxe?Abfrage=Bundesnormen&Gesetzesnummer=10008418&FassungVom=2026-01-01&Paragraf=29
SHA256 3ef8ac1cd863a88f28184da21f41d8316d7975a2a01cd0b12037c741ad5a7c49.
https://www.ris.bka.gv.at/NormDokument.wxe?Abfrage=Bundesnormen&Gesetzesnummer=10008418&FassungVom=2012-12-31&Paragraf=12
SHA256 e77df983df6daef52a667eec27bbc911dc4204f27a3bce94d02b642f71c5c5cd.
Both cohorts therefore qualify at full-year age64+. No new input flag;
age63 alone does not establish the wage months after the birthday month.
Household wages only; company age mix, apprentice/status exclusions and
partial-year birthday proration remain outside this correction.
2025/2026 rate unchanged: VO§1 "wird ab dem 1. Jänner 2022 mit 0,1 vH festgesetzt".
https://www.ris.bka.gv.at/GeltendeFassung.wxe?Abfrage=Bundesnormen&Gesetzesnummer=20011768&FassungVom=2026-11-26
SHA256 49a886e26ec4449a2dd4caef2e0e0ceb77a9a80074f879e09ce7c3c83b3f2155.
Held2025 VO and both2026 dated VO copies/quotes: household/nc1/AT_SCOPE.
-/

/-! 27November2026: employer AV full-year age64+ in2025/2026.
AlVG Art I §1(2)(e); years [2025]
https://www.ris.bka.gv.at/NormDokument.wxe?Abfrage=Bundesnormen&Gesetzesnummer=10008407&FassungVom=2025-01-01&Artikel=1&Paragraf=1
Version: AlVG1977 Art1 section1 official1January2025,older-worker insurance exemption; SHA256 b6dacdb10c0e3785f33377404a00620ebf40919ce6eb2fe96c4ad2ff52cd76b4
Original: Personen, denen eine im § 22 Abs. 1 genannte Leistung zuerkannt wurde oder welche die Anspruchsvoraussetzungen für eine im § 22 Abs. 1 genannte Leistung, ausgenommen die Korridorpension, erfüllen, oder die jenes Lebensalter, das ein Jahr nach dem gesetzlichen Mindestalter für eine Korridorpension liegt, vollendet haben, ab dem Beginn des folgenden Kalendermonats; 
APG §4(2); years [2025]
https://www.ris.bka.gv.at/NormDokument.wxe?Abfrage=Bundesnormen&Gesetzesnummer=20003831&FassungVom=2025-01-01&Paragraf=4
Version: APG section4 official1January2025,corridor age and birth-cohort transition; SHA256 8214b651b348f3d3931ec1ef4df0c5e244f853bba9c6909023bd0ec45c773440
Original: (2) Absatz 2, Abweichend von Abs. 1 kann die Alterspension bereits nach Vollendung des 62. Lebensjahres beansprucht werden (Korridorpension), wenn die versicherte Person Abweichend von Absatz eins, kann die Alterspension bereits nach Vollendung des 62. Lebensjahres beansprucht werden (Korridorpension), wenn die versicherte Person 1. Ziffer eins mindestens 480 für die Leistung zu berücksichtigende Versicherungsmonate nach diesem oder einem anderen Bundesgesetz erworben hat und 2. Ziffer 2 am Stichtag (§ 223 Abs. 2 ASVG) weder einer Pflichtversicherung in der Pensionsversicherung auf Grund einer Erwerbstätigkeit unterliegt noch ein Erwerbseinkommen bezieht, welches das nach § 5 Abs. 2 ASVG jeweils in Betracht kommende Monatseinkommen übersteigt. am Stichtag (Paragraph 223, Absatz 2, ASVG) weder einer Pflichtversicherung in der Pensionsversicherung auf Grund einer Erwerbstätigkeit unterliegt noch ein Erwerbseinkommen bezieht, welches das nach Paragraph 5, Absatz 2, ASVG jeweils in Betracht kommende Monatseinkommen übersteigt. 
AlVG Art I §1(2)(e); years [2026]
https://www.ris.bka.gv.at/NormDokument.wxe?Abfrage=Bundesnormen&Gesetzesnummer=10008407&FassungVom=2026-01-01&Artikel=1&Paragraf=1
Version: AlVG1977 Art1 section1 official1January2026,older-worker insurance exemption; SHA256 a148aba9d4dbe387288764a19c64639776c82daa09722df43f0cd47510c25175
Original: Personen, denen eine im § 22 Abs. 1 genannte Leistung zuerkannt wurde oder welche die Anspruchsvoraussetzungen für eine im § 22 Abs. 1 genannte Leistung, ausgenommen die Korridorpension, erfüllen, oder die jenes Lebensalter, das ein Jahr nach dem gesetzlichen Mindestalter für eine Korridorpension liegt, vollendet haben, ab dem Beginn des folgenden Kalendermonats; 
APG §4(2); years [2026]
https://www.ris.bka.gv.at/NormDokument.wxe?Abfrage=Bundesnormen&Gesetzesnummer=20003831&FassungVom=2026-01-01&Paragraf=4
Version: APG section4 official1January2026,corridor age and birth-cohort transition; SHA256 546460a73efce7c336c0ee3252c64b93942e67904ab3b3b3f0e360e18db4397e
Original: (2) Absatz 2, Abweichend von Abs. 1 kann die Alterspension bereits nach Vollendung des 63. Lebensjahres beansprucht werden (Korridorpension), wenn die versicherte Person Abweichend von Absatz eins, kann die Alterspension bereits nach Vollendung des 63. Lebensjahres beansprucht werden (Korridorpension), wenn die versicherte Person 1. Ziffer eins mindestens 504 für die Leistung zu berücksichtigende Versicherungsmonate nach diesem oder einem anderen Bundesgesetz erworben hat und 2. Ziffer 2 am Stichtag (§ 223 Abs. 2 ASVG) weder einer Pflichtversicherung in der Pensionsversicherung auf Grund einer Erwerbstätigkeit unterliegt noch ein Erwerbseinkommen bezieht, welches das nach § 5 Abs. 2 ASVG jeweils in Betracht kommende Monatseinkommen übersteigt. am Stichtag (Paragraph 223, Absatz 2, ASVG) weder einer Pflichtversicherung in der Pensionsversicherung auf Grund einer Erwerbstätigkeit unterliegt noch ein Erwerbseinkommen bezieht, welches das nach Paragraph 5, Absatz 2, ASVG jeweils in Betracht kommende Monatseinkommen übersteigt. 
AMPFG §10(46); years [2026]
https://www.ris.bka.gv.at/NormDokument.wxe?Abfrage=Bundesnormen&Gesetzesnummer=10008903&FassungVom=2026-01-01&Paragraf=10
Version: AMPFG section10 official1January2026,fixed older-cohort transition; SHA256 85bdf94a7d66701b0125eb8169e5fdc1d7ffa484719b9c60739764e66441b976
Original: (46) Absatz 46, § 2 in der Fassung des 2. Stabilitätsgesetzes 2012, BGBl. I Nr. 35/2012 , tritt mit 1. Jänner 2013 in Kraft und gilt für Personen, die nach dem 1. Juni 1953 geboren wurden. Für Personen, die vor dem 2. Juni 1953 geboren wurden, gilt § 2 weiterhin in der Fassung des Bundesgesetzes BGBl. I Nr. 39/2011 . Paragraph 2, in der Fassung des 2. Stabilitätsgesetzes 2012, Bundesgesetzblatt Teil eins, Nr. 35 aus 2012,, tritt mit 1. Jänner 2013 in Kraft und gilt für Personen, die nach dem 1. Juni 1953 geboren wurden. Für Personen, die vor dem 2. Juni 1953 geboren wurden, gilt Paragraph 2, weiterhin in der Fassung des Bundesgesetzes Bundesgesetzblatt Teil eins, Nr. 39 aus 2011,. 
AMPFG §10(46); years [2025]
https://www.ris.bka.gv.at/GeltendeFassung.wxe?Abfrage=Bundesnormen&Gesetzesnummer=10008903&FassungVom=2025-07-01
Version: AMPFG official held consolidation 1 July 2025; SHA256 93d14d7973edbe775203d160cd29004f844dfefca0d94af9693ec7858a385337
Original: (46) Absatz 46, § 2 in der Fassung des 2. Stabilitätsgesetzes 2012, BGBl. I Nr. 35/2012 , tritt mit 1. Jänner 2013 in Kraft und gilt für Personen, die nach dem 1. Juni 1953 geboren wurden. Für Personen, die vor dem 2. Juni 1953 geboren wurden, gilt § 2 weiterhin in der Fassung des Bundesgesetzes BGBl. I Nr. 39/2011 . Paragraph 2, in der Fassung des 2. Stabilitätsgesetzes 2012, Bundesgesetzblatt Teil eins, Nr. 35 aus 2012,, tritt mit 1. Jänner 2013 in Kraft und gilt für Personen, die nach dem 1. Juni 1953 geboren wurden. Für Personen, die vor dem 2. Juni 1953 geboren wurden, gilt Paragraph 2, weiterhin in der Fassung des Bundesgesetzes Bundesgesetzblatt Teil eins, Nr. 39 aus 2011,. 
AMPFG §2(8), fixed BGBl I39/2011 via §10(46); years [2025, 2026]
https://www.ris.bka.gv.at/NormDokument.wxe?Abfrage=Bundesnormen&Gesetzesnummer=10008903&FassungVom=2011-07-01&Paragraf=2
Version: AMPFG section2 at1July2011;verify BGBlI39/2011 fixed law for bornbefore2June1953; SHA256 2cb75edc3d1a52bfc4ea60439fc8e7ff15a8b110bf81c05596507577a617ec4e
Original: (8) Absatz 8, Für Personen, die der Pflichtversicherung unterliegen und das 58. Lebensjahr vor dem 1. Juni 2011 vollendet haben, ist der Arbeitslosenversicherungsbeitrag ab dem Beginn des auf die Erreichung dieses Lebensalters folgenden Kalendermonates aus Mitteln der Arbeitslosenversicherung zu tragen. Ab 1. Jänner 2016 ist für Personen, die der Pflichtversicherung unterliegen und das 58. Lebensjahr vollendet haben, der Arbeitslosenversicherungsbeitrag ab dem Beginn des auf die Erreichung dieses Lebensalters folgenden Kalendermonates aus Mitteln der Arbeitslosenversicherung zu tragen. Ab 1. Jänner 2018 ist für Personen, die der Pflichtversicherung unterliegen und das 57. Lebensjahr vollendet haben, der Arbeitslosenversicherungsbeitrag ab dem Beginn des auf die Erreichung dieses Lebensalters folgenden Kalendermonates aus Mitteln der Arbeitslosenversicherung zu tragen. 
APG §38(1), (2)(1); years [2026]
https://www.ris.bka.gv.at/NormDokument.wxe?Abfrage=Bundesnormen&Gesetzesnummer=20003831&FassungVom=2026-01-01&Paragraf=38
Version: Official section38 in force1January2026,AV scope cross-reference; SHA256 e82e43259dea1c653bba14d4003442b9de1a8b21b4b3f9928c3ad269d2c664a1
Original: (1) Absatz eins, § 4 Abs. 2 in der Fassung des Budgetbegleitgesetzes 2025, BGBl. I Nr. 25/2025 , tritt mit 1. Jänner 2026 in Kraft. Paragraph 4, Absatz 2, in der Fassung des Budgetbegleitgesetzes 2025, Bundesgesetzblatt Teil eins, Nr. 25 aus 2025,, tritt mit 1. Jänner 2026 in Kraft. (2) Absatz 2, § 4 Abs. 2 in der Fassung des genannten Bundesgesetzes ist nur auf Versicherungsfälle anzuwenden, in denen der Stichtag nach dem 31. Dezember 2025 liegt, und zwar so, dass Paragraph 4, Absatz 2, in der Fassung des genannten Bundesgesetzes ist nur auf Versicherungsfälle anzuwenden, in denen der Stichtag nach dem 31. Dezember 2025 liegt, und zwar so, dass 1. Ziffer eins an die Stelle des vollendeten 63. Lebensjahres in § 4 Abs. 2 einleitender Satz das in der rechten Spalte genannte Alter (in vollendeten Jahren und Monaten) tritt, wenn die versicherte Person in dem in der linken Spalte genannten Zeitraum geboren ist: an die Stelle des vollendeten 63. Lebensjahres in Paragraph 4, Absatz 2, einleitender Satz das in der rechten Spalte genannte Alter (in vollendeten Jahren und Monaten) tritt, wenn die versicherte Person in dem in der linken Spalte genannten Zeitraum geboren ist: Vor dem 1. Jänner 1964 62 Jahre 1. Jänner 1964 bis 31. März 1964 62 Jahre und 2 Monate 1. April 1964 bis 30. Juni 1964 62 Jahre und 4 Monate 1. Juli 1964 bis 30. September 1964 62 Jahre und 6 Monate 1. Oktober 1964 bis 31. Dezember 1964 62 Jahre und 8 Monate 1. Jänner 1965 bis 31. März 1965 62 Jahre und 10 Monate 
Existing annual adult.age64+ implies all wage months follow the63rd birthdaymonth.
AlVG age branch is independent of pension entitlement;2026APG§38 preserves
corridor minimum62 for birth before1964. The older pre2June1953 cohort's
fixed2011AMPFG§2(8) is funded by insurance from age57 since2018.
No new confirmation input; employer rate/base/caps unchanged. Age63monthly
timing, earlier pension-entitlement relief, apprentices, mixed employment,
company age distribution and employee AV/PIT counterpart remain uncomputed.
Other year keys retain their prior behavior; this national rule has no province.
-/

namespace AtGlobal.Y2026.Social
open TaxKernel TaxKernel.Global

/-- BGBl. II Nr. 263/2025 § 1 Z 2 (in force 1 January 2026): "die tägliche Höchstbeitragsgrundlage auf Grund des
§ 108 Abs. 3 ASVG mit 231,00 €" (whole euros). -/
def hbglDay26 : Int := 231
/-- ASVG § 45 (1): a calendar month counts 30 days, 30 x 231 = 6 930 € a month. -/
def hbglMonth26 : Int := 30 * hbglDay26
/-- ASVG § 54 (1): Sonderzahlungen up to "60fachen Betrag" of the daily ceiling, 60 x 231 = 13 860 € a year. -/
def hbglSz26 : Int := 60 * hbglDay26

def hbgl26 : Int := 12 * hbglMonth26 + hbglSz26

def kv : Contribution := { AtGlobal.Social.c0 with ceiling := hbgl26 }

-- provenance: property (well-formedness of the parameter record)
theorem kv_valid : TaxKernel.Contribution.wf kv = true := by decide
def pv : Contribution := Contribution.withContribId ( { AtGlobal.Social.c1 with ceiling := hbgl26 }) ⟨"AtGlobal.Social.c1"⟩

-- provenance: property (well-formedness of the parameter record)
theorem pv_valid : TaxKernel.Contribution.wf pv = true := by decide

def ev : String := "; 2026: Höchstbeitragsgrundlage 231 € a day = 6 930 € a month, Sonderzahlungen 13 860 € (ASVG § 45 (1), (3), § 54; BGBl. II Nr. 263/2025): 83 160 € ordinary and 13 860 € special yearly ceilings"

def contribs26 : List (Contribution × String) :=
  [(kv, "ASVG § 51 (1) Z 1 lit. b, (3): Dienstgeber 3,78 %" ++ ev), (pv, "ASVG § 51 (3) Z 2: Dienstgeber 12,55 %" ++ ev)]

def charges (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then
    if g.company.payroll ≤ 0 then [] else
    contribs26.map fun (c, st) =>
      AtGlobal.Social.companyContribution args g c .sscEmployer st hbglMonth26
  else
    (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages && !(AtGlobal.Social.marginalEmployment args g a.wages))).flatMap fun (a, i) =>
      contribs26.map fun (c, st) =>
        let raw := ((TaxKernel.K.«adults».arr g.household.raw).toList).getD i Lean.Json.null
        let reduced := c.isContrib pv && AtGlobal.Social.pensionDeferralEligible args g a i hbglMonth26
        charge .sscEmployer c.name a.wages (fun x => if reduced then AtGlobal.Social.pensionDeferralBase x (AtGlobal.Social.equalPayments args g) hbglMonth26 else AtGlobal.Social.cappedEqualBase args g raw x hbglMonth26) (fun x => if reduced then AtGlobal.Social.pensionDeferralEmployer a.wages (AtGlobal.Social.equalPayments args g) hbglMonth26 else c.amount x) (event := s!"adult {i + 1}") (level := .social)
          (bearer := .employer) (statute := if reduced then st ++ "; ASVG § 51 Abs. 7: pension insurance funds half for qualified deferral months" else st)

/-- KommStG 1993 § 9 (3 %) for 2026 (builder B1, research at 21, reviewer H2, A): § 9 in force since 19.12.2001, RIS Fassung
vom 22.11.2026; charged as in 2025 (company payroll spread over employees; each adult's wages, geringfügig included). -/
def komm26 : String :=
  "KommStG 1993 § 9: 3% der Bemessungsgrundlage (§ 5); 2026: § 9 unchanged since 19.12.2001 (RIS Fassung vom 22.11.2026)"

def kommCharges (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then
    if g.company.payroll ≤ 0 then [] else
    let n : Int := max 1 (g.company.employees : Int)
    let avg := g.company.payroll / n
    [charge .payroll AtGlobal.Social.c5.name g.company.payroll id (fun _ => n * AtGlobal.Social.c5.amount avg) (event := "payroll")
      (level := .social) (statute := komm26)]
  else
    (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).map fun (a, i) =>
      charge .payroll AtGlobal.Social.c5.name a.wages (AtGlobal.Social.smallPayrollBase args g a i false) (fun x => AtGlobal.Social.c5.amount x) (event := s!"adult {i + 1}")
        (level := .social) (bearer := .employer) (statute := komm26)

/-- 2026 Dienstgeber contributions beside KV and PV (reviewer G3): the 2025 rates (c2 FLAF 3,7 %, no ceiling; c3 AV 2,95 %, c4 IESG-Zuschlag 0,10 %, cUV 1,1 %) on the 2026 ceiling, WBF 0,5 % to 12 x 6 930. -/
def c2 : Contribution := Contribution.withContribId ( AtGlobal.Social.c2) ⟨"AtGlobal.Social.c2"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c2_valid : TaxKernel.Contribution.wf c2 = true := by decide
def c3 : Contribution := Contribution.withContribId ( { AtGlobal.Social.c3 with ceiling := hbgl26 }) ⟨"AtGlobal.Social.c3"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c3_valid : TaxKernel.Contribution.wf c3 = true := by decide
def c4 : Contribution := Contribution.withContribId ( { AtGlobal.Social.c4 with ceiling := hbgl26 }) ⟨"AtGlobal.Social.c4"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c4_valid : TaxKernel.Contribution.wf c4 = true := by decide
def cUV : Contribution := { AtGlobal.Social.cUV with ceiling := hbgl26 }

-- provenance: property (well-formedness of the parameter record)
theorem cUV_valid : TaxKernel.Contribution.wf cUV = true := by decide
def cUVg : Contribution := AtGlobal.Social.cUVg

-- provenance: property (well-formedness of the parameter record)
theorem cUVg_valid : TaxKernel.Contribution.wf cUVg = true := by decide
def cWBF : Contribution := { AtGlobal.Social.cWBF with ceiling := 12 * hbglMonth26 }

-- provenance: property (well-formedness of the parameter record)
theorem cWBF_valid : TaxKernel.Contribution.wf cWBF = true := by decide

def st2 : String := "FLAG 1967 § 41 (5): ab 2025 3,7 v.H. (2026 unchanged, RIS Fassung vom 22.11.2026)"
def st3 : String := "AMPFG § 2 (1), (3): 5,9 vH, Dienstgeber die Hälfte" ++ ev
def st4 : String := "IESG § 12 (1) Z 4, (2); IESG-ZuschlagsVO § 1: 0,1 vH (RIS 1.1.2026 and 26.11.2026)" ++ ev
def stUV : String := "ASVG § 51 (1) Z 2, (3): 1,1% (Dienstgeber zur Gänze); (6): from age 60 paid by the Unfallversicherung" ++ ev
def stUVg : String := "ASVG § 5 (2), § 53a (1), § 54 (5), § 810 (3): Unfallversicherung 1,1% (geringfügig Beschäftigte)"
def stWBF : String := "WBFBG § 3 (1) a, (2): 5 v. T. der allgemeinen Beitragsgrundlage (12 regular equal payments, at most 83 160 € in 2026: 12 x 6 930)"

/-- WBFG 2018 §§ 1–2: compare the original filing years before using the dated employment facts. -/
def wbfYearsMatch (g : CanonGlobal) : Bool :=
  let original := (g.raw.getObjVal? TaxKernel.K.«household».name).toOption.getD g.raw
  g.year == 2026 && AtTax26.viennaWbfYearOk g.raw && AtTax26.viennaWbfYearOk original

def wbfRoute (previous : CanonGlobal → HouseholdLine) (g : CanonGlobal) : HouseholdLine :=
  let household := previous g
  if wbfYearsMatch g then household else
    let adults := TaxKernel.K.«adults».arr household.raw
    if !adults.any (fun adult => (adult.getObjVal? TaxKernel.K.«atWbfViennaOegkCoveredYear».name).isOk) then household else
      { household with raw := household.raw.setObjVal! TaxKernel.K.«adults».name (Lean.Json.arr (adults.map fun adult =>
        if (adult.getObjVal? TaxKernel.K.«atWbfViennaOegkCoveredYear».name).isOk then adult.setObjVal! TaxKernel.K.«atWbfViennaOegkCoveredYear».name Lean.Json.null else adult)) }

def wbfCovered (args : List String) (g : CanonGlobal) (adult : Lean.Json) : Bool :=
  wbfYearsMatch g && AtTax26.viennaWbfEligible g.household.raw adult
    ((AtTax26.parseOpts args).payments.getD (AtGlobal.Social.equalPayments args g))

/-- WBFG 2018 § 2(1),(3),(4), Wiener Tarif § 1(1): same monthly general base and rate as the employee. -/
def employerWbf (args : List String) (g : CanonGlobal) (adult : Lean.Json) (wages : Int) (event : String) : Charge :=
  if wbfCovered args g adult then
    charge .sscEmployer cWBF.name wages (fun annual => min annual (12 * AtTax26.yp2026.hbglMonth / 100))
      (fun annual => divR .halfUp (12 * AtTax26.r2 (AtTax26.viennaWbfRate * divR .halfUp (100 * annual) 12)) 100)
      (event := event) (level := .social) (bearer := .employer)
      (statute := "WBFG 2018 §§ 1–2; Wiener Wohnbauförderungsbeitragstarif 2018 § 1 Abs. 1: jeweils 0,75 % (2026)")
  else charge .sscEmployer cWBF.name wages (AtGlobal.Social.regularPayFor args g) (fun base => cWBF.amount base)
    (event := event) (level := .social) (bearer := .employer) (statute := stWBF)

/-- FLAF, AV, IESG on a household adult's wages (not geringfügig), UV, WBF as in 2025. -/
def moreCharges (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then
    if g.company.payroll ≤ 0 then [] else
    [(c2, st2, Oecd.payroll), (c3, st3, .sscEmployer), (c4, st4, .sscEmployer)].map fun (c, st, o) =>
      AtGlobal.Social.companyContribution args g c o st hbglMonth26
  else
    (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
      let raw := ((TaxKernel.K.«adults».arr g.household.raw).toList).getD i Lean.Json.null
      let ev_ := s!"adult {i + 1}"
      let birthday := AtGlobal.Social.flafBirthdayMonth args g a i
      let avBirthday := AtGlobal.Social.avAge63BirthdayMonth args g a i
      -- FLAG 1967 §41(4)(f): every wage month follows the 60th birthday
      -- when attained age is above 60. At age 60, the explicit fact declares
      -- that all wage months are after that birthday month.
      let fullYearAgeExempt := a.age > 60 ||
        (a.age >= 60 && (g.household.bool? "atFlafAgeExemptFullYear").getD false)
      let flaf := if fullYearAgeExempt then [] else
        [charge .payroll c2.name a.wages (fun x => if AtGlobal.Social.smallPayrollEligible args g a i then AtGlobal.Social.smallPayrollBase args g a i true x else if birthday > 0 then AtGlobal.Social.flafPayableBase args g raw x birthday else x) (fun x => c2.amount x) (event := ev_)
          (level := .social) (bearer := .employer) (statute := st2)]
      if AtGlobal.Social.marginalEmployment args g a.wages then
        flaf ++ [charge .sscEmployer cUVg.name a.wages id (fun x => cUVg.amount x) (event := ev_) (level := .social) (bearer := .employer) (statute := stUVg)]
          ++ AtGlobal.Social.marginalLevy args g raw a.wages ev_
      else
        flaf ++ (if a.age > 63 || AtGlobal.Social.avAge63Exempt g a i then [] else [charge .sscEmployer c3.name a.wages (fun x => if avBirthday > 0 then AtGlobal.Social.avAge63BirthdayBase args g raw x hbglMonth26 avBirthday else AtGlobal.Social.cappedEqualBase args g raw x hbglMonth26) (fun x => c3.amount x) (event := ev_) (level := .social) (bearer := .employer) (statute := st3)])
        ++ (if a.age > 63 || AtGlobal.Social.avAge63Exempt g a i then [] else [charge .sscEmployer c4.name a.wages (fun x => if avBirthday > 0 then AtGlobal.Social.avAge63BirthdayBase args g raw x hbglMonth26 avBirthday else AtGlobal.Social.cappedEqualBase args g raw x hbglMonth26) (fun x => c4.amount x) (event := ev_) (level := .social) (bearer := .employer) (statute := st4)])
        ++ (if a.age < 60 then [charge .sscEmployer cUV.name a.wages (fun x => AtGlobal.Social.cappedEqualBase args g raw x hbglMonth26) (fun x => cUV.amount x) (event := ev_) (level := .social) (bearer := .employer) (statute := stUV)] else [])
        ++ [employerWbf args g raw a.wages ev_]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard AtGlobal.Social.c5.amount 50000 == 1500
#guard AtGlobal.Social.c5.name == "Kommunalsteuer"

def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.payroll, .sscEmployer], run := fun args g _ => charges args g ++ moreCharges args g ++ kommCharges args g }]

def unsupported26 (args : List String) (g : CanonGlobal) : List String :=
  (if (TaxKernel.K.«adults».arr g.household.raw).any (fun adult =>
      ((adult.getObjVal? TaxKernel.K.«atWbfViennaOegkCoveredYear».name).isOk || adult.getObjValD TaxKernel.K.«atViennaSoleEmployeeFullYear».name == Lean.Json.bool true) &&
      !(wbfCovered args g adult)) then
    ["WBFG 2018 §§ 1–2: the Vienna tariff is not applied without the confirmed year, covered employment, fixed workplace and twelve regular wage payments"] else []) ++
  (if (g.entity == .company && g.company.payroll > 0) || g.household.adults.any (fun a => 0 < a.wages) then
    ["2026 employer contributions: KV, PV, AV, IESG-Zuschlag, Unfallversicherung on the 2026 ceiling 97 020 €, Dienstgeberbeitrag zum FLAF, Wohnbauförderungsbeitrag (83 160 €), Kommunalsteuer (reviewer G3 added FLAF, AV, IESG, UV, WBF); IESG-ZuschlagsVO § 1: 0,1 vH read for 2026; IESG § 12 (2): full-year age 64+ exempt, age 63 requires monthly birthday facts; apprentices' AV 2,3 % and pension-entitlement/within-year AV age exemptions not applied; household full-year age 64+ exempt from employer AV; geringfügige Beschäftigung: DAG § 1 adds an employer levy attributable to this job only with dated ordinary ASVG coverage and confirmed qualifying monthly employer payroll"]
  else []) ++ (if g.entity == .household && AtGlobal.Social.equalPayments args g != 14 && g.household.adults.zipIdx.any (fun (a, i) => divR .halfUp (100 * a.wages) (AtGlobal.Social.equalPayments args g) > 100 * hbglMonth26 && !(AtGlobal.Social.separateCeilingsApply args g (((TaxKernel.K.«adults».arr g.household.raw).toList).getD i Lean.Json.null))) then ["ASVG §§ 45, 54: separate ceilings with additional wage concepts are not computed"] else []) ++ AtGlobal.Social.unsupportedSmallPayroll args g ++ AtGlobal.Social.unsupportedFlafBirthday args g ++ AtGlobal.Social.unsupportedAvAge63 args g ++ AtGlobal.Social.unsupportedCombinedSocial args g ++ AtGlobal.Social.unsupportedDeferral args g hbglMonth26

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard hbgl26 == 97020
-- provenance: statute (BGBl. II Nr. 263/2025 § 1 Z 2: 231,00 € a day; ASVG § 45 (1) 30 days, § 54 (1) 60 days)
-- 30 x 231 = 6 930; 60 x 231 = 13 860; 12 x 6 930 + 13 860 = 97 020
#guard hbglMonth26 == 6930
#guard hbglSz26 == 13860
-- below both ceilings nothing changes; at and above 97 020 the 2026 ceiling binds (2025: 90 300)
#guard kv.amount 50000 == AtGlobal.Social.c0.amount 50000
#guard pv.amount 50000 == AtGlobal.Social.c1.amount 50000
#guard kv.amount 200000 == kv.amount 97020
#guard AtGlobal.Social.c1.amount 200000 == AtGlobal.Social.c1.amount 90300
#guard pv.amount 95000 > AtGlobal.Social.c1.amount 95000
#guard pv.amount 50000 == 6275
#guard c2.amount 50000 == 1850
#guard c2.amount 200000 == 7400
#guard c3.amount 50000 == 1475
#guard c3.amount 200000 == c3.amount 97020
#guard c3.amount 200000 == 2862
#guard c4.amount 50000 == 50
#guard c4.amount 200000 == 97
#guard cUV.amount 50000 == 550
#guard cUV.amount 200000 == 1067
#guard cUVg.amount 444 == 5
#guard cWBF.amount (AtGlobal.Social.regularPay 70000) == 300
#guard cWBF.amount (AtGlobal.Social.regularPay 200000) == 415

end AtGlobal.Y2026.Social
