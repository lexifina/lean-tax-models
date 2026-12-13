import AtGlobal.Pit
import AtGlobal.HouseholdConcepts
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# AT 2025: employer social contributions (2200) and payroll taxes (3000)

Source: RIS Fassung vom 01.07.2025: ASVG (the 1.x model's `asvg_2025-07-01`), FLAG 1967 (`at/law/flag_2025-07-01.html`); Höchstbeitragsgrundlage from the 1.x model's parameters (ASVG § 45, § 54).
* ASVG § 51: "beläuft sich der Beitragsteil des/der Versicherten auf 3,87%, des Dienstgebers/der Dienstgeberin auf 3,78%"; "in der Pensionsversicherung ... des Dienstgebers auf 12,55%"
* AtTax.Params: Höchstbeitragsgrundlage "6 450 € per month"; Sonderzahlungen to "60fachen" daily amount (12 900 €): annual 12 × 6 450 + 12 900 = 90 300 €
* FLAG § 41 (5): "Ab dem Kalenderjahr 2025 beträgt der Beitrag 3,7 v.H. der Beitragsgrundlage"

## FT review (2026-11-21, third pass): the other employer contributions and the Kommunalsteuer
RIS Fassung vom 01.07.2025 (`at/law/ampfg_*`, `iesg_*`, `iesg_zuschlagsvo_*`, `wbfbg_*`; ASVG the 1.x model's
`germanic/at/law/asvg_2025-07-01.txt`; KommStG 1993 fetched 2026-11-21, Gesetzesnummer 10004841, `at/law/kommstg1993_2025-07-01.html`;
the `kommstg_2025-07-01.*` saved earlier is another act):
* **ASVG § 51 (1) Z 2**: "in der Unfallversicherung 1,1% der allgemeinen Beitragsgrundlage"; (3): borne "zur Gänze vom
  Dienstgeber"; **(6)**: for persons "die das 60. Lebensjahr vollendet haben" paid "aus Mitteln der Unfallversicherung".
* **AMPFG § 2 (1)**: "Der Arbeitslosenversicherungsbeitrag beträgt für Lehrlinge 2,3 vH und für die übrigen Versicherten
  5,9 vH der Beitragsgrundlage" (up to the Höchstbeitragsgrundlage; (2) Sonderzahlungen too); **(3)** "zu gleichen Teilen".
* **IESG § 12 (1) Z 4** with the **IESG-ZuschlagsVO**: "Der Zuschlag … wird ab dem 1. Jänner 2022 mit 0,1 vH festgesetzt" (Dienstgeber).
* **WBFBG § 3 (1) a**: "5 v. T. der allgemeinen Beitragsgrundlage in der Krankenversicherung"; **(2)**: the employer pays "einen
  gleich hohen Beitrag". The allgemeine Beitragsgrundlage excludes Sonderzahlungen: the base is 12/14 of the year's pay
  (14 equal salaries, as the model's ceiling), at most 12 x 6 450 = 77 400 €.
* **KommStG 1993 § 9**: "Die Steuer beträgt 3% der Bemessungsgrundlage" (§ 5: the wages paid). The allowance of § 9 second
  sentence (1 095 € where the employer's monthly wages do not exceed 1 460 €) depends on the employer's whole payroll: listed.

* **ASVG § 5 (2)** with Anm. 1 "gemäß BGBl. II Nr. 417/2024 für 2025: 551,1 €" (the 1.x model's reading, `AtTax.Params.geringfuegig`):
  an employment is geringfügig where the monthly pay does not exceed 551,10 €; **§ 53a (1)**: "Der Dienstgeber hat für alle bei
  ihm nach § 5 Abs. 2 beschäftigten Personen einen Beitrag zur Unfallversicherung in der Höhe von 1,1% der allgemeinen
  Beitragsgrundlage zu leisten" (no KV, PV, AV, IESG, WBF). Read on the year's pay in 14 equal salaries: at most 14 x 551,10 €.
  The Dienstgeberabgabe (where an employer's marginal wages exceed 1,5 times the limit) depends on the employer's payroll: listed.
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

namespace AtGlobal.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := { name := "Krankenversicherung (Dienstgeber)", sched := Schedule.flat 378, ceiling := 90300 }

-- provenance: property (well-formedness of the parameter record)
theorem c0_valid : TaxKernel.Contribution.wf c0 = true := by decide
def c1 : Contribution := Contribution.withContribId ( { name := "Pensionsversicherung (Dienstgeber)", sched := Schedule.flat 1255, ceiling := 90300 }) ⟨"AtGlobal.Social.c1"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c1_valid : TaxKernel.Contribution.wf c1 = true := by decide
/- FLAG 1967 § 41 (5), 2025 and 2026: "Ab dem Kalenderjahr 2025 beträgt der Beitrag 3,7 v.H. der Beitragsgrundlage".
RIS 2025-07-01: https://www.ris.bka.gv.at/GeltendeFassung.wxe?Abfrage=Bundesnormen&Gesetzesnummer=10008220&FassungVom=2025-07-01
SHA256 370b009ebffd35daf1a0bbfbef9b2e9ee715a184a64f22920daed38bfb7b0f75.
RIS 2026-11-26: https://www.ris.bka.gv.at/GeltendeFassung.wxe?Abfrage=Bundesnormen&Gesetzesnummer=10008220&FassungVom=2026-11-26
SHA256 dfd3539b8b64238ad2fc4f31cc5029cd83a3ad11014e67ab5ad7f34dc1488f11.
The model uses whole euros: nearest is an approximation of the rate, not a statutory rounding rule.
The existing age and employer-wide allowance qualifications remain unchanged. -/
def c2 : Contribution := Contribution.withContribId ( { name := "Dienstgeberbeitrag zum FLAF", sched := Schedule.flat 370, ceiling := -1, round := Rule.unitHalfUp }) ⟨"AtGlobal.Social.c2"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c2_valid : TaxKernel.Contribution.wf c2 = true := by decide

def c3 : Contribution := Contribution.withContribId ( { name := "Arbeitslosenversicherung (Dienstgeber)", sched := Schedule.flat 295, ceiling := 90300 }) ⟨"AtGlobal.Social.c3"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c3_valid : TaxKernel.Contribution.wf c3 = true := by decide
def c4 : Contribution := Contribution.withContribId ( { name := "IESG-Zuschlag", sched := Schedule.flat 10, ceiling := 90300 }) ⟨"AtGlobal.Social.c4"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c4_valid : TaxKernel.Contribution.wf c4 = true := by decide
/- KommStG 1993 § 9, 2025 and 2026: "Die Steuer beträgt 3% der Bemessungsgrundlage."
RIS 2025-07-01: https://www.ris.bka.gv.at/GeltendeFassung.wxe?Abfrage=Bundesnormen&Gesetzesnummer=10004841&FassungVom=2025-07-01
SHA256 9267f62c93122b3c0abc7879a7e34fa6f96eb18f64a7bf9ec02c67db5c6f4ad6.
RIS 2026-11-26: https://www.ris.bka.gv.at/GeltendeFassung.wxe?Abfrage=Bundesnormen&Gesetzesnummer=10004841&FassungVom=2026-11-26
SHA256 1fc4faa58f35a2f106d2ac5f4f84ec9b97fcb2f8735135bfe24382c114bdb9b3.
Municipal tax applies nationwide, including Vienna. Nearest whole euro is a model approximation,
not a statutory rounding rule. Section 9's allowance is supported only with confirmed employer-wide facts. -/
def c5 : Contribution := Contribution.withContribId ( { name := "Kommunalsteuer", sched := Schedule.flat 300, ceiling := -1, round := Rule.unitHalfUp }) ⟨"AtGlobal.Social.c5"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c5_valid : TaxKernel.Contribution.wf c5 = true := by decide
def cUV : Contribution := { name := "Unfallversicherung (Dienstgeber)", sched := Schedule.flat 110, ceiling := 90300 }

-- provenance: property (well-formedness of the parameter record)
theorem cUV_valid : TaxKernel.Contribution.wf cUV = true := by decide
/- ASVG § 53a (1), § 54 (5), § 5 (2) (BGBl. II Nr. 417/2024: 551,10 € for 2025; ASVG § 810 (3): unchanged for 2026):
"Der Dienstgeber hat für alle bei ihm nach § 5 Abs. 2 beschäftigten Personen einen Beitrag zur Unfallversicherung in der Höhe von 1,1% der allgemeinen Beitragsgrundlage zu leisten."
"Der Pauschalbeitrag nach § 53a ist unter Bedachtnahme auf die Abs. 1, 2 und 4 auch von den Sonderzahlungen zu leisten."
RIS 2025-01-01 (§ 53a): https://www.ris.bka.gv.at/NormDokument.wxe?Abfrage=Bundesnormen&Gesetzesnummer=10008147&FassungVom=2025-01-01&Paragraf=53a SHA256 f71e482beb7e8174e69482fff7973387c3b8ed558623f68974ab395011cf794d.
RIS 2026-01-01 (§ 53a): https://www.ris.bka.gv.at/NormDokument.wxe?Abfrage=Bundesnormen&Gesetzesnummer=10008147&FassungVom=2026-01-01&Paragraf=53a SHA256 575f9d5af4f02a74cc5025a673c4c2844c6ce97a9cf85f9160e5a2342db257f3.
The model outputs whole euros: nearest whole euro is a model approximation of the 1,1% rate (matching FLAG § 41(5), KommStG § 9 and DAG § 1), not a statutory rounding rule. -/
def cUVg : Contribution := { cUV with ceiling := -1, round := Rule.unitHalfUp }

-- provenance: property (well-formedness of the parameter record)
theorem cUVg_valid : TaxKernel.Contribution.wf cUVg = true := by decide
def cWBF : Contribution := { name := "Wohnbauförderungsbeitrag (Dienstgeber)", sched := Schedule.flat 50, ceiling := 77400 }

-- provenance: property (well-formedness of the parameter record)
theorem cWBF_valid : TaxKernel.Contribution.wf cWBF = true := by decide
/-- WBFBG § 3: on the allgemeine Beitragsgrundlage (no Sonderzahlungen): 12/14 of the year's pay. -/
def regularPay (w : Int) : Int := w * 12 / 14

/-- Equal regular/special payments as in AtTax.personsOf; ASVG § 5 Abs. 2. -/
def equalPayments (args : List String) (g : CanonGlobal) : Int :=
  if g.year == 2025 || g.year == 2026 then
    clamp 12 14 ((AtTax.parseOpts args).payments.getD ((g.household.int? "atPayments").getD 14))
  else 14

/-- ASVG § 5 (2): an employment "gilt als geringfügig, wenn daraus im Kalendermonat kein höheres Entgelt als" the
limit "gebührt" (Anm. 1: "für 2025: 551,1 €"); § 810 (3) (BGBl. I Nr. 25/2025): "Der Betrag nach § 5 Abs. 2 erster
Satz ist ... für das Kalenderjahr 2026 nicht zu vervielfachen", so 551,10 € also in 2026 (cents). -/
def geringfuegigMonth : Int := 55110

/-- Monthly wages in cents, rounded like the household income tax model. -/
def marginalEmployment (args : List String) (g : CanonGlobal) (wages : Int) : Bool :=
  divR .halfUp (100 * wages) (equalPayments args g) ≤ geringfuegigMonth

/-- WBFBG § 3: the regular component is 12 of the equal annual instalments. -/
def regularPayFor (args : List String) (g : CanonGlobal) (wages : Int) : Int :=
  wages * 12 / equalPayments args g

/-- ASVG §§ 45, 54: a confirmed, separately assessed special share award does
not increase the contribution ceiling on the twelve regular payments. -/
def separateCeilingsApply (args : List String) (g : CanonGlobal) (raw : Lean.Json) : Bool :=
  let wageConv := TaxKernel.K.«atPensionWageConversionTaxable».bool raw ||
    (raw.getObjValD TaxKernel.K.«atPensionWageConversionTaxable».name != Lean.Json.bool false &&
      raw.getObjValD TaxKernel.K.«atPensionAdditionalDomesticFundConfirmed».name != Lean.Json.bool true)
  let confirmed := wageConv &&
    (!(raw.getObjVal? TaxKernel.K.«atPensionConvertedWages».name).isOk ||
      (HouseholdConcepts.pensionSplitYearOk g && HouseholdConcepts.pensionSplitValid raw))
  -- ASVG §§ 45, 49 Abs. 3 Z 18 lit. b, 54: an excluded employer payment is not a special wage payment.
  let regularRaw := if confirmed || HouseholdConcepts.additionalPensionEligible args g raw then
    raw.setObjVal! TaxKernel.K.«employerPensionContribution».name (Lean.toJson (0 : Int)) else raw
  -- ASVG §§ 45, 49(3) Z 7, 54: an excluded termination payment does not reopen the regular wage ceiling.
  let regularRaw := if (TerminationAssessment.amount (toString g.year) args g raw).isSome then
    regularRaw.setObjVal! TaxKernel.K.«terminationPayment».name (Lean.toJson (0 : Int)) else regularRaw
  AtTax.deferralUnmixed regularRaw || (g.entity == .household &&
    HouseholdConcepts.shareSpecialSchedule args g && HouseholdConcepts.shareSpecialEligible raw g.household.raw)

/-- ASVG §§ 45 and 54: separate full-year regular and special-payment ceilings. -/
def cappedEqualBase (args : List String) (g : CanonGlobal) (raw : Lean.Json)
    (wages monthCap : Int) : Int :=
  let pay := equalPayments args g
  if pay == 14 || !(separateCeilingsApply args g raw) then wages else
  let monthly := divR .halfUp (100 * wages) pay
  let regular := 12 * min monthly (100 * monthCap)
  let special := min ((pay - 12) * monthly) (200 * monthCap)
  divR .halfUp (regular + special) 100

/-- FLAG § 41 Abs. 3, 4 lit. f and KommStG §§ 5, 9: a sole employee
at one Vienna workplace, twelve equal regular payments and up to two equal
special payments with explicit months. At age 60 the FLAG dates must agree; from age 61 FLAG is exempt. -/
def smallPayrollEligible (args : List String) (g : CanonGlobal) (a : Adult) (i : Nat) : Bool :=
  let raw := ((TaxKernel.K.«adults».arr g.household.raw).toList).getD i Lean.Json.null
  let pay := equalPayments args g
  let m1 := TaxKernel.K.«atPayrollSpecialPaymentMonth1».int raw
  let m2 := TaxKernel.K.«atPayrollSpecialPaymentMonth2».int raw
  let specialOk := if pay == 12 then m1 == 0 && m2 == 0
    else if pay == 13 then 1 ≤ m1 && m1 ≤ 12 && m2 == 0
    else pay == 14 && 1 ≤ m1 && m1 ≤ 12 && 1 ≤ m2 && m2 ≤ 12
  let birthday := TaxKernel.K.«atFlafBirthdayMonth».int raw
  let ageOk := a.age != 60 || (a.age == 60 && 1 ≤ birthday && birthday ≤ 12 &&
    !((g.household.bool? "atFlafAgeExemptFullYear").getD false) &&
    TaxKernel.K.«atFlafSpecialPaymentMonth1».int raw == m1 && TaxKernel.K.«atFlafSpecialPaymentMonth2».int raw == m2)
  g.entity == .household && (g.year == 2025 || g.year == 2026) && TaxKernel.K.«age».int raw > 0 && a.age > 0 && ageOk && specialOk &&
    TaxKernel.K.«atViennaSoleEmployeeFullYear».bool raw && AtTax.deferralUnmixed raw &&
    (g.household.int? "atPayments").isSome && (g.household.int? "atPayments").getD 14 == pay

/-- Monthly bases at or below EUR 1,460 are reduced by EUR 1,095; a larger
monthly base stays taxable. FLAG stops after the attested 60th-birthday month.
Whole-euro conversion is an approximation. -/
def smallPayrollBase (args : List String) (g : CanonGlobal) (a : Adult) (i : Nat)
    (flaf : Bool) (wages : Int) : Int :=
  if smallPayrollEligible args g a i then
    let raw := ((TaxKernel.K.«adults».arr g.household.raw).toList).getD i Lean.Json.null
    let pay := equalPayments args g
    let payCents := divR .halfUp (100 * wages) pay
    let m1 := TaxKernel.K.«atPayrollSpecialPaymentMonth1».int raw
    let m2 := TaxKernel.K.«atPayrollSpecialPaymentMonth2».int raw
    let last := if flaf && a.age > 60 then 0 else if flaf && a.age == 60 then TaxKernel.K.«atFlafBirthdayMonth».int raw else 12
    let total := ((List.range 12).map fun n => Int.ofNat n + 1).foldl (fun acc month =>
      if month > last then acc else
      let extra1 : Int := if pay ≥ 13 && month == m1 then 1 else 0
      let extra2 : Int := if pay ≥ 14 && month == m2 then 1 else 0
      let base := (1 + extra1 + extra2) * payCents
      acc + (if base ≤ 146000 then max 0 (base - 109500) else base)) 0
    divR .halfUp total 100
  else wages

def unsupportedSmallPayroll (args : List String) (g : CanonGlobal) : List String :=
  if g.entity == .household && g.household.adults.zipIdx.any (fun (a, i) =>
      boolField (((TaxKernel.K.«adults».arr g.household.raw).toList).getD i Lean.Json.null) "atViennaSoleEmployeeFullYear" &&
        !(smallPayrollEligible args g a i)) then
    ["FLAG § 41(4), KommStG § 9: requested sole-employee Vienna allowance outside the known-age, dated equal-payment, confirmed age-60 and unmixed scope is not computed"]
  else []

/-- FLAG § 41 Abs. 3 and Abs. 4 lit. f: wages are included through the
60th-birthday month. Equal special payments require their explicit months. -/
def flafBirthdayMonth (args : List String) (g : CanonGlobal) (a : Adult) (i : Nat) : Int :=
  let raw := ((TaxKernel.K.«adults».arr g.household.raw).toList).getD i Lean.Json.null
  let month := TaxKernel.K.«atFlafBirthdayMonth».int raw
  let m1 := TaxKernel.K.«atFlafSpecialPaymentMonth1».int raw
  let m2 := TaxKernel.K.«atFlafSpecialPaymentMonth2».int raw
  let pay := equalPayments args g
  let specialOk := if pay == 12 then m1 == 0 && m2 == 0
    else if pay == 13 then 1 ≤ m1 && m1 ≤ 12 && m2 == 0
    else 1 ≤ m1 && m1 ≤ 12 && 1 ≤ m2 && m2 ≤ 12
  if g.entity == .household && (g.year == 2025 || g.year == 2026) && a.age == 60 &&
      specialOk && AtTax.deferralUnmixed raw &&
      !((g.household.bool? "atFlafAgeExemptFullYear").getD false) &&
      1 ≤ month && month ≤ 12 then month else 0

/-- FLAG § 41: 12 regular payments and any dated special payments through the
birthday month; the annual whole-euro base is a model rounding approximation. -/
def flafPayableBase (args : List String) (g : CanonGlobal) (raw : Lean.Json)
    (wages birthday : Int) : Int :=
  let pay := equalPayments args g
  let m1 := TaxKernel.K.«atFlafSpecialPaymentMonth1».int raw
  let m2 := TaxKernel.K.«atFlafSpecialPaymentMonth2».int raw
  let n1 : Int := if pay ≥ 13 && m1 ≤ birthday then 1 else 0
  let n2 : Int := if pay ≥ 14 && m2 ≤ birthday then 1 else 0
  wages * (birthday + n1 + n2) / pay

/-- Do not silently infer special-payment months or reconcile contradictory flags. -/
def unsupportedFlafBirthday (args : List String) (g : CanonGlobal) : List String :=
  if g.entity == .household && g.household.adults.zipIdx.any (fun (a, i) =>
      let raw := ((TaxKernel.K.«adults».arr g.household.raw).toList).getD i Lean.Json.null
      (TaxKernel.K.«atFlafBirthdayMonth».int raw != 0 || TaxKernel.K.«atFlafSpecialPaymentMonth1».int raw != 0 ||
        TaxKernel.K.«atFlafSpecialPaymentMonth2».int raw != 0) && flafBirthdayMonth args g a i == 0) then
    ["FLAG § 41 Abs. 4 lit. f: supplied birthday or special-payment months outside the dated equal-payment, unmixed, non-conflicting scope are not computed"]
  else []

/-- AlVG Art. I § 1 Abs. 2 lit. e and IESG § 12 Abs. 2: the caller
attests that every wage month follows the 63rd birthday and the person's
applicable minimum corridor-pension age is 62 (2025/2026 cohort). -/
def avAge63Exempt (g : CanonGlobal) (a : Adult) (i : Nat) : Bool :=
  let raw := ((TaxKernel.K.«adults».arr g.household.raw).toList).getD i Lean.Json.null
  g.entity == .household && (g.year == 2025 || g.year == 2026) && a.age == 63 &&
    TaxKernel.K.«atAvAge63FullYearExempt».bool raw && TaxKernel.K.«atAvAge63BirthdayMonth».int raw == 0

def explicitYear (j : Lean.Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«year».name with | .ok Lean.Json.null => false | .ok _ => true | .error _ => false

/-- A dated fact is usable only when explicit global and household years agree. -/
def avAge63YearOk (g : CanonGlobal) : Bool :=
  let h := match g.raw.getObjVal? TaxKernel.K.«household».name with | .ok j => j | .error _ => g.raw
  (g.year == 2025 || g.year == 2026) && g.household.year == g.year &&
    (explicitYear g.raw || explicitYear h || g.raw.compress == g.household.raw.compress) &&
    (!(explicitYear g.raw) || TaxKernel.K.«year».int g.raw == (g.year : Int)) &&
    (!(explicitYear h) || TaxKernel.K.«year».int h == (g.year : Int))

/-- Federal DAG § 1(1),(3), 2025/26: «19,4% der Beitragsgrundlage», if marginal regular payroll
«das Eineinhalbfache ... übersteigt»; the base is «einschließlich der Sonderzahlungen».
The dated attestation denotes a single full-year ordinary ASVG marginal job, not B-KUVG,
with equal § 49 wage instalments. The employer's regular ASVG marginal payroll in cents
is the actual total in EACH of the twelve months, not an annual average. Charge only the
part attributable to this worker, in the model's nearest whole euros. -/
def marginalLevy (args : List String) (g : CanonGlobal) (raw : Lean.Json) (wages : Int)
    (event : String) : List Charge := Id.run do
  unless g.entity == .household && avAge63YearOk g &&
      (raw.getObjValD TaxKernel.K.«atDagOrdinaryAsvgYear».name).getInt?.toOption == some (g.year : Int) &&
      (raw.getObjValD TaxKernel.K.«wages».name).getInt?.toOption == some wages && 0 < wages &&
      AtTax.deferralUnmixed raw && !TaxKernel.K.«atViennaSoleEmployeeFullYear».bool raw do return []
  let some employerCents := (raw.getObjValD TaxKernel.K.«atDagEmployerRegularCentsEachMonth».name).getInt?.toOption | return []
  let pay := equalPayments args g
  if let .ok declared := g.household.raw.getObjVal? TaxKernel.K.«atPayments».name then
    unless declared.getInt?.toOption == some pay do return []
  if let some requested := (AtTax.parseOpts args).payments then
    unless requested == pay do return []
  let limit := (AtTax26.ypOf g.year).geringfuegig
  let monthly := divR .halfUp (100 * wages) pay
  unless monthly ≤ limit && monthly ≤ employerCents && 3 * limit < 2 * employerCents do return []
  return [charge .sscEmployer "Dienstgeberabgabe (anteilig)" wages id
    (fun base => divR .halfUp (194 * base) 1000) (event := event) (level := .social)
    (bearer := .employer) (statute := "DAG § 1 Abs. 1, 3: 19,4 % einschließlich Sonderzahlungen")]

/-- AlVG Art. I § 1 Abs. 2 lit. e; IESG § 12 Abs. 2: month-based case. -/
def avAge63BirthdayMonth (args : List String) (g : CanonGlobal) (a : Adult) (i : Nat) : Int :=
  let raw := ((TaxKernel.K.«adults».arr g.household.raw).toList).getD i Lean.Json.null
  if g.entity == .household && avAge63YearOk g && a.age == 63 &&
      AtTax.avAge63BirthdayEligible g.year (equalPayments args g) g.household.raw raw then
    TaxKernel.K.«atAvAge63BirthdayMonth».int raw else 0

/-- AMPFG § 2 Abs. 2, ASVG § 54: regular months and chronological special
payments use separate ceilings; only amounts before the exemption are included. -/
def avAge63BirthdayBase (args : List String) (g : CanonGlobal) (raw : Lean.Json)
    (wages monthCap birthday : Int) : Int :=
  let pay := equalPayments args g
  let monthly := divR .halfUp (100 * wages) pay
  let cap := 100 * monthCap
  let first := if pay >= 13 then min monthly (2 * cap) else 0
  let second := if pay >= 14 then min monthly (max 0 (2 * cap - first)) else 0
  let m1 := TaxKernel.K.«atAvAge63SpecialMonth1».int raw
  let m2 := TaxKernel.K.«atAvAge63SpecialMonth2».int raw
  let base := birthday * min monthly cap + (if m1 > 0 && m1 <= birthday then first else 0) +
    (if m2 > 0 && m2 <= birthday then second else 0)
  divR .halfUp base 100

/-- A nonempty supplied fact, including one of the wrong JSON type. -/
def avAge63FactSupplied (j : Lean.Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .error _ | .ok Lean.Json.null => false
  | .ok (Lean.Json.bool b) => b
  | .ok (Lean.Json.num n) => n.mantissa != 0
  | .ok _ => true

def unsupportedAvAge63 (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .household && g.household.adults.zipIdx.any (fun (a, i) =>
      boolField (((TaxKernel.K.«adults».arr g.household.raw).toList).getD i Lean.Json.null) "atAvAge63FullYearExempt" &&
        !(avAge63Exempt g a i)) then
    ["AlVG Art. I § 1(2)(e), IESG § 12(2): requested full-year age-63 exemption outside the 2025/2026 age-63 scope is not computed"]
  else []) ++
  (if g.entity == .household && g.household.adults.zipIdx.any (fun (a, i) =>
      let raw := ((TaxKernel.K.«adults».arr g.household.raw).toList).getD i Lean.Json.null
      -- AlVG Art. I § 1 Abs. 2 lit. e; AMPFG § 2 Abs. 2: incomplete dated facts are not computed.
      (["atAvAge63BirthdayConfirmed", "atAvAge63BirthdayMonth", "atAvAge63SpecialPaymentsConfirmed",
        "atAvAge63SpecialMonth1", "atAvAge63SpecialMonth2", "atAvAge63RoundedEqualPaymentsConfirmed"].any
          (avAge63FactSupplied raw)) &&
        avAge63BirthdayMonth args g a i == 0) then
    ["AlVG Art. I § 1(2)(e), IESG § 12(2): supplied birthday month outside the confirmed twelve-regular-payment scope is not computed"]
  else [])

/-- GSVG §§ 35a, 35b: disclose an out-of-scope combined-ceiling request. -/
def unsupportedCombinedSocial (args : List String) (g : CanonGlobal) : List String :=
  let payments := (AtTax.parseOpts args).payments
  if g.entity == .household && g.household.adults.zipIdx.any (fun (_, i) =>
      let raw := ((TaxKernel.K.«adults».arr g.household.raw).toList).getD i Lean.Json.null
      TaxKernel.K.«atCombinedSocialCeilingConfirmed».bool raw &&
        !(avAge63YearOk g && (AtTax.combinedEmploymentBase? g.year payments g.household.raw raw (AtTax26.ypOf g.year).hbglMonth).isSome)) then
    ["GSVG §§ 35a, 35b: combined social-insurance ceiling outside the confirmed full-year scope is not computed"]
  else if g.entity == .household && g.household.adults.zipIdx.any (fun (_, i) =>
      let raw := ((TaxKernel.K.«adults».arr g.household.raw).toList).getD i Lean.Json.null
      let h := if !(g.household.raw.getObjVal? TaxKernel.K.«atPayments».name).isOk && payments.isNone then
        g.household.raw.setObjVal! TaxKernel.K.«atPayments».name (Lean.toJson (14 : Int)) else g.household.raw
      TaxKernel.K.«selfEmployment».int raw > 0 && !(TaxKernel.K.«atCombinedSocialCeilingConfirmed».bool raw) && avAge63YearOk g &&
        (AtTax.combinedEmploymentBase? g.year payments g.household.raw raw (AtTax26.ypOf g.year).hbglMonth).isNone &&
        (AtTax.combinedEmploymentBase? g.year payments h (raw.setObjVal! TaxKernel.K.«atCombinedSocialCeilingConfirmed».name (Lean.Json.bool true))
          (AtTax26.ypOf g.year).hbglMonth).isSome) then
    ["GSVG §§ 35a, 35b: combined social-insurance ceiling is not computed without full-year confirmation"] else []

/-- ASVG § 51 Abs. 7: the confirmed qualifying months belong to the household's stated assessment year, not the date of a separate event. -/
def pensionDeferralYearOk (g : CanonGlobal) : Bool :=
  -- The event-only evaluation can have a different g.year; a date override rewrites the top-level annual key.
  let annual := (g.raw.getObjValD TaxKernel.K.«year».name).getInt?.toOption.getD ((lineWhen none g).year : Int)
  match (g.raw.getObjValD TaxKernel.K.«household».name).getObjVal? TaxKernel.K.«year».name with
  | .error _ | .ok Lean.Json.null => true
  | .ok stated => stated.getInt?.toOption == some annual

/-- ASVG § 51 Abs. 7 and § 54 Abs. 3: confirmed qualifying deferral months,
with 12 equal regular payments and at most two expressly confirmed equal special
payments; the ordinary and special bases have separate statutory ceilings. -/
def pensionDeferralEligible (args : List String) (g : CanonGlobal) (a : Adult) (i : Nat) (monthCap : Int) : Bool :=
  let raw := ((TaxKernel.K.«adults».arr g.household.raw).toList).getD i Lean.Json.null
  let pay := (AtTax.parseOpts args).payments.getD ((g.household.int? "atPayments").getD 14)
  let pay := clamp 12 14 pay
  g.entity == .household && (g.year == 2025 || g.year == 2026) &&
    pensionDeferralYearOk g && TaxKernel.K.«atPensionDeferralFullYear».bool raw && AtTax.deferralUnmixed raw &&
    (g.household.int? "atPayments").isSome && (g.household.int? "atPayments").getD 14 == pay &&
    (pay == 12 || TaxKernel.K.«atPensionDeferralSpecialPaymentsConfirmed».bool raw) &&
    !(marginalEmployment args g a.wages) &&
    (a.wages ≤ pay * monthCap || TaxKernel.K.«atPensionDeferralSingleEmploymentConfirmed».bool raw)

/-- ASVG §§ 45 and 54: separate annual ordinary and special-payment PV bases. -/
def pensionDeferralBase (wages pay monthCap : Int) : Int :=
  let monthCents := divR .halfUp (100 * wages) pay
  let ordinary := 12 * min monthCents (100 * monthCap)
  let special := min ((pay - 12) * monthCents) (200 * monthCap)
  divR .halfUp (ordinary + special) 100

/-- ASVG § 51 Abs. 7, § 54 Abs. 3: half the employer PV contribution is
funded for each qualifying payment; ordinary and special ceilings are separate. -/
def pensionDeferralEmployer (wages pay monthCap : Int) : Int :=
  let monthCents := divR .halfUp (100 * wages) pay
  let ordinary := min monthCents (100 * monthCap)
  let first := if pay ≥ 13 then min monthCents (200 * monthCap) else 0
  let second := if pay ≥ 14 then min monthCents (max 0 (200 * monthCap - first)) else 0
  let regularPart := divR .halfUp (1255 * ordinary) (2 * BP)
  let firstPart := divR .halfUp (1255 * first) (2 * BP)
  let secondPart := divR .halfUp (1255 * second) (2 * BP)
  divR .halfUp (12 * regularPart + firstPart + secondPart) 100

/-- A requested deferral outside the narrow supported input is not silently treated as ordinary. -/
def unsupportedDeferral (args : List String) (g : CanonGlobal) (monthCap : Int) : List String :=
  if (g.household.adults.zipIdx).any (fun (a, i) =>
      boolField (((TaxKernel.K.«adults».arr g.household.raw).toList).getD i Lean.Json.null) "atPensionDeferralFullYear" &&
      !(pensionDeferralEligible args g a i monthCap)) then
    if !pensionDeferralYearOk g then
      ["ASVG § 51 Abs. 7: the supplied household year does not match the annual assessment; pension deferral is not applied"]
    else ["ASVG § 51 Abs. 7: requested pension deferral outside the explicit 12 regular and up to 2 qualifying equal special-payment, full-insurance, one-employment ceiling scope or combined with separate wage-affecting inputs is not computed"]
  else []

def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "ASVG § 51 (1) Z 1 lit. b, (3): Dienstgeber 3,78 %"),
   (c1, .sscEmployer, "ASVG § 51 (3) Z 2: Dienstgeber 12,55 %"),
   (c2, .payroll, "FLAG 1967 § 41 (5): ab 2025 3,7 v.H."),
   (c3, .sscEmployer, "AMPFG § 2 (1), (3): 5,9 vH, Dienstgeber die Hälfte"),
   (c4, .sscEmployer, "IESG § 12 (1) Z 4; IESG-ZuschlagsVO: 0,1 vH"),
   (c5, .payroll, "KommStG 1993 § 9: 3% der Bemessungsgrundlage (§ 5)")]

/- FLAG2025ageexemption: FLAG1967 §41(4)(f) excludes wages from the month
following the worker's60th birthday; §41(5) otherwise sets3.7% in2025.
https://www.ris.bka.gv.at/GeltendeFassung.wxe?Abfrage=Bundesnormen&Gesetzesnummer=10008220&FassungVom=2025-07-01
Held official text: at/law/flag_2025-07-01.html. The annual household profile
holds age constant: age60orabove denotes all months after the birthdaymonth.
A birthday during the year needs monthly facts; no within-year proration
is inferred. Other employer contributions and company age mix are unchanged. -/
/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def householdCharges (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    let raw := ((TaxKernel.K.«adults».arr g.household.raw).toList).getD i Lean.Json.null
    let birthday := flafBirthdayMonth args g a i
    let avBirthday := avAge63BirthdayMonth args g a i
    if marginalEmployment args g a.wages then
      ((contribs.filter (fun (c, o, _) => o == Oecd.payroll && (g.year != 2025 || a.age < 60 || !c.isContrib c2 || birthday > 0))).map fun (c, o, st) =>
        charge o c.name a.wages (fun x => if smallPayrollEligible args g a i then smallPayrollBase args g a i (c.isContrib c2) x else if c.isContrib c2 && birthday > 0 then flafPayableBase args g raw x birthday else x) (fun x => c.amount x) (event := s!"adult {i + 1}") (level := .social)
          (bearer := .employer) (statute := st))
      ++ [charge .sscEmployer cUVg.name a.wages id (fun x => cUVg.amount x) (event := s!"adult {i + 1}") (level := .social)
          (bearer := .employer) (statute := "ASVG § 5 (2) (551,10 € a month in 2025), § 53a (1), § 54 (5): Unfallversicherung 1,1% (geringfügig Beschäftigte)")]
      ++ marginalLevy args g raw a.wages s!"adult {i + 1}"
    else
    ((contribs.filter (fun (c, _, _) => (g.year != 2025 || a.age < 60 || !c.isContrib c2 || birthday > 0) && (g.year != 2025 || (a.age <= 63 && !(avAge63Exempt g a i)) || !c.isContrib c4) && (g.year != 2025 || (a.age <= 63 && !(avAge63Exempt g a i)) || !c.isContrib c3))).map fun (c, o, st) =>
      let reduced := c.isContrib c1 && pensionDeferralEligible args g a i 6450
      charge o c.name a.wages (fun x => if (c.isContrib c2 || c.isContrib c5) && smallPayrollEligible args g a i then smallPayrollBase args g a i (c.isContrib c2) x else if c.isContrib c2 && birthday > 0 then flafPayableBase args g raw x birthday else if c.ceiling < 0 then x else if reduced then pensionDeferralBase x (equalPayments args g) 6450 else if (c.isContrib c3 || c.isContrib c4) && avBirthday > 0 then avAge63BirthdayBase args g raw x 6450 avBirthday else cappedEqualBase args g raw x 6450) (fun x => if reduced then pensionDeferralEmployer a.wages (equalPayments args g) 6450 else c.amount x) (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := if reduced then st ++ "; ASVG § 51 Abs. 7: pension insurance funds half for qualified deferral months" else st))
    ++ (if a.age < 60 then [charge .sscEmployer cUV.name a.wages (fun x => cappedEqualBase args g raw x 6450) (fun x => cUV.amount x) (event := s!"adult {i + 1}") (level := .social)
          (bearer := .employer) (statute := "ASVG § 51 (1) Z 2, (3): 1,1% (Dienstgeber zur Gänze); (6): from age 60 paid by the Unfallversicherung")] else [])
    ++ [charge .sscEmployer cWBF.name a.wages (regularPayFor args g) (fun x => cWBF.amount x) (event := s!"adult {i + 1}") (level := .social)
          (bearer := .employer) (statute := "WBFBG § 3 (1) a, (2): 5 v. T. der allgemeinen Beitragsgrundlage (12 regular equal payments, at most 77 400 €)")]

/-- A stated sole-employee schedule denotes twelve full regular months of ordinary
insured pay, with any further equal installments qualifying under ASVG § 54. -/
def companyPays? (args : List String) (g : CanonGlobal) : Option Int := do
  let raw := g.raw.getObjValD TaxKernel.K.«company».name
  guard (g.year == 2025 || g.year == 2026)
  guard ((raw.getObjValD TaxKernel.K.«employees».name).getInt?.toOption == some 1)
  guard ((raw.getObjValD TaxKernel.K.«payroll».name).getInt?.toOption == some g.company.payroll)
  let cli := (AtTax.parseOpts args).payments
  let pay ← if let .ok field := raw.getObjVal? TaxKernel.K.«atPayments».name then do
    let given ← field.getInt?.toOption
    guard (cli.isNone || cli == some given)
    pure given
  else cli
  guard (12 ≤ pay && pay ≤ 14)
  return pay

def companyContribution (args : List String) (g : CanonGlobal) (c : Contribution)
    (o : Oecd) (st : String) (monthCap : Int) : Charge :=
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  let schedule := if c.ceiling < 0 then none else companyPays? args g
  match schedule with
  | some pay =>
    -- ASVG §§ 45(1), 54(1); AMPFG § 2(1–2), IESG § 12(1) Z 4: distinct regular and special bases.
    charge o c.name g.company.payroll (fun wages =>
      let regular := 12 * min wages (pay * monthCap)
      let special := min ((pay - 12) * wages) (pay * (2 * monthCap))
      divR .halfUp (regular + special) pay) (fun base => c.amount base)
      (event := "payroll") (level := .social) (statute := st ++ "; ASVG §§ 45, 54: sole employee, separately capped equal regular and special payments")
  | none => charge o c.name g.company.payroll id (fun _ => n * c.amount avg)
      (event := "payroll") (level := .social) (statute := st)

/-- On a company's payroll, spread evenly over its employees unless a sole schedule is stated. -/
def companyCharges (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  contribs.map fun (c, o, st) => companyContribution args g c o st 6450

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.payroll, .sscEmployer],
     run := fun args g prev =>
       householdCharges args g ++ companyCharges args g }]

def absent : List Absent :=
  []

def notes : List String := ["AT 2200/3000: RIS Fassung vom 01.07.2025"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .household then [(if g.year == 2025 then "Mitarbeitervorsorge (1,53 %), DZ (Kammerumlage 2) and U-Bahn-Steuer not modelled; apprentices' AV 2,3 % and pension-entitlement/within-year AV age exemptions not applied; household full-year age 64+ exempt from employer AV; the KommStG § 9 allowance needs confirmed employer-wide payroll facts; annual ceiling assumes 14 equal salaries" else "Mitarbeitervorsorge (1,53 %), DZ (Kammerumlage 2) and U-Bahn-Steuer not modelled; apprentices' AV 2,3 % and the AV reductions for older workers not applied; the KommStG § 9 allowance needs confirmed employer-wide payroll facts; annual ceiling assumes 14 equal salaries")] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])
  ++ (if g.household.adults.any (fun a => 0 < a.wages && marginalEmployment args g a.wages) then ["ASVG §§ 5(2), 53a(1): marginal employment. DAG § 1: the levy attributable to this job is charged to the employer only for a dated ordinary ASVG job with confirmed qualifying marginal payroll in every month."] else [])
  ++ (if g.year == 2025 && g.entity == .household then
    ["FLAG41(4)(f): without an explicit supported 60th-birthday month, the 2025 annual profile treats workers aged60 as exempt all year. The statutory exemption starts the following month. Company age mix, disability relief and most employer-wide small-payroll allowances remain uncomputed."] else [])
  ++ (if g.entity == .household && equalPayments args g != 14 && g.household.adults.zipIdx.any (fun (a, i) => divR .halfUp (100 * a.wages) (equalPayments args g) > 645000 && !(separateCeilingsApply args g (((TaxKernel.K.«adults».arr g.household.raw).toList).getD i Lean.Json.null))) then ["ASVG §§ 45, 54: separate ceilings with additional wage concepts are not computed"] else [])
  ++ unsupportedSmallPayroll args g
  ++ unsupportedFlafBirthday args g
  ++ unsupportedAvAge63 args g
  ++ unsupportedCombinedSocial args g
  ++ unsupportedDeferral args g 6450


-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c0.amount 50000 == 1890
#guard c0.amount 200000 == 3413
#guard c1.amount 50000 == 6275
#guard c1.amount 200000 == 11332
#guard c2.amount 50000 == 1850
#guard c2.amount 200000 == 7400
#guard c3.amount 50000 == 1475
#guard c3.amount 200000 == 2663
#guard c4.amount 50000 == 50
#guard c5.amount 50000 == 1500
#guard cUV.amount 50000 == 550
#guard cUVg.amount 444 == 5
#guard cWBF.amount (regularPay 70000) == 300
#guard cWBF.amount (regularPay 200000) == 387

end AtGlobal.Social
