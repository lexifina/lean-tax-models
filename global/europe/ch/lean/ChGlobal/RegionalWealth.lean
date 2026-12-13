import ChGlobal.Place
import ChGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import ChGlobal.TableAnchorsWealth
import ChGlobal.TableAnchorsWealth2

/-!
Nominal 2025 wealth tariffs on an expressly stated taxable wealth base.
This input is after personal deductions and valuation; income-dependent tax caps require
additional assessment facts. Existing asset valuation and Zurich default outputs are retained.
Statutes read at their official legislative endpoints (versions current in July 2025):
AG StG 651.100 §§55,57; AI StG 640.000 Art.45; BE StG 661.11 Art.65;
BL StG 331 §51; FR DStG 631.1 Art.62; GR StG 720.000 Art.4,64;
LU StG 620 §60; OW StG 641.4 Art.55; SG StG 811.1 Art.65;
SH StG 641.100 Art.49; SO StG 614.11 §72; ZG StG 632.1 §§44,45.
The 2025 indexed GR/ZG bands and annual municipal multipliers are published ESTV metadata:
https://swisstaxcalculator.estv.admin.ch/delegate/ost-integration/v1/lg-proxy/operation/c3b67379_ESTV/API_exportManyTaxScales
https://swisstaxcalculator.estv.admin.ch/delegate/ost-integration/v1/lg-proxy/operation/c3b67379_ESTV/API_exportManySimpleRates
Read excerpts, URLs, dates and body hashes are retained in othertax/wo1/sources/ch_statutes/.
Rates below use 1/1,000,000 units; multipliers use hundredths of a percent.
Whole-CHF display conversion retains fractions through multiplication, as in the existing interface.
-/
namespace ChGlobal.RegionalWealth
open TaxKernel TaxKernel.Global

/- Geneva LIPP D3 08 Art.59,60,67; annual indexed limits and base-tax prefixes
from ESTV TaxYear2025 legal-scale metadata (not calculator tax answers).
LCACant D3 07 Art.2 adds 47.5 plus 1 cantonal centime; LGCP Art.291-294
authorises commune centimes. Additional wealth tax bears no centimes.
Ordinary tariff amounts are priced before Art.60 income-dependent limitation.
Final limited assessments require separately supplied income, net wealth yield
and Swiss domicile facts; ordinary output is not a final limited assessment.
The 2026 regulation is not used for 2025 limits. -/
/-- RCEPF D 3 08.05 Art. 18 al. 1 (version of 11 Dec 2024, in force 1.1.2025): (lower bound, rate, cumulative tax of
the bands below), lifted unchanged (A17); proved in `nominalTicks_tariffs_match_source4`. -/
def geBaseRows : List (Int × Int × Int) := [(0,1490,0),(118399,1910,176400000),(236796,2340,402550000),(355194,2550,679600000),(473592,2760,981500000),(710388,2980,1635050000),(947183,3190,2340700000),(1183978,3400,3096100000),(1420774,3610,3901200000),(1775967,3830,5183450000)]

def geBaseTicks (x : Int) : Int :=
  geBaseRows.foldl
    (fun total (b,q,t) => if x >= b then t+(x-b)*q else total) 0

/-- RCEPF Art. 18 al. 2 (2025 version): (lower bound, rate in 1/10,000,000), lifted unchanged (A17). -/
def geAddTarif : List (Int × Int) := [(0,0),(118399,956),(236796,1169),(355194,2550),
    (473592,2763),(710388,4463),(947183,4781),(1183978,6800),
    (1420774,7225),(1775967,9563),(3551933,11475)]

def geAdditionalTicks (x : Int) : Int :=
  (Schedule.ofList geAddTarif).ticks x / 10

/- RCEPF D3 08.05, 8 October2025, effective1January2026, Art.18(1).
Original "Tranches / Taux de la tranche / Impôt total":
"1 fr. à 118 722 fr. / 1,49 ‰ / 176,90 fr.";
"118 723 fr. à 237 443 fr. / 1,91 ‰ / 403,65 fr.";
"237 444 fr. à 356 165 fr. / 2,34 ‰ / 681,45 fr.";
"356 166 fr. à 474 886 fr. / 2,55 ‰ / 984,20 fr.";
"474 887 fr. à 712 330 fr. / 2,76 ‰ / 1 639,55 fr.";
"712 331 fr. à 949 772 fr. / 2,98 ‰ / 2 347,15 fr.";
"949 773 fr. à 1 187 215 fr. / 3,19 ‰ / 3 104,60 fr.";
"1 187 216 fr. à 1 424 658 fr. / 3,40 ‰ / 3 911,90 fr.";
"1 424 659 fr. à 1 780 823 fr. / 3,61 ‰ / 5 197,65 fr.";
"plus de 1 780 823 fr. / 3,83 ‰".
Official https://silgeneve.ch/legis/program/books/rsg/htm/rsg_d3_08p05.htm,
held othertax/wo1/sources/ch_statutes/GE/published_indexation.gz,
raw SHA2563177d51c6bd07d6ed5810282158e1df2554b587220c0b3e7bb02ead620e5ff22. -/
def geBaseRows26 : List (Int × Int × Int) :=
  [(0,1490,0),(118723,1910,176900000),(237444,2340,403650000),
    (356166,2550,681450000),(474887,2760,984200000),
    (712331,2980,1639550000),(949773,3190,2347150000),
    (1187216,3400,3104600000),(1424659,3610,3911900000),
    (1780824,3830,5197650000)]

def geBaseTicks26 (x : Int) : Int :=
  geBaseRows26.foldl
    (fun total (b,q,t) => if x >= b then t+(x-b)*q else total) 0

/- Same official2026 RCEPF Art.18(2), "Tranches / Taux de la tranche / Impôt total":
"1 fr. à 118 722 fr. / 0,0000 ‰ / 0,00 fr.";
"118 723 fr. à 237 443 fr. / 0,0956 ‰ / 11,35 fr.";
"237 444 fr. à 356 165 fr. / 0,1169 ‰ / 25,25 fr.";
"356 166 fr. à 474 886 fr. / 0,2550 ‰ / 55,50 fr.";
"474 887 fr. à 712 330 fr. / 0,2763 ‰ / 121,10 fr.";
"712 331 fr. à 949 772 fr. / 0,4463 ‰ / 227,05 fr.";
"949 773 fr. à 1 187 215 fr. / 0,4781 ‰ / 340,55 fr.";
"1 187 216 fr. à 1 424 658 fr. / 0,6800 ‰ / 502,00 fr.";
"1 424 659 fr. à 1 780 823 fr. / 0,7225 ‰ / 759,35 fr.";
"1 780 824 fr. à 3 561 646 fr. / 0,9563 ‰ / 2 462,35 fr.";
"plus de 3 561 646 fr. / 1,1475 ‰".
LIPP Art.59(2): "Il n'est perçu aucun centime additionnel sur cet impôt
supplémentaire sur la fortune." Prefixes use the separately published cumulative amounts. -/
def geAddRows26 : List (Int × Int × Int) :=
  [(0,0,0),(118723,956,0),(237444,1169,11350000),
    (356166,2550,25250000),(474887,2763,55500000),
    (712331,4463,121100000),(949773,4781,227050000),
    (1187216,6800,340550000),(1424659,7225,502000000),
    (1780824,9563,759350000),(3561647,11475,2462350000)]

def geAdditionalTicks26 (x : Int) : Int :=
  geAddRows26.foldl
    (fun total (b,q,t) => if x >= b then t+(x-b)*q/10 else total) 0

-- Official Art.18(1) cumulative amounts at the next band's lower bound.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard geBaseTicks26 118723 == 176900000
#guard geBaseTicks26 1780824 == 5197650000

/-! Tariff rows of `nominalTicks`, lifted out of the match unchanged (A15, 12 Dec 2026) so that each can be proved equal to
its statute (`nominalTicks_tariffs_match_source` below). Bands are (lower bound in CHF, rate in 1/1,000,000). -/
/-- BE StG Art. 65 Abs. 1 (in force from 1.1.2024). -/
def beTarif : List (Int × Int) := [(0,0),(36000,400),(77000,700),(216000,800),(437000,1000),(808000,1200),(1359000,1300),(3728000,1350),(6303000,1250)]
/-- BE StG Art. 65 Abs. 3: no wealth tax below 100'000 (read on the stated base). -/
def beFree : Int := 100000
/-- BS StG § 50 Abs. 1 (Tarif A) and Abs. 2 (Tarif B, married), version in force 1.1.2023 to 31.12.2025. -/
def bsTarifA : List (Int × Int) := [(0,4500),(250000,6500),(750000,7900)]
def bsTarifB : List (Int × Int) := [(0,4500),(400000,6500),(1200000,7900)]
/-- AG StG § 55 Abs. 1 (in force from 1.1.2025). -/
def agTarif : List (Int × Int) := [(0,700),(107000,1000),(214000,1200),(321000,1400),(428000,1600)]
/-- AI StG Art. 45 Abs. 3, LU StG § 60 Abs. 1, OW StG Art. 55 Abs. 1, SG StG Art. 65 Abs. 1, NW StG Art. 54 Abs. 1. -/
def aiRate : Int := 1500
def luRate : Int := 750
def owRate : Int := 200
def sgRate : Int := 1700
def nwRate : Int := 250
/-- FR (Fribourg) LICD art. 62 al. 1a a) to g), and h) above 1'200'000 (2,9 ‰ on the whole, as read). -/
def frTarif : List (Int × Int) := [(0,500),(50000,1100),(100000,1800),(200000,2500),(400000,3100),(700000,3500),(1000000,3700)]
def frTop : Int × Int := (1200000, 2900)
/-- GR StG Art. 64 Abs. 1 with the 2025 indexed amounts (Art. 4: +9 %). -/
def grTarif : List (Int × Int) := [(0,900),(76300,1100),(122080,1400),(167860,1500),(228900,1600),(305200,1850),(457800,2150)]
def grTop : Int × Int := (677980, 1700)
/-- SH StG Art. 49 Abs. 2 and 3 (version in force 1.1.2024 to 31.12.2025). -/
def shTarif : List (Int × Int) := [(0,900),(350000,1900),(750000,2950)]
def shTop : Int × Int := (1750000, 2300)
/-- SO StG § 72 Abs. 1 (in force from 1.1.2021). -/
def soTarif : List (Int × Int) := [(0,750),(50000,1000),(100000,1250),(150000,1000),(1000000,1400),(2000000,1500)]
def soTop : Int × Int := (3000000, 1300)
/-- ZG StG § 44 Abs. 2 with the 2025 indexed amounts (§ 45: +1.6 %). -/
def zgTarif : List (Int × Int) := [(0,425),(254000,850),(508000,1275),(762000,1700)]

/-- TG StG § 54 Abs. 1 (in force from 1.1.2014) and GL StG Art. 46 Abs. 1 (version 2013-2025): flat simple rates. -/
def tgRate : Int := 1100
/-- UR StG Art. 57 Abs. 1 lit. a (version in force from 1.1.2025): the cantonal simple rate. -/
def urRate : Int := 1000
def glRate : Int := 3000
/-- VS LF art. 60 al. 1 (version 2021-2025): (lower limit of the class, per mille of the whole wealth x 1000); the first
class is read from 0 (the text starts at Fr. 1'000; art. 60 al. 2 drops fractions under Fr. 1'000). -/
def vsRates : List (Int × Int) := [(0,1000),(11000,1200),(21000,1300),(31000,1500),(51000,1700),(101000,1900),(201000,2000),(301000,2100),(401000,2200),(501000,2260),(601000,2320),(701000,2380),(801000,2440),(901000,2500),(1001000,2550),(1101000,2600),(1201000,2650),(1301000,2700),(1401000,2750),(1501000,2800),(1601000,2850),(1701000,2900),(1801000,2950),(1901000,3000)]

/-- BL StG (SGS 331) § 51 Abs. 1-2 (version in force since 1.1.2023). -/
def blFree : Int := 10000
def blTarif : List (Int × Int) := [(0,1100),(150000,2900),(350000,3300)]
/-- NE LCdir art. 53 al. 1-3 (same text in force on 1.1.2024 and from 1.1.2026): categories, 3,6 per mille on the whole fortune
above 500'000, and the rate of 52 % of the fortune for couples and single parents. -/
def neTarif : List (Int × Int) := [(0,0),(50000,3000),(200000,4000),(350000,5000)]
def neTop : Int × Int := (500000, 3600)
def neSplitPct : Int := 52

/-! JU, TI and AR rows of `nominalTicks`, lifted out of the match unchanged (A17, 12 Dec 2026); proved in
`nominalTicks_tariffs_match_source4`. -/

def juFree : Int := 58000
def juTarif : List (Int × Int) := [(0,500),(112000,750),(448000,950),(841000,1100),(1683000,1200)]
def tiFree : Int := 200000
def tiTarif : List (Int × Int) := [(0,1000),(200000,2000),(280000,2500),(700000,3000),(1380000,2500)]
def arLimit : Int := 250000
def arLow : Int := 500
def arHigh : Int := 550
def arTarif : List (Int × Int) := [(0,arLow),(arLimit,arHigh)]

/-- AR StG 621.11 Art. 52 (version in force from 1.1.2013): "1 Für Vermögen bis Fr. 250 000.– beträgt die einfache
Steuer 0,50 Promille. 2 Für Vermögen über Fr. 250 000.– beträgt die einfache Steuer 0,55 Promille." Two readings:
* `band` (default, the model's output): 0,50 per mille on the first Fr. 250 000 and 0,55 per mille on the part above;
* `whole`: the literal wording, a rate on the whole wealth: 0,55 per mille of all of it once it exceeds Fr. 250 000
  (a notch of Fr. 12.50 simple tax at the limit).
They agree up to Fr. 250 000 (`ar_readings_agree`) and differ by exactly Fr. 12.50 simple tax above it
(`ar_readings_gap`). The official ESTV tax calculator (2025 and 2026, Herisau) computes the `band` reading
(`ar_band_matches_estv`); no cantonal statement was checked. -/
inductive ArReading where
  | band
  | whole
  deriving Repr, DecidableEq

/-- AR simple wealth tax in 1/1,000,000 franc under reading `r` (see `ArReading`). -/
def arTicks (r : ArReading) (x : Int) : Int :=
  match r with
  | .band => (Schedule.ofList arTarif).ticks x
  | .whole => (if x > arLimit then arHigh else arLow) * x

def nominalTicks (cc : String) (x : Int) (married : Bool := false) : Int :=
  let sched := fun xs => (Schedule.ofList xs).ticks x
  match cc with
  | "GE" => geBaseTicks x
  | "BS" => if married then sched bsTarifB else sched bsTarifA
  | "AG" => sched agTarif
  | "AI" => aiRate*x
  | "JU" => if x < juFree then 0 else sched juTarif
  | "NE" =>
    let sx := if married then x*neSplitPct/100 else x
    let t := if sx > neTop.1 then neTop.2*sx else ((Schedule.ofList neTarif).ticks sx)
    if married then t*100/neSplitPct else t
  | "TI" => if x < tiFree then 0 else sched tiTarif
  | "UR" => urRate*x
  | "VS" => x * (vsRates).foldl (fun r (b,q) => if x >= b then q else r) 1000
  | "AR" => arTicks .band x
  | "TG" => tgRate*x
  | "NW" => nwRate*x
  | "GL" => glRate*x
  | "BE" => if x < beFree then 0 else sched beTarif
  | "BL" => if x < blFree then 0 else sched blTarif
  | "FR" => if x > frTop.1 then frTop.2*x else sched frTarif
  | "GR" => if x > grTop.1 then grTop.2*x else sched grTarif
  | "LU" => luRate*x
  | "OW" => owRate*x
  | "SG" => sgRate*x
  | "SH" => if x > shTop.1 then shTop.2*x else sched shTarif
  | "SO" => if x >= soTop.1 then soTop.2*x else sched soTarif
  | "ZG" => sched zgTarif
  | _ => 0

-- provenance: statute (expected tariffs parsed from the 2025 versions of BE StG Art. 65, BS StG § 50, AG StG § 55, AI StG Art. 45, LU StG § 60, OW StG Art. 55, SG StG Art. 65, NW StG Art. 54, FR LICD art. 62, GR StG Art. 64, SH StG Art. 49, SO StG § 72, ZG StG § 44 in the Global law repositories lexifina/switzerland-<canton>-law, saved as ch/law/wealth_*.md, sha256 in ChGlobal/TableAnchorsWealth.lean; parser the build tools)
/-- The rows `nominalTicks` uses for these 13 cantons are the 2025 statutory tariffs. GR and ZG are derived from the
statutory bands by the indexation rule: GR Art. 4 (three 3 % steps of the Landesindex since Dec 2005: x 109/100) and ZG § 45
(annual LIK adjustment: x 1016/1000); the two index factors are inputs read from the cantons' 2025 publications, not proved. -/
theorem nominalTicks_tariffs_match_source :
    beTarif = ChWealthAnchors.beTarif ∧ beFree = ChWealthAnchors.beFree ∧
    bsTarifA = ChWealthAnchors.bsTarifA ∧ bsTarifB = ChWealthAnchors.bsTarifB ∧
    agTarif = ChWealthAnchors.agTarif ∧ aiRate = ChWealthAnchors.aiRate ∧ luRate = ChWealthAnchors.luRate ∧
    owRate = ChWealthAnchors.owRate ∧ sgRate = ChWealthAnchors.sgRate ∧ nwRate = ChWealthAnchors.nwRate ∧
    frTarif = ChWealthAnchors.frTarif ∧ frTop = ChWealthAnchors.frTop ∧
    shTarif = ChWealthAnchors.shTarif ∧ shTop = ChWealthAnchors.shTop ∧
    soTarif = ChWealthAnchors.soTarif ∧ soTop = ChWealthAnchors.soTop ∧
    grTarif = ChWealthAnchors.grTarifStat.map (fun (b, q) => (b * 109 / 100, q)) ∧
    grTop = (ChWealthAnchors.grTopStat.1 * 109 / 100, ChWealthAnchors.grTopStat.2) ∧
    zgTarif = ChWealthAnchors.zgTarifStat.map (fun (b, q) => (b * 1016 / 1000, q)) := by decide

-- provenance: statute (expected rates parsed from TG StG § 54, GL StG Art. 46 (2013-2025 version), UR StG Art. 57 (2025) and VS LF art. 60 (2021-2025 version) in the Global law repositories, ch/law/wealth_*.md; parser the build tools)
/-- TG and GL rates, and the VS class table: every class limit and rate after the first, the first rate, and the open
class "Fr. 2'001'000 et au-dessus" (3,0 per mille, the rate of the last row). Each VS rate is the class's printed product
divided by its upper limit; for Fr. 1'601'000 à 1'700'000 the printed rate column says 2.8 but the product Fr. 4'845 is
2.85 per mille of Fr. 1'700'000, the model's value (an inconsistency inside the official table, not changed). -/
theorem nominalTicks_tariffs_match_source2 :
    tgRate = ChWealthAnchors.tgRate ∧ glRate = ChWealthAnchors.glRate ∧ urRate = ChWealthAnchors.urRate ∧
    vsRates.tail = ChWealthAnchors.vsClasses.tail ∧
    vsRates.head?.map (·.2) = ChWealthAnchors.vsClasses.head?.map (·.2) ∧
    vsRates.getLast?.map (·.2) = some ChWealthAnchors.vsOpen.2 := by decide

-- provenance: statute (expected tariffs parsed from BL StG § 51 (bl.clex.ch, official, version since 1.1.2023) and NE LCdir art. 53 (rsn.ne.ch official text as at 1.1.2024 via an archived copy, equal to the Global law repository version from 1.1.2026), ch/law/wealth_BL_*, wealth_NE_*; parser the build tools)
/-- BL and NE tariffs (19 of 23 cantons with this and the two theorems above). -/
theorem nominalTicks_tariffs_match_source3 :
    blFree = ChWealthAnchors.blFree ∧ blTarif = ChWealthAnchors.blTarif ∧
    neTarif = ChWealthAnchors.neTarif ∧ neTop = ChWealthAnchors.neTop ∧ neSplitPct = ChWealthAnchors.neSplitPct := by decide

-- provenance: statute (expected tariffs parsed from GE RCEPF D 3 08.05 Art. 18 al. 1-2 in the versions in force from 1.1.2025 (official SILGENEVE via an archived copy) and 1.1.2026 (SILGENEVE live = Global law repository lexifina/switzerland-geneva-law), JU Arrêté 641.111.23 for the tax year 2025 (official RSJU, LI Art. 48), TI LT Art. 49 (official Raccolta delle leggi via an archived copy, identical on 15.9.2025 and 8.2.2026), AR StG Art. 52 (Global law repository, version from 1.1.2013); ch/law/wealth_{GE,JU,TI,AR}_* + ARCHIVE_INDEX; parser the build tools)
/-- GE (2025 and 2026: bounds, rates and the printed cumulative amounts of the ordinary and the additional tax), JU, TI
and AR: with the three theorems above, the tariff of every one of the 23 cantons of `nominalTicks` is proved equal to
its statutory text. -/
theorem nominalTicks_tariffs_match_source4 :
    geBaseRows = ChWealthAnchors2.geBaseRows25 ∧ geAddTarif = ChWealthAnchors2.geAddTarif25 ∧
    geBaseRows26 = ChWealthAnchors2.geBaseRows26 ∧ geAddRows26 = ChWealthAnchors2.geAddRows26 ∧
    juFree = ChWealthAnchors2.juFree ∧ juTarif = ChWealthAnchors2.juTarif ∧
    tiFree = ChWealthAnchors2.tiFree ∧ tiTarif = ChWealthAnchors2.tiTarif ∧
    arLimit = ChWealthAnchors2.arLimit ∧ arLow = ChWealthAnchors2.arLow ∧ arHigh = ChWealthAnchors2.arHigh := by decide

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- The AR readings agree on wealth up to Fr. 250 000. -/
theorem ar_readings_agree (x : Int) (h0 : 0 ≤ x) (h : x ≤ arLimit) : arTicks .band x = arTicks .whole x := by
  simp only [arTicks, arTarif, arLimit, arLow, arHigh, Schedule.ticks, Schedule.ofList, List.map, bandsTicks, pos] at *
  have hn : ¬ x > 250000 := by omega
  simp only [hn, if_false]
  omega

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Above Fr. 250 000 the `whole` reading's simple tax exceeds the `band` reading's by exactly Fr. 12.50. -/
theorem ar_readings_gap (x : Int) (h : x > arLimit) : arTicks .whole x - arTicks .band x = 12500000 := by
  simp only [arTicks, arTarif, arLimit, arLow, arHigh, Schedule.ticks, Schedule.ofList, List.map, bandsTicks, pos] at *
  simp only [h, if_true]
  omega

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Where the AR readings part: Fr. 300 000 of taxable wealth, simple tax Fr. 152.50 (`band`) against Fr. 165 (`whole`). -/
theorem ar_readings_differ : arTicks .band 300000 = 152500000 ∧ arTicks .whole 300000 = 165000000 := by decide

-- provenance: independent (expected values are the official ESTV calculator's answers, ch/law/wealth_AR_estv_ar_*.json)
/-- The ESTV calculator's AR simple wealth tax (Herisau, 2025: Fr. 250 000 / 251 000 / 300 000 / 1 000 000; 2026:
Fr. 300 000), rounded to the franc, is the `band` reading's at every point and the `whole` reading's at none above the
limit. -/
theorem ar_band_matches_estv :
    ChWealthAnchors2.arEstv.all (fun (w, s) => divR .halfUp (arTicks .band w) 1000000 == s) = true ∧
    (ChWealthAnchors2.arEstv.filter (fun (w, _) => w > arLimit)).all
      (fun (w, s) => divR .halfUp (arTicks .whole w) 1000000 != s) = true ∧
    ChWealthAnchors2.arEstv2026.all (fun (w, s) => divR .halfUp (arTicks .band w) 1000000 == s) = true := by decide


def multipliers (cc bfs : String) : Option (Int × Int) :=
  match cc, bfs with
  | "BS", "2701" => some (10000,0)
  | "GE", "6621" => some (14850,4549)
  | "GE", "6607" => some (14850,4800)
  | "AG", "4001" => some (11100, 9600)
  | "AI", "3101" => some (9600, 5600)
  | "BL", "2829" => some (10000, 6500)
  | "BL", "2822" => some (10000, 5300)
  | "BL", "2769" => some (10000, 6000)
  | "FR", "2196" => some (10000, 8000)
  | "GR", "3901" => some (9500, 8800)
  | "GR", "3561" => some (9500, 9000)
  | "GR", "3911" => some (9500, 9000)
  | "LU", "1061" => some (15500, 15500)
  | "LU", "1058" => some (15500, 14500)
  | "OW", "1407" => some (32500, 38600)
  | "SG", "3203" => some (10500, 13800)
  | "SG", "3342" => some (10500, 11700)
  | "SG", "3444" => some (10500, 12200)
  | "SG", "3233" => some (10500, 9200)
  | "SH", "2939" => some (7900, 8600)
  | "SH", "2920" => some (7900, 9200)
  | "ZG", "1711" => some (8200, 5211)
  | "BE", "351" => some (29750, 15400)
  | "SO", "2601" => some (10400, 10700)
  | "TG", "4566" => some (10900, 14400)
  | "TG", "4671" => some (10900, 13600)
  | "NW", "1509" => some (26600, 23500)
  | "NW", "1510" => some (26600, 18700)
  | "GL", "1632" => some (5970, 5600)
  | "AR", "3001" => some (33000, 41000)
  | "VS", "6266" => some (10000, 11000)
  | "UR", "1201" => some (10000, 9500)
  | "TI", "5002" => some (10000, 9300)
  | "NE", "6458" => some (12400, 6500)
  | "JU", "6711" => some (28500, 19000)
  | _, _ => none

/- TG StG §54 and annual ESTV TaxYear2026 publication:
"FortuneRateCanton":109; Frauenfeld BFS4566 "FortuneRateCity":142,
Kreuzlingen BFS4671 "FortuneRateCity":136. Percentages scaled by100.
https://swisstaxcalculator.estv.admin.ch/delegate/ost-integration/v1/lg-proxy/operation/c3b67379_ESTV/API_exportManySimpleRates
SHA256 ff0a56608feeb4610e25aa63d2d2c80a6ffb7fb424374e3e53bd9005d282639b.
Published2026 municipality totals, church excluded; otherTGmunicipalities not priced. -/
def locationMultipliers (g : CanonGlobal) : Option (Int × Int) :=
  if g.year == 2026 && TaxKernel.K.«canton».str g.raw == "TG" then
    match TaxKernel.K.«municipality».str g.raw with
    | "4566" => some (10900, 14200)
    | "4671" => some (10900, 13600)
    | _ => none
  else if TaxKernel.K.«canton».str g.raw == "AI" && TaxKernel.K.«municipality».str g.raw == "3112" &&
    TaxKernel.K.«chTaxLocationID».int g.raw == 905000003 then some (9600,6300)
  else multipliers (TaxKernel.K.«canton».str g.raw) (TaxKernel.K.«municipality».str g.raw)

def legalReference (cc : String) : String :=
  match cc with
  | "BS" => "StG 640.100 §§2(3),50-52; officialversions6558(2025)/6834(2026), https://www.gesetzessammlung.bs.ch/api/de/texts_of_law/640.100; Stadt Basel BFS2701: no municipal tax, wealth liability cantonal"
  | "GE" => "LIPP D3 08 Art.59,60,67; LCACant D3 07 Art.2; LGCP Art.291-294; https://silgeneve.ch/legis/program/books/rsg/htm/rsg_d3_08.htm; RCEPF D3 08.05 Art.18 annual indexed limits"
  | "NE" => "LCdir 631.0 Art.53; 631.00 Art.1(6); https://rsn.ne.ch/DATA/program/books/rsne/htm/631.0.htm"
  | "JU" => "LI Art.48, Arrêté 641.111.23 Art.3 (2025); https://rsju.jura.ch/fr/viewdocument.html?idn=20113&id=39175&v=1&Download=1"
  | "TI" => "LT 640.100 Art.49(1)-(3),49a; https://www3.ti.ch/CAN/RLeggi/public/index.php/raccolta-leggi/legge-piatta/num/580"
  | "VS" => "StG 642.1 Art.60,179; https://lex.vs.ch/api/de/texts_of_law/642.1/versions/3445"
  | "UR" => "StG 3.2211 Art.55,57; https://rechtsbuch.ur.ch/api/de/texts_of_law/3.2211/versions/1087"
  | "AR" => "StG 621.11 Art.52; https://ar.clex.ch/api/de/texts_of_law/621.11"
  | "TG" => "StG 640.1 §54; StV 640.11 §48(1); https://www.rechtsbuch.tg.ch/api/de/texts_of_law/640.11"
  | "NW" => "StG 521.1 Art.54; https://gesetze.nw.ch/api/de/texts_of_law/521.1/versions/1337"
  | "GL" => "StG VI C/1/1 Art.46; https://gesetze.gl.ch/api/de/texts_of_law/VI%20C%2F1%2F1/versions/2516"
  | "AG" => "StG §§55,57; https://gesetzessammlungen.ag.ch/api/de/texts_of_law/651.100"
  | "AI" => "StG Art.1(2),3,45; https://ai.clex.ch/api/de/texts_of_law/640.000; official 2025 rates district18% plus Steinegg school45%"
  | "BE" => "StG Art.65; https://www.belex.sites.be.ch/api/de/texts_of_law/661.11/versions/3018"
  | "BL" => "StG §51; https://bl.clex.ch/api/de/texts_of_law/331"
  | "FR" => "DStG Art.62; https://bdlf.fr.ch/api/de/texts_of_law/631.1"
  | "GR" => "StG Art.4,64; https://www.gr-lex.gr.ch/api/de/texts_of_law/720.000/versions/3555"
  | "LU" => "StG §60; https://srl.lu.ch/api/de/texts_of_law/620/versions/4405"
  | "OW" => "StG Art.55; https://gdb.ow.ch/api/de/texts_of_law/641.4/versions/1904"
  | "SG" => "StG Art.65,215; StV 811.11 Art.88(1); https://www.gesetzessammlung.sg.ch/api/de/texts_of_law/811.11/versions/3565"
  | "SH" => "StG Art.49; https://rechtsbuch.sh.ch/api/de/texts_of_law/641.100/versions/2022"
  | "SO" => "StG §72; VV 614.12 §4 (2025 version5224); https://bgs.so.ch/api/de/texts_of_law/614.12/versions/5224"
  | "ZG" => "StG §§44,45; https://bgs.zg.ch/api/de/texts_of_law/632.1/versions/2510"
  | _ => ""


def nominalBase (g : CanonGlobal) : Int :=
  if TaxKernel.K.«canton».str g.raw == "GE" || TaxKernel.K.«canton».str g.raw == "SO" then pos (TaxKernel.K.«chTaxableFortune».int g.raw)
  else toMultiple .down 1000 (pos (TaxKernel.K.«chTaxableFortune».int g.raw))

/-- Collection minima apply here only when all stated household income sources are zero.
SG StV 811.11 Art.88(1): simple income and wealth tax <= CHF20 is not invoiced.
TG StV 640.11 §48(1): "Beläuft sich die einfache Steuer einer Steuerperiode
bei den Hauptsteuern auf weniger als Fr. 30, werden sie nicht bezogen."
Use the wholeCHF simple assessment for this collection decision, retaining the
unrounded tariff fraction for the tax amounts. Fresh official ESTV2025/2026
27000wealth responses publish "FortuneSimpleTaxCanton":30 and
"FortuneSimpleTaxCity":30; raw1.1per-mille tax is29.7.
Current StVversion effective1Jan2025; §48(1) unchanged since1Jan2011.
https://www.rechtsbuch.tg.ch/api/de/texts_of_law/640.11
SHA256 b8582a95ec094b1b80fcb4e452221c1a13dd44b1bd510e14c6194c42cd168281. -/
def zeroStatedIncome (g : CanonGlobal) : Bool :=
  g.household.adults.all (fun a => a.wages == 0 && a.selfEmployment == 0 && a.pension == 0) &&
  g.household.interest == 0 && g.household.dividends == 0 &&
  g.household.capitalGains == 0 && g.household.rentalIncome == 0

/-- BS StG §50: thousand-franc base, marital tariff; §51 zero-income reductions.
§52 caps reductions at a floor of five per mille of taxable wealth. Only cases
whose ordinary reduced tax is already below that floor are enabled; no unknown
wealth yield or income tax on that yield is supplied by the model. -/
def bsReducedTicks (g : CanonGlobal) : Int :=
  let b := nominalBase g
  let t := nominalTicks "BS" b g.household.married
  let statedWealth := pos (TaxKernel.K.«chTaxableFortune».int g.raw)
  let retained := if statedWealth <= 100000 then 25 else if statedWealth <= 200000 then 50 else if statedWealth <= 400000 then 75 else 100
  t * retained / 100

/-- BS StG640.100 §52: "Einkommenssteuer auf dem Vermögensertrag".
Household receipts alone do not supply assessed net yield and tax attributable
 to it. Apply §52 only to separately stated zero assessments (2025/2026). -/
def bsAssessedZeroYield (g : CanonGlobal) : Bool :=
  (g.raw.getObjValAs? Int "chNetWealthYield").toOption == some 0 &&
  (g.raw.getObjValAs? Int "chIncomeTaxOnWealthYield").toOption == some 0

def bsNominalSupported (g : CanonGlobal) : Bool :=
  if TaxKernel.K.«canton».str g.raw != "BS" then true else
    zeroStatedIncome g &&
    (!bsAssessedZeroYield g || bsReducedTicks g <= 5000 * nominalBase g)

def geNominalSupported (g : CanonGlobal) : Bool :=
  -- LIPP Art.60: "60% du revenu net imposable"; "domiciliés en Suisse".
  -- This route prices the ordinary tariff; a final income-limited assessment
  -- is a separate input stage, requiring facts not supplied by taxable wealth.
  TaxKernel.K.«canton».str g.raw != "GE" ||
  TaxKernel.K.«chWealthAssessmentStage».str g.raw != "after income-dependent limitation"

def enabled (g : CanonGlobal) : Bool :=
  -- BS StG640.100 §50 is unchanged; GE RCEPF Art.18 supplies separate2026 bands.
  (g.year == 2025 || (g.year == 2026 &&
    (TaxKernel.K.«canton».str g.raw == "BS" || TaxKernel.K.«canton».str g.raw == "GE" ||
     TaxKernel.K.«canton».str g.raw == "TG"))) &&
  g.entity != .company &&
  TaxKernel.K.«chInputBasis».str g.raw == "taxable wealth after personal deductions" &&
  (locationMultipliers g).isSome && geNominalSupported g && bsNominalSupported g


def charges (g : CanonGlobal) : List Charge :=
  let cc := TaxKernel.K.«canton».str g.raw
  match locationMultipliers g with
  | none => []
  | some (statePct, cityPct) =>
    let b := nominalBase g
    let geTicks := if g.year == 2026 then geBaseTicks26 b else geBaseTicks b
    let geAdditional := if g.year == 2026 then geAdditionalTicks26 b else geAdditionalTicks b
    let collectible := !(zeroStatedIncome g &&
      ((cc == "SG" && nominalTicks cc b <= 20000000) ||
       -- StV§48(1): "weniger als Fr.30"; wholeCHF simple assessment, bothyears.
       (cc == "TG" && divR .halfUp (nominalTicks cc b) 1000000 < 30)))
    let due := fun pct => if collectible then divR .halfUp
      (pct * (if cc == "GE" then geTicks else nominalTicks cc b
        (g.household.married || TaxKernel.K.«wealthChildTariff».bool g.raw))) 10000000000 else 0
    -- BS StG640.100 §2(3), official editions6558(2025)/6834(2026):
    -- "In der Stadt Basel werden keine kommunalen Steuern erhoben."
    -- BS location support is Stadt Basel BFS2701: total liability is cantonal.
    -- Official editions and hashes: ownch/X64df8d39_law.json.
    let bsTotal := if cc == "BS" then divR .halfUp (bsReducedTicks g) 1000000 else 0
    let bsStateDue := bsTotal
    let bsCityDue : Int := 0
    let stateDue := if cc == "BS" then bsStateDue else if cc == "GE" then
      divR .halfUp (statePct * geTicks + 10000 * geAdditional) 10000000000
      else due statePct
    let cityDue := if cc == "BS" then bsCityDue else due cityPct
    [charge .wealth s!"Vermögenssteuer {cc} (Staat)" b id (fun _ => stateDue)
      (event := s!"31 December {g.year}") (level := .state)
      (statute := s!"{legalReference cc}; ordinary tariff before income-dependent limitation; annual multiplier, {g.year}"),
     charge .wealth s!"Vermögenssteuer {cc} (Gemeinde)" b id (fun _ => cityDue)
      (event := s!"31 December {g.year}") (level := .local)
      (statute := s!"{legalReference cc}; ordinary tariff before income-dependent limitation; municipal multiplier, {g.year}")]

/- Schwyz StG SRSZ172.200 §48(1): "Die Vermögenssteuer beträgt 0.6 Promille
 des steuerbaren Vermögens." §48(2): "auf die nächsten tausend Franken abgerundet."
Official PDF edition1Feb2026, §48 unchanged since21May2014, read for2025/2026:
https://www.sz.ch/public/upload/assets/29694/172_200.pdf?fp=20
SHA256b2835850ff9b92092e483bb34652ae7ce85a0bce7c884173600cc7c4ec56f401.
§2(1)/§3 cantonal and district/municipality multipliers. Published ESTV
API_exportManySimpleRates, CantonSZ/BfsID1372/BfsNameSchwyz:
2025 "FortuneRateCanton":115,"FortuneRateCity":175;
2026 "FortuneRateCanton":110,"FortuneRateCity":175.
Sources/versions/hashes in owners/CH/FIXES.md and sources/sz_rates2026.meta.json.
The explicit base is after valuation, debt and §47 personal deductions. No
jurisdiction allocation or church tax. Only municipalitySchwyz is priced here;
other municipalities need their own stated identity and published annual rates. -/
def szEnabled (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.entity != .company &&
  TaxKernel.K.«canton».str g.raw == "SZ" && TaxKernel.K.«municipality».str g.raw == "1372" &&
  TaxKernel.K.«chInputBasis».str g.raw == "taxable wealth after personal deductions"

def szCharges (g : CanonGlobal) : List Charge :=
  let b := nominalBase g
  let statePct : Int := if g.year == 2026 then 110 else 115
  let due := fun pct => divR .halfUp (pct * 600 * b) 100000000
  [charge .wealth "Vermögenssteuer Schwyz (Staat)" b id (fun _ => due statePct)
    (event := s!"31 December {g.year}") (level := .state)
    (statute := s!"SZ StG SRSZ172.200 §48(1)-(2); taxable wealth after deductions; ESTV {g.year} multiplier {statePct}%"),
   charge .wealth "Vermögenssteuer Schwyz (Bezirk/Gemeinde)" b id (fun _ => due 175)
    (event := s!"31 December {g.year}") (level := .local)
    (statute := s!"SZ StG SRSZ172.200 §§2,3,48; municipality Schwyz BFS1372; ESTV {g.year} combined district/municipality multiplier175%; church tax excluded")]


/-- LU StG 620 §60(1)-(2): 0.75 per mille per unit, base in full CHF1000.
Kantonsratsbeschluss 1 December 2025, paragraph 1: state 1.45 units for 2026.
Official definitive 2026 municipality publication (no church): Luzern total 2.90,
Horw total 2.85, hence municipal 1.45 and 1.40. Both totals remain below §62(2)'s
3.0 per mille ceiling. Sources and original quotations: Y26D/FIXES.md.
https://steuern.lu.ch/publikationen/nav_einheiten_tarife/stnap_steuereinheiten_2026 -/
def luMultipliers26 (bfs : String) : Option (Int × Int) :=
  match bfs with
  | "1061" => some (14500, 14500)
  | "1058" => some (14500, 14000)
  | _ => none

def luEnabled26 (g : CanonGlobal) : Bool :=
  g.year == 2026 && g.entity != .company &&
  TaxKernel.K.«canton».str g.raw == "LU" &&
  TaxKernel.K.«chInputBasis».str g.raw == "taxable wealth after personal deductions" &&
  (luMultipliers26 (TaxKernel.K.«municipality».str g.raw)).isSome

def luCharges26 (g : CanonGlobal) : List Charge :=
  match luMultipliers26 (TaxKernel.K.«municipality».str g.raw) with
  | none => []
  | some (statePct, cityPct) =>
    let b := nominalBase g
    let due := fun pct => divR .halfUp (pct * 750 * b) 10000000000
    [charge .wealth "Vermögenssteuer LU (Staat)" b id (fun _ => due statePct)
      (event := "31 December 2026") (level := .state)
      (statute := "LU StG 620 §§60,62(2); Kantonsratsbeschluss 1 December 2025 para.1: 2026 Staatssteuer 1.45 Einheiten"),
     charge .wealth "Vermögenssteuer LU (Gemeinde)" b id (fun _ => due cityPct)
      (event := "31 December 2026") (level := .local)
      (statute := "LU StG 620 §§60,62(2); definitive 2026 units, Luzern 1.45 / Horw 1.40; https://steuern.lu.ch/publikationen/nav_einheiten_tarife/stnap_steuereinheiten_2026")]


/-- BE StG 661.11 art.65, version in force 1 January–31 December 2026:
the indexed bands remain unchanged. Official 2026 Steueranlagen: state 2.975,
City of Bern (BFS351) 1.54. Article66 can reduce the nominal charge according to
net wealth income; this assessed-base profile requires confirmation that it does
not reduce the charge. It does not infer that fact from household gross income.
https://www.sv.fin.be.ch/de/start/themen/steuern-berechnen/steueranlagen.html -/
def beEnabled26 (g : CanonGlobal) : Bool :=
  g.year == 2026 && g.entity != .company &&
  TaxKernel.K.«canton».str g.raw == "BE" && TaxKernel.K.«municipality».str g.raw == "351" &&
  TaxKernel.K.«chInputBasis».str g.raw == "taxable wealth after personal deductions" &&
  TaxKernel.K.«chWealthNoCapReductionConfirmed».bool g.raw

def beCharges26 (g : CanonGlobal) : List Charge :=
  let b := nominalBase g
  let due := fun pct => divR .halfUp (pct * nominalTicks "BE" b) 10000000000
  [charge .wealth "Vermögenssteuer BE (Staat)" b id (fun _ => due 29750)
    (event := "31 December 2026") (level := .state)
    (statute := "BE StG 661.11 arts.65-67, version2026; art.66 non-reduction confirmed; published cantonal Steueranlage 2026: 2.975"),
   charge .wealth "Vermögenssteuer BE (Gemeinde)" b id (fun _ => due 15400)
    (event := "31 December 2026") (level := .local)
    (statute := "BE StG 661.11 arts.65-67; City of Bern BFS351 definitive municipal Steueranlage 2026: 1.54; official Gemeindeanlagen table dated11June2026")]


/-- OW StG GDB641.4 arts.2,55,56,67, version1January2026: simple wealth
tax 0.2 per mille, full CHF1000 base. Official tax-office publication12January2026
gives state3.15 plus0.10 earmarked units and Sarnen3.76 plus0.10 earmarked units.
GDB740.2 art.8 governs the flood-protection supplement. Art.56 can replace the
ordinary income/wealth taxes with a property minimum; require an explicit fact
that this replacement does not apply. https://www.ow.ch/publikationen/8258 -/
def owEnabled26 (g : CanonGlobal) : Bool :=
  g.year == 2026 && g.entity != .company &&
  TaxKernel.K.«canton».str g.raw == "OW" && TaxKernel.K.«municipality».str g.raw == "1407" &&
  TaxKernel.K.«chInputBasis».str g.raw == "taxable wealth after personal deductions" &&
  TaxKernel.K.«chOrdinaryTaxNotReplacedConfirmed».bool g.raw

def owCharges26 (g : CanonGlobal) : List Charge :=
  let b := nominalBase g
  let due := fun pct => divR .halfUp (pct * 200 * b) 10000000000
  [charge .wealth "Vermögenssteuer OW (Staat)" b id (fun _ => due 32500)
    (event := "31 December 2026") (level := .state)
    (statute := "OW StG GDB641.4 arts.2,55,56,67 version2026; GDB740.2 art.8; state3.15+0.10 units, 2026 publication12January2026; ordinary-tax non-replacement confirmed"),
   charge .wealth "Vermögenssteuer OW (Gemeinde)" b id (fun _ => due 38600)
    (event := "31 December 2026") (level := .local)
    (statute := "OW StG GDB641.4 arts.2,55,56,67; Sarnen BFS1407 municipal3.76+0.10 units, 2026 publication12January2026; church tax excluded")]


/- Vaud LI art.59(1), published indexed wealth tariffs 2025/2026.
Official 2025 instructions p.60 and 2026 deductions p.2:
"Par CHF 1000 de fortune en plus"; 2025 CHF710000/1754.20/3.39,
2026 CHF711000/1757.35/3.39. Earlier anchors in both years:
CHF60000/32.65/0.97; CHF95000/66.60/1.69;
CHF120000/108.85/1.69; CHF177000/205.20/2.42;
CHF355000/635.95/3.15. Prefix tax cents and cents per CHF1000 below.
Both complete published annual tables reproduce nearest CHF0.05 base tax.
"Les fractions inférieures à 1'000 francs sont abandonnées";
"La fortune nette ... n'atteint pas CHF60000 ... CHF120000 pour
les couples / partenaires enregistrés vivant en ménage commun."
LICom art.8(3ter): "L'impôt cantonal et communal sur la fortune ne doit pas
être inférieur à 3‰ après l'application de l'alinéa3."
This route prices the ordinary LI art.59(1) tariff before income-dependent
limitation. LICom art.8(3) and LI art.29's net-income and deemed-return facts
belong to the separate final limited assessment. The limitation's history
and calculation examples are described by the official Vaud authority
(current page fetched26Nov2026):
https://www.vd.ch/dfts/dgf/administration-cantonale-des-impots/bouclier-fiscal
SHA256da81f82a04d3b7225c3e3f68e251f7596ad7867e6c164c329482eeff5171381e.
Original words: "60 % du revenu imposable net"; "revenu minimal de 1% de la fortune".
Annual tariff and municipal coefficients remain the separately published figures.
Official tax-authority source URLs, year publications, hashes and full conditions
are recorded in owners/CH/FIXES.md. Lausanne BFS5586, both years:
"FortuneRateCanton":155,"FortuneRateCity":78.5, ESTV annual metadata.
Final stated taxable wealth must equal the supplied domestic listed-share values,
with no debt, business deduction, real-estate valuation or allocation.
The positive ordinary tariff includes childless single adults from the annual
summary anchor CHF60000; other profiles retain CHF120000. Lower-wealth
exemption routing is not priced. Source: owners/CH/VD_SINGLE_POSITIVE_SOURCE.md. -/
def vdTariffCents (year : Nat) (b : Int) : Int :=
  let last : Int × Int × Int := if year == 2026 then (711000,175735,339) else (710000,175420,339)
  let anchors := ([(60000,3265,97),(95000,6660,169),(120000,10885,169),
    (177000,20520,242),(355000,63595,315)] : List (Int × Int × Int)) ++ [last]
  let cents := anchors.foldl (fun t (start,baseTax,rate) =>
    if b >= start then baseTax + ((b-start)/1000)*rate else t) 0
  ((cents+2)/5)*5

def vdBaseCents (g : CanonGlobal) : Int :=
  let b := nominalBase g
  vdTariffCents g.year b

def vdOrdinaryEnabled (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.entity == .household &&
  TaxKernel.K.«canton».str g.raw == "VD" &&
  (TaxKernel.K.«municipality».str g.raw == "5586" || TaxKernel.K.«municipality».str g.raw == "5589") &&
  TaxKernel.K.«chInputBasis».str g.raw == "taxable wealth after personal deductions" &&
  !g.assets.isEmpty &&
  g.assets.all (fun a => a.kind == .listedShares && a.debt == 0 && ChGlobal.ChPlace.ofText a.region == ChGlobal.ChPlace.vd && a.statutoryValue >= 0) &&
  g.assets.foldl (fun s a => s+a.statutoryValue) 0 == TaxKernel.K.«chTaxableFortune».int g.raw &&
  (if g.household.married then g.household.adults.length == 2 else g.household.adults.length == 1) &&
  (nominalBase g >= 120000 ||
    (!g.household.married && g.household.children.isEmpty && nominalBase g >= 60000)) &&
  -- VD LI art.59(1), annual2025/2026 tables: ordinary tariff before limitation.
  -- LICom art.8(3)/LI art.29 concern a separate final income-limited assessment.
  TaxKernel.K.«chWealthAssessmentStage».str g.raw != "after income-dependent limitation"

def vdOrdinaryCharges (g : CanonGlobal) : List Charge :=
  -- VD LI art.59(1), official ESTV2025/2026 annual coefficients:
  -- Prilly BFS5589 "FortuneRateCanton":155, "FortuneRateCity":72.5.
  -- Lausanne BFS5586 "FortuneRateCity":78.5. Municipalities in cantonVaud.
  -- API_exportManySimpleRates, TaxGroupID23, each TaxYear read independently.
  -- 2025 rawSHA84ebdf99a415924acdda75f46558b8708cf7cc254c78d287c868949f6e391380;
  -- 2026 rawSHA2145e3ac7c18792d3b0ff02cf680568215dd17c2d3dd1756b077805436f6a772.
  -- SourceURL https://swisstaxcalculator.estv.admin.ch/delegate/ost-integration/v1/lg-proxy/operation/c3b67379_ESTV/API_exportManySimpleRates
  let prilly := TaxKernel.K.«municipality».str g.raw == "5589"
  let cityName := if prilly then "Prilly" else "Lausanne"
  let cityPct := if prilly then 7250 else 7850
  let b := nominalBase g
  let due := fun pct => divR .halfUp (pct * vdBaseCents g) 1000000
  [charge .wealth "Impôt sur la fortune Vaud (canton)" b id (fun _ => due 15500)
    (event := s!"31 December {g.year}") (level := .state)
    (statute := s!"VD LI art.59(1); indexed tariff {g.year}; cantonal coefficient155%; ordinary tariff before income-dependent limitation under LICom art.8(3)/LI art.29"),
   charge .wealth s!"Impôt sur la fortune {cityName} (commune)" b id (fun _ => due cityPct)
    (event := s!"31 December {g.year}") (level := .local)
    (statute := s!"VD LI art.59(1); {cityName} BFS{TaxKernel.K.«municipality».str g.raw}; published {g.year} communal coefficient{cityPct}/100%; ordinary tariff before income-dependent limitation; supplied final net taxable wealth; church tax excluded")]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vdTariffCents 2025 60000 == 3265
#guard vdTariffCents 2026 60000 == 3265
#guard vdTariffCents 2025 711000 == 175760
#guard vdTariffCents 2026 711000 == 175735


/-- Basel city, assessed wealth, both tax years. Official StG640.100 versions
6558 (2025) and6834 (2026), §§2(3),3,6,9,50-53: the tariffs and reductions
are unchanged. §51 uses assessed taxable income, not missing gross receipts.
The explicit assessment certification covers full-year resident Basel liability,
final taxable wealth/income, joint status and §35(1)(a)/(b) eligibility.
§52 non-reduction is separately certified; no wealth-yield cap is inferred.
The existing whole-CHF half-up display convention is retained; the exact
pre-display fraction is reported and statutory payment rounding remains open.
Sources, German quotations and conditions: Y26D/FIXES.md.
https://www.gesetzessammlung.bs.ch/api/de/texts_of_law/640.100/versions/6834 -/
def bsAssessedRequested (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.entity == .household &&
  TaxKernel.K.«canton».str g.raw == "BS" && TaxKernel.K.«chBsWealthAssessmentConfirmed».bool g.raw

def bsAssessedEnabled (g : CanonGlobal) : Bool :=
  bsAssessedRequested g && TaxKernel.K.«municipality».str g.raw == "2701" &&
  TaxKernel.K.«chInputBasis».str g.raw == "taxable wealth after personal deductions" &&
  (g.raw.getObjValAs? Int "chTaxableFortune").toOption.isSome &&
  TaxKernel.K.«chTaxableFortune».int g.raw >= 0 &&
  (g.raw.getObjValAs? Int "chBsTaxableIncome").toOption.isSome &&
  TaxKernel.K.«chBsTaxableIncome».int g.raw >= 0 &&
  (g.raw.getObjValAs? Bool "chBsDependentDeductionEligible").toOption.isSome &&
  TaxKernel.K.«chWealthNoCapReductionConfirmed».bool g.raw &&
  g.household.adults.length == (if g.household.married then 2 else 1) &&
  g.household.adults.all (fun a => decide (a.age >= 18))

def bsAssessedTicks (g : CanonGlobal) : Int :=
  let wealth := TaxKernel.K.«chTaxableFortune».int g.raw
  let incomeLimit : Int := if g.household.married ||
      TaxKernel.K.«chBsDependentDeductionEligible».bool g.raw then 20000 else 14000
  let retained : Int := if TaxKernel.K.«chBsTaxableIncome».int g.raw > incomeLimit then 100
    else if wealth <= 100000 then 25 else if wealth <= 200000 then 50
    else if wealth <= 400000 then 75 else 100
  nominalTicks "BS" (nominalBase g) g.household.married * retained / 100

def bsAssessedCharges (g : CanonGlobal) : List Charge :=
  if !bsAssessedEnabled g then [] else
    let b := nominalBase g
    let ref := if g.year == 2026 then "6834 (1 January 2026)" else "6558 (1 January 2025)"
    [charge .wealth "Vermögenssteuer Basel-Stadt (Staat)" (TaxKernel.K.«chTaxableFortune».int g.raw)
      (fun _ => b) (fun _ => divR .halfUp (bsAssessedTicks g) 1000000)
      (event := s!"31 December {g.year}") (level := .state)
      (statute := s!"BS StG 640.100 §§2(3),3,6,9,50-53; official version {ref}; final assessed inputs; §52 non-reduction certified; whole-CHF display only")]

def bsAssessedNotes (g : CanonGlobal) : List String :=
  if !bsAssessedRequested g then [] else if !bsAssessedEnabled g then
    ["BS assessed wealth: incomplete or unsupported assessment facts; no BS amount computed. Requires Basel city2701, final nonnegative taxable wealth/income, explicit §35 dependent-deduction status, full-year resident assessment and §52 non-reduction certification."]
  else
    [s!"BS exact statutory amount before display: {bsAssessedTicks g}/1000000 CHF. Whole-CHF half-up is the interface display convention; final payment rounding is not verified. Valuation/deductions, residence/year allocation, special-status eligibility, church tax and the §52 reduction calculation are not derived from gross household receipts."]


/- Basel city BFS2701, BS StG640.100 §§2(3),50-53, official editions
1 January2025 and1 January2026, operative text identical:
§2(3): "In der Stadt Basel werden keine kommunalen Steuern erhoben."
§52: "deren Vermögenssteuer und deren Einkommenssteuer auf dem
Vermögensertrag zusammen den Betrag von 50 Prozent des Vermögensertrags
übersteigen ... höchstens jedoch auf 5 Promille des steuerbaren Vermögens."
With explicitly stated zero income and zero wealth yield, the reduction stops
at 5‰ when the ordinary tax exceeds it. This profile requires final assessed
domestic listed-share wealth, no debt, complete zero household income fields,
no additional receipts, and wealth above CHF400000. The latter excludes
§51's wealth bands: "75% ... CHF100000, 50% ... CHF200000, 25% ... CHF400000".
Both editions §50(3): "auf die nächsten 1000 Franken abgerundet" applies to
the ordinary tariff. §52's floor uses the stated taxable wealth itself.
§53 calendar-year assessment; supplied final annual net assessment is required.
Whole-CHF half-up is the existing interface display convention, not a claim
about final payment rounding. URLs, hashes and conditions: owners/CH/FIXES.md. -/
def bsExplicitZeroIncome (g : CanonGlobal) : Bool :=
  let h := g.raw.getObjValD TaxKernel.K.«household».name
  let fields := ["interest", "dividends", "capitalGains", "rentalIncome"]
  (h.getObjValAs? Bool "married").toOption.isSome &&
  fields.all (fun key => (h.getObjValAs? Int key).toOption == some 0) &&
  match (h.getObjValD TaxKernel.K.«adults».name).getArr?.toOption with
  | none => false
  | some adults => !adults.isEmpty && adults.all (fun a =>
      (["wages", "selfEmployment", "pension"] : List String).all
        (fun key => (a.getObjValAs? Int key).toOption == some 0))

def bsZeroYieldEnabled (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.entity == .household &&
  TaxKernel.K.«canton».str g.raw == "BS" && TaxKernel.K.«municipality».str g.raw == "2701" &&
  TaxKernel.K.«chInputBasis».str g.raw == "taxable wealth after personal deductions" &&
  TaxKernel.K.«chTaxableFortune».int g.raw > 400000 && !g.assets.isEmpty &&
  g.assets.all (fun a => a.kind == .listedShares && a.debt == 0 && ChGlobal.ChPlace.ofText a.region == ChGlobal.ChPlace.bs && a.statutoryValue >= 0) &&
  g.assets.foldl (fun s a => s+a.statutoryValue) 0 == TaxKernel.K.«chTaxableFortune».int g.raw &&
  -- BS StG640.100 §52 requires the assessed yield and the income tax on that yield.
  bsAssessedZeroYield g &&
  g.incomes.isEmpty && bsExplicitZeroIncome g && zeroStatedIncome g &&
  g.household.adults.length == (if g.household.married then 2 else 1) &&
  g.household.adults.all (fun a => decide (a.age >= 18)) &&
  nominalTicks "BS" (nominalBase g) g.household.married > 5000 * TaxKernel.K.«chTaxableFortune».int g.raw

def bsZeroYieldCharges (g : CanonGlobal) : List Charge :=
  -- BS StG640.100 §2(3), both2025/2026: "In der Stadt Basel werden keine kommunalen Steuern erhoben."
  -- BS StG640.100 §52: "höchstens jedoch auf 5 Promille des steuerbaren Vermögens".
  -- With zero yield, the reduction stops at this floor (unchanged in 2025/2026).
  let bsTotal := divR .halfUp (5000 * TaxKernel.K.«chTaxableFortune».int g.raw) 1000000
  let stateDue := bsTotal
  let cityDue : Int := 0
  let wealth := TaxKernel.K.«chTaxableFortune».int g.raw
  [charge .wealth "Vermögenssteuer Basel-Stadt (Staat)" wealth id
    (fun _ => stateDue)
    (event := s!"31 December {g.year}") (level := .state)
    (statute := s!"BS StG640.100 §§2(3),50-53; official 1 January{g.year} edition; zero stated income and yield; §52 reduction floor5 per mille; Stadt Basel BFS2701 cantonal liability; no municipal tax; whole-CHF display"),
   charge .wealth "Vermögenssteuer Basel-Stadt (Gemeinde)" wealth id
    (fun _ => cityDue)
    (event := s!"31 December {g.year}") (level := .local)
    (statute := s!"BS StG640.100 §2(3),50-53; Stadt Basel BFS2701: no municipal tax; official2025/2026 editions")]

end ChGlobal.RegionalWealth
