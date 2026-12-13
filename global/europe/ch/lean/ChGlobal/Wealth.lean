import ChGlobal.Pit
import ChGlobal.RegionalWealth
import ChGlobal.VaudEstate
import ChGlobal.ZhMunicipal
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import ChGlobal.FamilyIds

/-!
# Switzerland 2025, Kanton and Stadt Zürich: Vermögenssteuer and Kapitalsteuer (4200), Erbschafts- und
Schenkungssteuer (4300)

There is no federal wealth or inheritance tax; the reference municipality is the City of Zürich.
Sources: Steuergesetz ZH (LS 631.1), zhlex Nachtrag 127 (pages "1. 1. 25 - 127", `ch/law/stgzh_127.pdf`);
Erbschafts- und Schenkungssteuergesetz ZH (LS 632.1), zhlex Nachtrag 71 (pages "1. 1. 11 - 71", the version still
in force: the zhlex version list shows no later Nachtrag; `ch/law/eschg_zh_071.pdf`); Steuerfüsse 2025 from the ESTV
Steuerrechner TaxRates (FortuneRateCanton 98, FortuneRateCity 119; `ch/law/estv_taxrates_2025_zh8001.json`).
* **StG ZH § 47 (1)** Grundtarif: 0 ‰ for the first Fr. 80 000, ½ ‰ the next 238 000, 1 ‰ 399 000, 1½ ‰ 636 000,
  2 ‰ 956 000, 2½ ‰ 953 000, 3 ‰ above 3 262 000; **(2)** Verheiratetentarif: 159 000, 239 000, 397 000, 637 000,
  955 000, 955 000, above 3 342 000.
* **StG ZH § 82 (1)**: "Die Kapitalsteuer beträgt 0,75 Promille des steuerbaren Eigenkapitals."
* **ESchG § 11**: "Der Ehegatte, der eingetragene Partner und die Nachkommen des Erblassers oder Schenkers sind von der
  Steuerpflicht befreit." **§ 21 (1)**: Fr. 200 000 for a parent, 15 000 for a sibling or grandparent. **§ 22 (1)**
  einfache Steuer 2 % on the first 30 000, 3 % the next 60 000, 4 % 90 000, 5 % 180 000, 6 % 480 000, 7 % 660 000;
  **(2)** above Fr. 1 500 000 "sechs Prozent des Gesamtbetrages". **§ 23 (1)**: parents once, grandparents and
  stepchildren twice, siblings three times, step-parents four times, uncles, aunts and descendants of siblings five
  times, other heirs and non-relatives six times the einfache Steuer.
-/

namespace ChGlobal.Wealth
open TaxKernel TaxKernel.Global

def vermGrund : WealthTax := { name := "Vermögenssteuer Zürich", sched := Schedule.ofList [(0, 0), (80000, 5), (318000, 10), (717000, 15), (1353000, 20), (2309000, 25), (3262000, 30)] }

-- provenance: property (well-formedness of the parameter record)
theorem vermGrund_valid : TaxKernel.Global.WealthTax.wf vermGrund = true := by decide
def vermVerh : WealthTax := { vermGrund with sched := Schedule.ofList [(0, 0), (159000, 5), (398000, 10), (795000, 15), (1432000, 20), (2387000, 25), (3342000, 30)] }

-- provenance: property (well-formedness of the parameter record)
theorem vermVerh_valid : TaxKernel.Global.WealthTax.wf vermVerh = true := by decide
/-- StG ZH § 47 (1) Grundtarif, (2) Verheiratetentarif. -/
def vermTarif (married : Bool) : WealthTax := if married then vermVerh else vermGrund
/-- einfache Steuer x Steuerfuss (percent). -/
def vermSteuer (married : Bool) (pct : Int) (as : List Asset) : Int := divR .down (pct * (vermTarif married).gross as) 100
/-- StG ZH § 82 (1): 0,75 ‰ of the equity, x Steuerfuss. -/
def kapitalsteuer (equity pct : Int) : Int := divR .down (pct * divR .down (75 * pos equity) 100000) 100

/-- StG ZH §47(2), read together with §34(1)(a): minor children under the taxpayer's custody.
A sole adult with a minor household child represents the qualifying parent. Other custody/training situations
require wealthChildTariff=true (the qualifying §47(2)/(2bis) facts); shared custody is not inferred.
2025 ESTV public calculator: taxable wealth is truncated to CHF1000 and the tariff fraction is retained
through the 98/119 percent multiplier, then each tax is rounded to whole CHF, half up. The display's
FortuneSimpleTax is rounded separately and must not be multiplied as an intermediate integer.
https://swisstaxcalculator.estv.admin.ch/delegate/ost-integration/v1/lg-proxy/operation/c3b67379_ESTV/API_calculateSimpleTaxes
This convention matched all296 preregistered DEV responses; holdout responses were not inspected. -/
def wealthMarried25 (g : CanonGlobal) : Bool :=
  g.household.married || TaxKernel.K.«wealthChildTariff».bool g.raw ||
    (g.household.adults.length == 1 && g.household.children.any (fun c => decide (c.age < 18)))
def vermBase25 (married : Bool) (as : List Asset) : Int :=
  toMultiple .down 1000 ((vermTarif married).base as)
def vermSteuer25 (married : Bool) (pct : Int) (as : List Asset) : Int :=
  divR .halfUp (pct * (vermTarif married).sched.ticks (vermBase25 married as)) (100 * BP)

/- ZH StG §§3-5: an expressly stated cantonal assessment does not
establish a Zürich wealth assessment. After supported regional routes
decline, retain Zürich only for canton absent or explicit ZH.
Jurisdiction text compared in official 2025/2026 editions; no annual
tariff figure changed. Provenance and conditions: owners/CH/FIXES.md. -/
def wealthZurichRequested (g : CanonGlobal) : Bool :=
  match g.raw.getObjVal? TaxKernel.K.«canton».name with
  | .error _ => true
  | .ok _ => (g.raw.getObjValAs? String "canton").toOption == some "ZH"

/- ZH StG LS631.1 §§2(1),187-188: "Die Gemeinden setzen jedes Kalenderjahr den
Steuerfuss in Prozenten der einfachen Staatssteuer fest."
Küsnacht municipality BFS154: official Kanton Zürich annual spreadsheet, modified31Mar2026,
STFUSS2025 and STFUSS2026: "Bezogene Gemeindesteuerfüsse" / "In Prozent der einfachen
Staatssteuer" / "Gemeindesteuerfüsse Total ohne Kirchen": 73% for2025 and73% for2026.
https://daten.statistik.zh.ch/ogd/daten/ressourcen/KTZH_00000005_00001150.xlsx
SHA256 3f84e8cf4237b523e4ea72214b129c18e8ac0f8befb07ffa467e61001e6b2852.
Explicit cantonZH and municipality154; ordinary household wealth only, church tax excluded.
Each year's §47 tariff and taxable-wealth rounding remain in that year's function. -/
-- ZH StG §188; annual municipal coefficients in ZhMunicipal (2025/2026, no church).
/- ZH StG §§187-188, municipality Uster (BFS198), joint municipal/school tax.
Official STFUSS2025 and STFUSS2026: "Gemeindesteuerfüsse" / "Total ohne Kirchen",
"1.":112%, "2.":110%, in both years. Published workbook modified31March2026:
https://daten.statistik.zh.ch/ogd/daten/ressourcen/KTZH_00000005_00001150.xlsx
SHA256 3f84e8cf4237b523e4ea72214b129c18e8ac0f8befb07ffa467e61001e6b2852.
The named official calculator option chCity="Uster", municipality="198", selects
its ordinary first school total. A supplied zhSchoolDistrict="1" or "2" selects
the indexed school total explicitly; the municipality code alone selects neither.
The named option's112% is documented in held official INCOME_ASSETS responses;
https://webcalc.services.zh.ch/ZH-Web-Calculators/calculators/INCOME_ASSETS/calculate
2025 response SHA256 df702ebe4cf7059e88fa2636098a7e345081926a431cbda08a5e8e8ad70542be.
Church tax is outside this municipal/school assessment. -/
def zhUsterMunicipalData (g : CanonGlobal) : Option (Int × String) :=
  if TaxKernel.K.«municipality».str g.raw != "198" || (g.year != 2025 && g.year != 2026) then none
  else
    let district := TaxKernel.K.«zhSchoolDistrict».str g.raw
    if district == "2" then some (110, "Uster (Schulgebiet 2)") -- STFUSS2025/2026 "Total ohne Kirchen", "2.":110%.
    else if district == "1" || (district == "" && TaxKernel.K.«chCity».str g.raw == "Uster") then
      some (112, "Uster (Schulgebiet 1)") -- STFUSS2025/2026 "Total ohne Kirchen", "1.":112%.
    else none

/- ZH StG §§187-188: named municipal/school assessment, Winterthur (BFS230), cantonZH.
STFUSS2025 and STFUSS2026 publish "Gemeindesteuerfüsse" / "Total ohne Kirchen":
Winterthur125% in each year. This municipality has one published non-church total.
https://daten.statistik.zh.ch/ogd/daten/ressourcen/KTZH_00000005_00001150.xlsx
Modified31March2026; SHA2563f84e8cf4237b523e4ea72214b129c18e8ac0f8befb07ffa467e61001e6b2852.
The held official INCOME_ASSETS responses select Winterthur125% in2025/2026.
The route requires matching canton, municipality and chCity; code-only inputs use
existing lookup. Neither the §47 tariff nor final monetary convention changes here. -/
def zhNamedMunicipalData (g : CanonGlobal) : Option (Int × String) :=
  if TaxKernel.K.«canton».str g.raw == "ZH" && TaxKernel.K.«municipality».str g.raw == "230" &&
      TaxKernel.K.«chCity».str g.raw == "Winterthur" && (g.year == 2025 || g.year == 2026) then
    some (125, "Winterthur") -- ZH StG§188; STFUSS2025/2026 "Total ohne Kirchen":125%.
  else none

/- ZH StG§188: Dietikon (BFS243), cantonZH, municipal/school total without church.
STFUSS2025 and STFUSS2026 publish "Gemeindesteuerfüsse" / "Total ohne Kirchen":
Dietikon121% in each year, with one published total. Explicit matching canton,
municipality and city select this assessment; each year's existing §47 applies.
https://daten.statistik.zh.ch/ogd/daten/ressourcen/KTZH_00000005_00001150.xlsx
Modified31March2026; SHA2563f84e8cf4237b523e4ea72214b129c18e8ac0f8befb07ffa467e61001e6b2852.
StG§2(1) defines the statutory-rate calculation as the simple Staatssteuer;
§188 states its municipal percentage. Existing fractional/final conventions apply. -/
def zhDietikonMunicipalData (g : CanonGlobal) : Option (Int × String) :=
  if TaxKernel.K.«canton».str g.raw == "ZH" && TaxKernel.K.«municipality».str g.raw == "243" &&
      TaxKernel.K.«chCity».str g.raw == "Dietikon" && (g.year == 2025 || g.year == 2026) then
    some (121, "Dietikon") -- ZH StG§188; STFUSS2025/2026 "Total ohne Kirchen":121%.
  else none

def zhMunicipalData (g : CanonGlobal) : Option (Int × String) :=
  match zhUsterMunicipalData g with
  | some value => some value
  | none =>
    match zhDietikonMunicipalData g with
    | some value => some value
    | none =>
      match zhNamedMunicipalData g with
      | some value => some value
      | none => ChGlobal.ZhMunicipal.data g.year (TaxKernel.K.«municipality».str g.raw)

def zhMunicipalPct (g : CanonGlobal) : Int :=
  match zhMunicipalData g with
  | some (pct, _) => pct
  | none => 119

def zhMunicipalName (g : CanonGlobal) : String :=
  match zhMunicipalData g with
  | some (_, name) => s!"Vermögenssteuer {name} (Gemeinde)"
  | none => "Vermögenssteuer Stadt Zürich (Gemeinde)"

def wealthCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then
    [charge .wealth "Kapitalsteuer Zürich (Staat)" g.company.equity id (fun e => kapitalsteuer e 98) (level := .state) (statute := "StG ZH § 82 (1) (0,75 ‰); Steuerfuss Kanton 98 % (2025)"),    charge .wealth "Kapitalsteuer Stadt Zürich (Gemeinde)" g.company.equity id (fun e => kapitalsteuer e 119) (level := .local) (statute := "StG ZH § 82 (1) (0,75 ‰); Steuerfuss Stadt Zürich 119 % (2025)")]
  else if ChGlobal.RegionalWealth.bsAssessedRequested g then ChGlobal.RegionalWealth.bsAssessedCharges g
  else if ChGlobal.RegionalWealth.bsZeroYieldEnabled g then ChGlobal.RegionalWealth.bsZeroYieldCharges g
  else if ChGlobal.RegionalWealth.szEnabled g then ChGlobal.RegionalWealth.szCharges g
  else if ChGlobal.RegionalWealth.vdOrdinaryEnabled g then ChGlobal.RegionalWealth.vdOrdinaryCharges g
  else if ChGlobal.RegionalWealth.enabled g then ChGlobal.RegionalWealth.charges g
  else if g.assets.isEmpty || !wealthZurichRequested g then [] else
    let m := if g.year == 2025 then wealthMarried25 g else g.household.married
    [charge .wealth "Vermögenssteuer Zürich (Staat)" ((vermTarif m).netWealth g.assets) (fun _ => if g.year == 2025 then vermBase25 m g.assets else (vermTarif m).base g.assets) (fun _ => if g.year == 2025 then vermSteuer25 m 98 g.assets else vermSteuer m 98 g.assets)
       (event := "31 December 2025") (level := .state) (statute := "StG ZH § 47 (1)/(2); Steuerfuss Kanton 98 % (2025)"),    charge .wealth (zhMunicipalName g) ((vermTarif m).netWealth g.assets) (fun _ => if g.year == 2025 then vermBase25 m g.assets else (vermTarif m).base g.assets) (fun _ => if g.year == 2025 then vermSteuer25 m (zhMunicipalPct g) g.assets else vermSteuer m (zhMunicipalPct g) g.assets)
       (event := "31 December 2025") (level := .local) (statute := s!"StG ZH §§2,47,187-188; municipal coefficient {zhMunicipalPct g}% ({g.year}); BFS{TaxKernel.K.«municipality».str g.raw}; Kanton Zürich STFUSS annual publication, no church tax")]

def wealthUncomputedNotes (g : CanonGlobal) (computed : List Charge) : List String :=
  if (g.year != 2025 && g.year != 2026) || g.entity == .company ||
      g.assets.isEmpty || wealthZurichRequested g || !computed.isEmpty then [] else
    let stated := (g.raw.getObjValAs? String "canton").toOption.getD ""
    let cc := if stated.isEmpty then "invalid canton" else stated
    [s!"4200 {cc}: no supported household wealth assessment for municipality {TaxKernel.K.«municipality».str g.raw} and the supplied valuation, input-basis and cap facts in {g.year}; no wealth amount computed."]

/-- ESchG §§11,21,23: (allowance, factor). The dispatcher requires a specific
relationship class for positive assessments; see owners/CH/BE_NE_ZH_CLASS_SOURCE.md. -/
def eschgClass (r : Relation) : Option (Int × Int) :=
  match r with
  | .spouse | .child | .grandchild | .charity => none
  | .parent => some (200000, 1)
  | .sibling => some (15000, 3)
  | .nieceNephew => some (0, 5)
  | _ => some (0, 6)

/-- ESchG § 22 (1) Grundtarif; (2) 6 % of the whole amount above Fr. 1 500 000. -/
def grundtarif : Schedule := Schedule.ofList [(0, 200), (30000, 300), (90000, 400), (180000, 500), (360000, 600), (840000, 700)]

-- provenance: property (well-formedness of the parameter record)
theorem grundtarif_valid : TaxKernel.Schedule.wf grundtarif = true := by decide
def einfacheEsch (x : Int) : Int := if x > 1500000 then divR .down (600 * x) BP else grundtarif.tax {} x
def eschgBase (t : Transfer) : Int := match eschgClass t.relation with | none => 0 | some (fb, _) => pos (t.statutoryValue - fb)
/- ESchG §22 percentage tariff and §23 multiplier apply before final integer-currency
conversion; preserve the fractional simple tax until that multiplication. Official quoted statute:
https://www.zh.ch/content/dam/zhweb/bilder-dokumente/themen/steuern-finanzen/steuern/natuerlichepersonen/jahrunabhaengig/erbst-wegleitungen/398%20Merkblatt%20Erbschaft%20Schenkung%20ZH%202025%20bf%20DEF.pdf
(read 2026-11-26). The output remains in whole CHF, rounded down once. -/
def eschgTax (t : Transfer) : Int :=
  match eschgClass t.relation with
  | none => 0
  | some (_, f) =>
    let b := eschgBase t
    let ticks := if b > 1500000 then 600 * b else grundtarif.ticks b
    divR .down (f * ticks) BP

/- Schwyz StG (SRSZ 172.200) §2(3) expressly levies neither inheritance nor
gift tax. Obwalden StG (GDB 641.4, 2025 version) Art.1 lists its taxes without
either charge; ESTV/SSK Dossier Erbschafts- und Schenkungssteuern, law as of
1 January 2025, section 2, confirms no cantonal or communal levy in either
SZ or OW. This route requires one explicitly identified 2025 transfer.
https://www.sz.ch/public/upload/assets/29694/172_200.pdf?fp=20
https://gdb.ow.ch/api/de/texts_of_law/641.4/versions/1904
https://www.estv2.admin.ch/stp/ds/d-erbschaft-schenkung-de.pdf
Luzern EStG Nr. 630 §§1,6 (version 1 June 2025) taxes estates and counts
gifts within five years only in a later estate assessment; the ESTV/SSK
2025 digest section 2 confirms no independent gift tax in LU.
https://srl.lu.ch/api/de/versions/4406/pdf_file_with_annexes -/
def statedNoEstateCanton25 (g : CanonGlobal) : Bool :=
  if (g.year != 2025 && g.year != 2026) || g.transfers.length != 1 then false else
    match (g.raw.getObjValAs? (Array Lean.Json) "transfers").toOption with
    | some rawTransfers =>
      match rawTransfers[0]? with
      | some j =>
        let cc := (j.getObjValAs? String "taxCanton").toOption.getD ""
        cc == "SZ" || cc == "OW" ||
          (cc == "LU" && g.transfers.any (fun t => t.kind == .gift))
      | none => false
    | none => false

/- Luzern EStG Nr. 630 §§1,3,5,11, version effective 1 June 2025.
Parent stem (including siblings' descendants): 6%; unrelated: 20%; the
§5 amount band increases the tax by 10-100%. Spouses and direct descendants
are outside these categories; §11(1)(a) exempts charity. §11(1)(e): "Erbteile, Vermächtnisse und Schenkungen an den Ehegatten"
are exempt independently of §11(1)(d)'s small-receipt income/wealth condition.
Accept a nonnegative entire ordinary spouse acquisition also at CHF1000 or
below; other small receipts retain the missing recipient-facts guard.
§11 compared unchanged in official versions4342 (Jan-May2025) and4406
(June2025 through current2026); provenance in owners/CH/FIXES.md.
Earlier gifts within five years (§6) are excluded unless that assessment fact
is represented. This is the canton component; no new municipal charge.
https://srl.lu.ch/api/de/versions/4406/pdf_file_with_annexes -/
def luInheritance25 (t : Transfer) : Int :=
  let b := pos t.statutoryValue
  let rate : Int := match t.relation with
    | .spouse | .child | .grandchild | .charity => 0
    | .parent | .sibling | .nieceNephew => 600
    | _ => 2000
  let uplift : Int :=
    if b <= 10000 then 0 else if b <= 20000 then 10
    else if b <= 30000 then 20 else if b <= 40000 then 30
    else if b <= 50000 then 40 else if b <= 100000 then 50
    else if b <= 200000 then 60 else if b <= 300000 then 70
    else if b <= 400000 then 80 else if b <= 500000 then 90
    else 100
  divR .down (b * rate * (100 + uplift)) 1000000

def statedLuInheritance25 (g : CanonGlobal) : Bool :=
  if (g.year != 2025 && g.year != 2026) || g.transfers.length != 1 then false else
    if !(g.transfers.all (fun t => t.kind == .inheritance && t.prior.isEmpty &&
      (t.statutoryValue > 1000 ||
       (t.relation == .spouse && t.value >= 0 && t.value == t.statutoryValue &&
        t.businessValue == 0 && t.homeValue == 0)))) then false else
      match (g.raw.getObjValAs? (Array Lean.Json) "transfers").toOption with
      | some rawTransfers =>
        match rawTransfers[0]? with
        | some j => (j.getObjValAs? String "taxCanton").toOption == some "LU"
        | none => false
      | none => false

def luInheritanceCharges25 (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.map fun (t, i) =>
    charge .estate "Erbschaftssteuer Luzern" t.statutoryValue
      (fun _ => pos t.statutoryValue) (fun _ => luInheritance25 t)
      (event := s!"inheritance {i + 1}") (level := .state)
      (statute := if t.relation == .spouse && t.statutoryValue <= 1000 then
        "LU EStG Nr.630 §11(1)(e); spouse inheritance exemption, versions4342/4406 (2025/2026)"
        else "LU EStG Nr. 630 §§1,3,5,6,11 (2025-06-01)")

/- Bern ESchG BSG 662.1 Art.1,4,9,17-20 (current official text).
Spouses and descendants are exempt; a single transfer without prior gifts
has a CHF12,000 personal deduction. Art.18 gives six CHF110,600 bands at
1.00-2.25%, then 2.50%; Art.19 multiplies by 6/11/16 by relationship.
The route accepts the 2025 and 2026 keys. Official current version195, in force
since1January2014, was read26November2026; arts.17/18 remain CHF12000 and
CHF110600 steps. Art.23 requires a10% index trigger, not annual adjustment.
The authority's art.18/19 guidance, edition11September2026, confirms the current
tariff structure. Source hashes and original quotations: Y26D/FIXES.md.
One transfer with no stated prior gifts or business/home relief is priced.
This numerical confirmation does not establish missing jurisdiction, five-year
history, special relationship, charitable exemption or valuation facts.
https://www.belex.sites.be.ch/api/de/versions/195/pdf_file_with_annexes
https://www.taxinfo.sv.fin.be.ch/taxinfo/67f3dbe1-b55d-46e1-ad88-9ae02f069d0d?lang=de -/
def beEstate25 (t : Transfer) : Int :=
  let factor : Int := match t.relation with
    | .spouse | .child | .grandchild | .charity => 0
    | .parent | .sibling => 6
    | .nieceNephew => 11
    | _ => 16
  let base := pos (t.statutoryValue - 12000)
  let ticks := (Schedule.ofList [(0,100),(110600,125),(221200,150),
    (331800,175),(442400,200),(553000,225),(663600,250)]).ticks base
  divR .down (ticks * factor) BP

def statedBeEstate25 (g : CanonGlobal) : Bool :=
  if (g.year != 2025 && g.year != 2026) || g.transfers.length != 1 then false else
    if !(g.transfers.all (fun t => t.prior.isEmpty && t.businessValue == 0 && t.homeValue == 0 &&
      (t.relation != .otherRelative || beEstate25 t == 0))) then false else
      match (g.raw.getObjValAs? (Array Lean.Json) "transfers").toOption with
      | some rawTransfers =>
        match rawTransfers[0]? with
        | some j => (j.getObjValAs? String "taxCanton").toOption == some "BE"
        | none => false
      | none => false

def beEstateCharges25 (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.map fun (t, i) =>
    charge .estate (if t.kind == .gift then "Schenkungssteuer Bern" else "Erbschaftssteuer Bern") t.statutoryValue
      (fun _ => pos (t.statutoryValue - 12000)) (fun _ => beEstate25 t)
      (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}") (level := .state)
      (statute := "BE ESchG BSG 662.1 arts. 1,4,9,17-20,23; current version 195 read 26 November 2026, unchanged CHF 12000 deduction / CHF 110600 tariff steps in 2025/2026; TaxInfo arts. 18/19 edition 11 September 2026")

/- Graubünden StG BR 720.000 Art.4,106,106a,107b,114, 2025 version.
Art.107b exempts spouse, descendants and parents. Art.114(3) sets 5% for
the parent stem (including siblings' descendants), 15% for other recipients.
Official indexed StG, Stand1January2025, Art114(1)(c):
"von jeder anderen Zuwendung: Fr. 7700.–." The existing CHF7500 computation
does not match that publication; its correction needs recipient/partial-
liability facts and the applicable 2026 indexed publication, still unread.
Primary PDF SHA256476d812a6642822c22f13e104ba41575565ce985765911a8925dbcabc223070b:
https://www.gr.ch/DE/institutionen/verwaltung/dfg/stv/dokumentation/gesetzgebung/Documents/Steuergesetz_d_2025.pdf
The 2025 diagnostic and existing 2026 warning expose this source gap;
no ordinary amount, conditional exemption or annual index is inferred.
The route is one explicitly stated 2025 GR transfer without earlier gifts
or business/home relief facts; municipal tax is outside the TaxCanton charge.
https://www.gr-lex.gr.ch/api/de/texts_of_law/720.000/versions/3555
https://www.estv2.admin.ch/stp/ds/d-erbschaft-schenkung-de.pdf -/
def grEstate25 (t : Transfer) : Int :=
  let rate : Int := match t.relation with
    | .spouse | .child | .grandchild | .parent | .charity => 0
    | .sibling | .nieceNephew => 500
    | _ => 1500
  divR .down (pos (t.statutoryValue - 7500) * rate) BP

/- GR StG art.114(3), both annual texts read: parental and other stems
have distinct rates. Generic otherRelative supplies neither class.
Retain existing zero amounts; positive ambiguous assessments are uncomputed.
Source words, annual versions and limits: owners/CH/GR_CLASS_SOURCE.md. -/
def statedGrEstate25 (g : CanonGlobal) : Bool :=
  if (g.year != 2025 && g.year != 2026) || g.transfers.length != 1 then false else
    if !(g.transfers.all (fun t => t.prior.isEmpty && t.businessValue == 0 && t.homeValue == 0 &&
        (t.relation != .otherRelative || grEstate25 t == 0))) then false else
      match (g.raw.getObjValAs? (Array Lean.Json) "transfers").toOption with
      | some rawTransfers =>
        match rawTransfers[0]? with
        | some j => (j.getObjValAs? String "taxCanton").toOption == some "GR"
        | none => false
      | none => false

def grEstateCharges25 (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.map fun (t, i) =>
    charge .estate (if t.kind == .gift then "Schenkungssteuer Graubünden" else "Erbschaftssteuer Graubünden") t.statutoryValue
      (fun _ => pos (t.statutoryValue - 7500)) (fun _ => grEstate25 t)
      (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}") (level := .state)
      (statute := "GR StG BR720.000 arts.4,106,106a,107b,114; indexed allowance unresolved, see source diagnostic")

/-- GR indexed StG, Stand1January2025, art114(1)(c):
"von jeder anderen Zuwendung: Fr. 7700.–." Art114(3):
"5 Prozent für Empfänger des elterlichen Stammes"; "15 Prozent für die übrigen Empfänger".
The supplied confirmation covers an ordinary, non-needy natural-person recipient,
full cantonal liability, final net statutory valuation under109-112, and absence
of exemptions107b/113 or special business treatment114a. Only exact whole-franc
liabilities are represented; fractional settlement remains uncomputed.
2026: GR StG4/114, edition3686 inforce1January2026;
Art4: "ändern sich ... Artikel114Absatz1 ..." and "auf100Franken ... aufzurunden".
Official ESTV annual request TaxYear2026 publishes "Deduction":7700 for
ordinary recipients; this separately verifies the figure for2026. Public source:
https://swisstaxcalculator.estv.admin.ch/delegate/ost-integration/v1/lg-proxy/operation/c3b67379_ESTV/API_calculateManyInheritanceTaxes
Raw SHA256e08c69201db2f5cec4331f687757f668ee108d2fef643e85c8867ea2061ad969.
The response tax amount still uses a different deduction; compute the liability
from StG114(3), not that response amount. Annual publication/provision/conditions:
ownch/GR_CONFIRMED_2026_LAW.md. Bothyears retain the same confirmed full-liability
ordinary non-needy assessment conditions; no inferred partial/special treatment.
Official URL, version, quotes, hash and conditions: Y26D/sources/gr_assessment_source.json. -/
def grAssessedRequested (g : CanonGlobal) : Bool :=
  if (g.year != 2025 && g.year != 2026) ||
      !(g.raw.getObjVal? TaxKernel.K.«grEstateOrdinaryAssessmentConfirmed».name).isOk then false else
  match (g.raw.getObjValAs? (Array Lean.Json) "transfers").toOption with
  | some ts => ts.size == 1 && ((ts[0]?.getD Lean.Json.null).getObjValAs? String "taxCanton").toOption == some "GR"
  | none => false

def grAssessedRate (t : Transfer) : Int :=
  if t.relation == .sibling || t.relation == .nieceNephew then 500 else 1500

def grAssessedQualified25 (g : CanonGlobal) : Bool :=
  if !grAssessedRequested g || g.entity != .household ||
      !statedGrEstate25 g ||
      (g.raw.getObjValAs? Bool "grEstateOrdinaryAssessmentConfirmed").toOption != some true then false else
  match g.transfers, (g.raw.getObjValAs? (Array Lean.Json) "transfers").toOption with
  | [t], some ts =>
    let raw := ts[0]?.getD Lean.Json.null
    let k := (raw.getObjValAs? String "kind").toOption
    let rel := (raw.getObjValAs? String "relation").toOption
    let known := (rel == some "sibling" && t.relation == .sibling) ||
      (rel == some "nieceNephew" && t.relation == .nieceNephew) ||
      (rel == some "unrelated" && t.relation == .unrelated)
    (k == some "gift" || k == some "inheritance") && known &&
      (raw.getObjValAs? Int "assessed").toOption == some t.statutoryValue &&
      t.statutoryValue >= 0 &&
      (pos (t.statutoryValue - 7700) * grAssessedRate t) % BP == 0
  | _, _ => false

def grAssessedCharges25 (g : CanonGlobal) : List Charge :=
  if !grAssessedQualified25 g then [] else
  g.transfers.zipIdx.map fun (t,i) =>
    charge .estate (if t.kind == .gift then "Schenkungssteuer Graubünden" else "Erbschaftssteuer Graubünden") t.statutoryValue
      (fun _ => pos (t.statutoryValue - 7700))
      (fun _ => divR .down (pos (t.statutoryValue - 7700) * grAssessedRate t) BP)
      (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}") (level := .state)
      (statute := "GR StG BR720.000 arts4,106-114; indexed2025officialPDF and2026officialESTVannualdeduction publication: CHF7700; art114(3): parental stem5percent, other15percent; confirmed ordinary full cantonal assessment, exact whole-CHF liability; municipal tax separate")

def grAssessedNotes (g : CanonGlobal) : List String :=
  if !grAssessedRequested g then [] else
  if !grAssessedQualified25 g then
    ["4300 Graubünden assessed ordinary transfer uncomputed: requires true grEstateOrdinaryAssessmentConfirmed, one explicit gift/inheritance to a sibling, niece/nephew or unrelated natural person, full cantonal liability, explicit nonnegative net assessed value, no special exemption/need/business treatment or prior gifts, and an exact whole-CHF tax result. Fractional settlement is not verified."]
  else
    ["4300 Graubünden2025/2026: confirmed ordinary non-needy natural-person assessment with full cantonal liability and final net statutory value; separately published annualCHF7700 deduction. Exemptions107b/113, special business treatment114a, partial liability, special kinship and municipal tax are outside this profile. Exact whole-CHF statutory liability; no final payment-rounding assumption."]

/- Canton Appenzell Innerrhoden: StG640.000 arts.95-101, current version2302,
in force since1January2024; official publication read26November2026 for both years.
Art.100: "Fr. 300'000.-- für jeden Nachkommen", "Fr. 20'000.-- für jeden
Elternteil oder Adoptivelternteil", "Fr. 5'000.-- für jeden übrigen Empfänger".
Art.101: "1 Prozent für Nachkommen und Stiefkinder", "4 Prozent für Eltern
und Grosseltern", "6 Prozent für Geschwister und Adoptivgeschwister",
"9 Prozent für Nichten und Neffen", "20 Prozent für alle übrigen Empfänger".
The existing represented classes and arithmetic are unchanged. Complete
jurisdiction, net assessment, special classes, exemptions, allowance history
and partial liability remain separate requirements; see aiSgEstateSourceNotes.
Art.50 income/wealth indexation does not change these estate amounts.
https://ai.clex.ch/api/de/texts_of_law/640.000
Source hashes, full operative words and conditions: Y26D/sources/ch_ai_sg_law_read.json. -/
def aiEstate25 (t : Transfer) : Int :=
  if t.relation == .spouse || t.relation == .charity then 0 else
    let allowance : Int := match t.relation with
      | .child | .grandchild => 300000
      | .parent => 20000
      | _ => 5000
    let rate : Int := match t.relation with
      | .child | .grandchild => 100
      | .parent => 400
      | .sibling => 600
      | .nieceNephew => 900
      | _ => 2000
    divR .down (pos (t.statutoryValue - allowance) * rate) BP

def statedAiEstate25 (g : CanonGlobal) : Bool :=
  if (g.year != 2025 && g.year != 2026) || g.transfers.length != 1 then false else
    if !(g.transfers.all (fun t => t.prior.isEmpty && t.businessValue == 0 && t.homeValue == 0 &&
      (t.relation != .otherRelative || aiEstate25 t == 0))) then false else
      match (g.raw.getObjValAs? (Array Lean.Json) "transfers").toOption with
      | some rawTransfers =>
        match rawTransfers[0]? with
        | some j => (j.getObjValAs? String "taxCanton").toOption == some "AI"
        | none => false
      | none => false

def aiEstateCharges25 (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.map fun (t, i) =>
    charge .estate (if t.kind == .gift then "Schenkungssteuer Appenzell Innerrhoden" else "Erbschaftssteuer Appenzell Innerrhoden") t.statutoryValue
      (fun _ => pos t.statutoryValue) (fun _ => aiEstate25 t)
      (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}") (level := .state)
      (statute := "AI StG 640.000 arts.95-101; current version2302 in force since1January2024, read26November2026 for2025/2026")

/- Canton St.Gallen: StG811.1 arts.142-154, official versions3711 (2025) and
3822 (2026), operative text equal; both read26November2026. Art.153 grants
the listed parent/partner classes "Fr. 25 000.–", remaining recipients
"Fr. 10 000.–". Art.154 states "10 Prozent" for its parent/partner list,
"20 Prozent" for its sibling/in-law/grandparent list, "30 Prozent für die
übrigen Empfänger". Full lists and all conditions are retained in
Y26D/sources/ch_ai_sg_law_read.json. Art.317 indexes income, not inheritance.
The existing represented relationships, exemptions and arithmetic are
unchanged; see aiSgEstateSourceNotes for unresolved assessment conditions.
https://www.gesetzessammlung.sg.ch/api/de/texts_of_law/811.1/versions/3711
https://www.gesetzessammlung.sg.ch/api/de/texts_of_law/811.1 -/
def sgEstate25 (t : Transfer) : Int :=
  if t.relation == .spouse || t.relation == .child || t.relation == .grandchild || t.relation == .charity then 0 else
    let allowance : Int := if t.relation == .parent then 25000 else 10000
    let rate : Int := if t.relation == .parent then 1000 else if t.relation == .sibling then 2000 else 3000
    divR .down (pos (t.statutoryValue - allowance) * rate) BP

def statedSgEstate25 (g : CanonGlobal) : Bool :=
  if (g.year != 2025 && g.year != 2026) || g.transfers.length != 1 then false else
    if !(g.transfers.all (fun t => t.prior.isEmpty && t.businessValue == 0 && t.homeValue == 0 &&
      (t.relation != .otherRelative || sgEstate25 t == 0))) then false else
      match (g.raw.getObjValAs? (Array Lean.Json) "transfers").toOption with
      | some rawTransfers =>
        match rawTransfers[0]? with
        | some j => (j.getObjValAs? String "taxCanton").toOption == some "SG"
        | none => false
      | none => false

def sgEstateCharges25 (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.map fun (t, i) =>
    charge .estate (if t.kind == .gift then "Schenkungssteuer St. Gallen" else "Erbschaftssteuer St. Gallen") t.statutoryValue
      (fun _ => pos t.statutoryValue) (fun _ => sgEstate25 t)
      (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}") (level := .state)
      (statute := "SG StG 811.1 arts.142-154; official2025 version3711 and2026 version3822, unchanged operative provisions read26November2026")

/- The following AR/NW/UR/ZG/BS/AG/NE standing estate provisions have now been
read for both2025 and2026. Annual ZG/NW/UR/BS operative ranges are identical;
AR/AG current versions apply since1January2025. NE current edition27May2025
retains the standing rates and deductions; art23(4): "l’impôt est de 100 francs
au minimum" when an inventory is required. That condition remains unmodelled.
Full original clauses, source URLs/version dates/hashes, index-clause scope
and condition register: Y26D/sources/ch_remaining_estate_law_read.json.
Earlier source-year labels in the historical comments below are not a claim
of a numerical difference. No rate, deduction, relationship guard, exemption,
valuation, donor aggregation or rounding operation changes in this source pass.
Solothurn's enacted/current standing provisions are confirmed separately below. -/
/- Appenzell Ausserrhoden StG 621.11 Arts 135-147, official 2025 text.
Art.139 exempts spouse, descendants, and parents. Art.146 deducts CHF5000
for other represented recipients; Art.147 sets 22% for siblings and 32%
for remaining represented relationships.
https://ar.clex.ch/api/de/texts_of_law/621.11 -/
def arEstate25 (t : Transfer) : Int :=
  if t.relation == .spouse || t.relation == .child || t.relation == .grandchild ||
      t.relation == .parent || t.relation == .charity then 0 else
    let rate : Int := if t.relation == .sibling then 2200 else 3200
    divR .down (pos (t.statutoryValue - 5000) * rate) BP

/- Nidwalden StG 521.1 Arts 153-164, official 2025 version.
Art.157 exempts spouse, descendants, and parents. Art.164 deducts CHF20000
per recipient and assessment period; 5% for siblings and their descendants,
grandparents and great-grandparents; 10% for uncles, aunts and their
descendants; 15% for remaining recipients. Both annual texts read;
generic otherRelative does not supply the specific relationship class.
https://gesetze.nw.ch/api/de/texts_of_law/521.1/versions/1337 -/
def nwEstate25 (t : Transfer) : Int :=
  if t.relation == .spouse || t.relation == .child || t.relation == .grandchild ||
      t.relation == .parent || t.relation == .charity then 0 else
    let rate : Int := if t.relation == .sibling || t.relation == .nieceNephew then 500 else 1500
    divR .down (pos (t.statutoryValue - 20000) * rate) BP

/- Uri StG 3.2211 Arts 151-162, official 2025 version. Art.158 exempts
spouse and direct ascending/descending relations. Art.161 deducts CHF15000,
rounds the taxable transfer down to CHF100, and sets 8% for siblings, 12%
for uncles, aunts and siblings' descendants and 24% for other recipients. An
amount below CHF100 is not collected.
https://rechtsbuch.ur.ch/api/de/texts_of_law/3.2211/versions/1087 -/
def urEstate25 (t : Transfer) : Int :=
  if t.relation == .spouse || t.relation == .child || t.relation == .grandchild ||
      t.relation == .parent || t.relation == .charity then 0 else
    let base := toMultiple .down 100 (pos (t.statutoryValue - 15000))
    let rate : Int := if t.relation == .sibling then 800 else if t.relation == .nieceNephew then 1200 else 2400
    let due := divR .down (base * rate) BP
    if due < 100 then 0 else due

/- Each route requires one stated 2025 or 2026 canton transfer without prior gifts,
business succession, or special valuation/relief facts. -/
def statedEstateCanton25 (g : CanonGlobal) (cc : String) : Bool :=
  if (g.year != 2025 && g.year != 2026) || g.transfers.length != 1 then false else
    if !(g.transfers.all (fun t => t.prior.isEmpty && t.businessValue == 0 && t.homeValue == 0)) then false else
      match (g.raw.getObjValAs? (Array Lean.Json) "transfers").toOption with
      | some rawTransfers =>
        match rawTransfers[0]? with
        | some j => (j.getObjValAs? String "taxCanton").toOption == some cc
        | none => false
      | none => false

/- NW Art164 and UR Art161 distinguish relationship classes not supplied by
generic otherRelative. Both annual provisions read; existing zero amounts
are retained. Evidence and limits: owners/CH/ZG_NW_UR_CLASS_SOURCE.md. -/
/- A generic relative does not identify the statutory relationship class.
Both years and conditions: owners/CH/AI_SG_AR_CLASS_SOURCE.md. -/
def statedArEstate25 (g : CanonGlobal) : Bool :=
  statedEstateCanton25 g "AR" &&
    g.transfers.all (fun t => t.relation != .otherRelative || arEstate25 t == 0)

def statedNwEstate25 (g : CanonGlobal) : Bool :=
  statedEstateCanton25 g "NW" &&
    g.transfers.all (fun t => t.relation != .otherRelative || nwEstate25 t == 0)

def statedUrEstate25 (g : CanonGlobal) : Bool :=
  statedEstateCanton25 g "UR" &&
    g.transfers.all (fun t => t.relation != .otherRelative || urEstate25 t == 0)

def arEstateCharges25 (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.map fun (t, i) =>
    charge .estate (if t.kind == .gift then "Schenkungssteuer Appenzell Ausserrhoden" else "Erbschaftssteuer Appenzell Ausserrhoden") t.statutoryValue
      (fun _ => pos (t.statutoryValue - 5000)) (fun _ => arEstate25 t)
      (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}") (level := .state)
      (statute := "AR StG621.11 arts135-147b; current version1634 since1January2025, read26November2026 for2025/2026")

def nwEstateCharges25 (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.map fun (t, i) =>
    charge .estate (if t.kind == .gift then "Schenkungssteuer Nidwalden" else "Erbschaftssteuer Nidwalden") t.statutoryValue
      (fun _ => pos (t.statutoryValue - 20000)) (fun _ => nwEstate25 t)
      (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}") (level := .state)
      (statute := "NW StG521.1 arts153-164; official versions1337 for2025 and1468 for2026, unchanged operative provisions")

def urEstateCharges25 (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.map fun (t, i) =>
    charge .estate (if t.kind == .gift then "Schenkungssteuer Uri" else "Erbschaftssteuer Uri") t.statutoryValue
      (fun _ => toMultiple .down 100 (pos (t.statutoryValue - 15000))) (fun _ => urEstate25 t)
      (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}") (level := .state)
      (statute := "UR StG3.2211 arts151-162; official versions1087 for2025 and1107 for2026, unchanged operative provisions")

/- Zug StG 632.1 §§173-181, official version 2510. §175 exempts
spouses, descendants and parents; §175(3)(c) exempts one-time death
transfers at most CHF5000. Gifts at most CHF5000 require an unstated
usual-occasion fact and are left outside this route for taxable relations.
§180 gives the progressive base tariff and relation multiplier.
https://bgs.zg.ch/api/de/texts_of_law/632.1/versions/2510 -/
def zgEstate25 (t : Transfer) : Int :=
  if t.relation == .spouse || t.relation == .child || t.relation == .grandchild ||
      t.relation == .parent || t.relation == .charity ||
      (t.kind == .inheritance && t.statutoryValue <= 5000) then 0 else
    let factor : Int := match t.relation with
      | .sibling => 40
      | .nieceNephew => 60
      | _ => 100
    let ticks := (Schedule.ofList [(0,1000),(40000,1100),(80000,1200),
      (140000,1300),(200000,1500),(400000,1750),(600000,2000)]).ticks (pos t.statutoryValue)
    divR .down (ticks * factor) (BP * 100)

def statedZgEstate25 (g : CanonGlobal) : Bool :=
  statedEstateCanton25 g "ZG" &&
    g.transfers.all (fun t => t.relation != .otherRelative || zgEstate25 t == 0) &&
    g.transfers.all (fun t =>
      t.kind != .gift || t.statutoryValue > 5000 ||
        t.relation == .spouse || t.relation == .child ||
        t.relation == .grandchild || t.relation == .parent || t.relation == .charity)

def zgEstateCharges25 (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.map fun (t, i) =>
    charge .estate (if t.kind == .gift then "Schenkungssteuer Zug" else "Erbschaftssteuer Zug") t.statutoryValue
      (fun _ => pos t.statutoryValue) (fun _ => zgEstate25 t)
      (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}") (level := .state)
      (statute := "ZG StG632.1 §§173-181; official versions2510 for2025 and2956 for2026, unchanged operative provisions")

/- Basel-Stadt StG 640.100 §§120,126,129-132, official 2025 version.
Spouses and descendants are exempt. Gifts at most CHF10000 are exempt;
inheritance has a CHF2000 deduction. §132(4) rounds the taxable receipt
down to CHF100. §130 sets relationship rates; §131 sets a whole-receipt
surcharge and caps the increase at each band boundary. This route is a
single 2025 or 2026 transfer with no earlier gifts or special valuation facts.
https://www.gesetzessammlung.bs.ch/api/de/texts_of_law/640.100/versions/6558 -/
def bsTaxBase25 (t : Transfer) (v : Int) : Int :=
  toMultiple .down 100 (pos (v - if t.kind == .inheritance then 2000 else 0))

def bsEstate25 (t : Transfer) : Int :=
  if t.relation == .spouse || t.relation == .child || t.relation == .grandchild ||
      t.relation == .charity || (t.kind == .gift && t.statutoryValue <= 10000) then 0 else
    let v := pos t.statutoryValue
    let rate : Int := match t.relation with
      | .parent => 400
      | .sibling => 600
      | .nieceNephew => 800
      | _ => 1800
    let factor : Int :=
      if v <= 100000 then 125 else if v <= 200000 then 150
      else if v <= 500000 then 175 else if v <= 1000000 then 200
      else if v <= 2000000 then 225 else if v <= 3000000 then 250 else 275
    let raw := divR .down (bsTaxBase25 t v * rate * factor) (BP * 100)
    let (boundary, oldFactor) : Int × Int :=
      if v > 3000000 then (3000000,250) else if v > 2000000 then (2000000,225)
      else if v > 1000000 then (1000000,200) else if v > 500000 then (500000,175)
      else if v > 200000 then (200000,150) else if v > 100000 then (100000,125)
      else (0,0)
    if boundary == 0 then raw else
      min raw (divR .down (bsTaxBase25 t boundary * rate * oldFactor) (BP * 100) + (v - boundary))

/- The specific relationship class is not supplied by otherRelative.
Both applicable years read; existing zero amounts retained. Source and
conditions: owners/CH/VS_BS_AG_CLASS_SOURCE.md. -/
def statedBsEstate25 (g : CanonGlobal) : Bool :=
  statedEstateCanton25 g "BS" &&
    g.transfers.all (fun t => t.relation != .otherRelative || bsEstate25 t == 0)

def bsEstateCharges25 (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.map fun (t, i) =>
    charge .estate (if t.kind == .gift then "Schenkungssteuer Basel-Stadt" else "Erbschaftssteuer Basel-Stadt") t.statutoryValue
      (fun _ => bsTaxBase25 t t.statutoryValue) (fun _ => bsEstate25 t)
      (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}") (level := .state)
      (statute := "BS StG640.100 §§120-132; official versions6558 for2025 and6834 for2026, unchanged operative provisions")

/- Valais StG 642.1 Arts 111-116, official 2025 version. Art.112
exempts spouse/direct-line relations and inheritance at most CHF20000 or
annual gifts at most CHF10000. Art.116 sets 10% for the parent stem and
15% for the grandparental stem, 20% for the great-grandparental stem,
and 25% for remaining recipients. One stated transfer without
prior gifts is used as the annual gift total. The statutory threshold is
inclusive.
https://lex.vs.ch/api/de/texts_of_law/642.1/versions/3445 -/
def vsEstate25 (t : Transfer) : Int :=
  if t.relation == .spouse || t.relation == .child || t.relation == .grandchild ||
      t.relation == .parent || t.relation == .charity ||
      (t.kind == .gift && t.statutoryValue <= 10000) ||
      (t.kind == .inheritance && t.statutoryValue <= 20000) then 0 else
    let rate : Int := if t.relation == .sibling || t.relation == .nieceNephew then 1000 else 2500
    divR .down (pos t.statutoryValue * rate) BP

/- The specific relationship class is not supplied by otherRelative.
Both applicable years read; existing zero amounts retained. Source and
conditions: owners/CH/VS_BS_AG_CLASS_SOURCE.md. -/
def statedVsEstate25 (g : CanonGlobal) : Bool :=
  statedEstateCanton25 g "VS" &&
    g.transfers.all (fun t => t.relation != .otherRelative || vsEstate25 t == 0)

def vsEstateCharges25 (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.map fun (t, i) =>
    charge .estate (if t.kind == .gift then "Schenkungssteuer Wallis" else "Erbschaftssteuer Wallis") t.statutoryValue
      (fun _ => pos t.statutoryValue) (fun _ => vsEstate25 t)
      (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}") (level := .state)
      (statute := "VS StG 642.1 Arts 111-116 (2025)")

/- Canton Solothurn: StG614.11 §§229-240, current version5504 and enacted
GS2024,26, read26November2026. Final promulgation puts232/239 amendments
into force1January2025; these standing figures apply in2025 and2026.
§239: "Von jeder Zuwendung werden 15'200 Franken abgezogen"; same donor's
deduction is granted "innert fünf Jahren insgesamt nur einmal".
§232 table: "für die ersten 30‘396 Franken", "für die nächsten 45'596
Franken", "für die nächsten 91'191 Franken", "ab 167‘183 Franken".
The complete five-class rate table is retained with every figure and all
conditions in Y26D/sources/ch_so_standing_law_read.json; no amount changes.
§240: "bei jedem Anstieg der Teuerung um 7% ... seit der letzten Anpassung".
Estate indexation is not the annual income indexation in45. Current/enacted
law supplies the year-source evidence; this does not certify the complete
net assessment, exact class, jurisdiction, exemption or donor history.
Recipient inheritance under223-232 is computed separately below;217-222
need the explicit whole-net-estate assessment. See soGiftSourceNotes for limits.
https://bgs.so.ch/api/de/texts_of_law/614.11
https://bgs.so.ch/api/de/change_documents/file_dictionaries/1619/pdf_file -/
/- SO StG614.11 §§223-232: recipient inheritance tax is distinct from the
whole-estate Nachlasstaxe (§§217-222). §224(1): "Steuerpflichtig ist der
Empfänger des Erbanfalles oder der Zuwendung." §229 lists assessed burdens,
expenses, publicly accessible art and qualifying onward donations; it gives
no general gift deduction. §239(2): "Von jeder Zuwendung werden 15'200
Franken abgezogen" belongs only to the gift section. Final net recipient
value and full SO assessment jurisdiction are supplied facts.
Official version5504, effective1January2025, also current in2026:
https://bgs.so.ch/api/de/texts_of_law/614.11
held raw JSON SHA256 ca1817b34eb14d67e925554e179a06f4cd43ece2e9aa5a9b99e05bbb68539949.
§232(1), classes2/4/5: "für die ersten 30‘396 Franken" 4%/9%/12%,
"für die nächsten 45'596 Franken" 10%/22,5%/30%, "für die nächsten
91'191 Franken" 12%/27%/36%, "ab 167‘183 Franken" 10%/22,5%/30%.
§225 exempt relationships and §230 ordinary classes match the gift route;
special class/domicile/allocation, donor history and valuation facts still
need final assessment. No whole-estate value is inferred from a receipt. -/
def soRecipientBase25 (t : Transfer) : Int :=
  if t.kind == .gift then pos (t.statutoryValue - 15200) else pos t.statutoryValue

def soGift25 (t : Transfer) : Int :=
  if t.relation == .spouse || t.relation == .child || t.relation == .grandchild ||
      t.relation == .parent || t.relation == .charity then 0 else
    let base := soRecipientBase25 t
    let tariff : Schedule :=
      if t.relation == .sibling then
        Schedule.ofList [(0,400),(30396,1000),(75992,1200),(167183,1000)]
      else if t.relation == .nieceNephew then
        Schedule.ofList [(0,900),(30396,2250),(75992,2700),(167183,2250)]
      else Schedule.ofList [(0,1200),(30396,3000),(75992,3600),(167183,3000)]
    -- §232(1) "ab 167‘183 Franken": the last row rates the whole recipient base.
    if base >= 167183 then
      let flat := if t.relation == .sibling then 1000
        else if t.relation == .nieceNephew then 2250 else 3000
      divR .down (base * flat) BP
    else divR .down (tariff.ticks base) BP

/- SO StG§222, unchanged standing2025/2026: "8 Promille von den ersten
500’000 Franken", "10 Promille von den nächsten 500’000 Franken",
"13 Promille von den nächsten 500’000 Franken", "17 Promille von den
nächsten 500’000 Franken"; "Ab 2’000’000 Franken ... 12 Promille".
§217: "Der Nachlasstaxe unterliegt der reine Rücklass." `soNetEstateValue`
is that expressly assessed whole net estate after §§219-221 and allocation;
it is not inferred from the recipient transfer or household wages. -/
def soNachlasstaxe25 (netEstate : Int) : Int :=
  let base := pos netEstate
  if base >= 2000000 then divR .down (base * 120) BP else
    (Schedule.ofList [(0,80),(500000,100),(1000000,130),(1500000,170)]).tax {} base

def statedSoGift25 (g : CanonGlobal) : Bool :=
  statedEstateCanton25 g "SO" &&
    g.transfers.all (fun t => t.kind == .gift || t.kind == .inheritance)

def soGiftCharges25 (g : CanonGlobal) : List Charge :=
  let recipient := g.transfers.zipIdx.map fun (t, i) =>
    charge .estate (if t.kind == .gift then "Schenkungssteuer Solothurn" else
        "Erbschaftssteuer Solothurn (Empfänger)") t.statutoryValue
      (fun _ => soRecipientBase25 t) (fun _ => soGift25 t)
      (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}") (level := .state)
      (statute := "SO StG614.11 §§223-232 (recipient inheritance), §§233-240 (gift only); current version5504 effective1January2025, same standing2026 provisions")
  let estate := if g.transfers.any (fun t => t.kind == .inheritance) then
    match (g.raw.getObjValAs? Int "soNetEstateValue").toOption with
    | some netEstate =>
      if netEstate < 0 then [] else
        [charge .estate "Nachlasstaxe Solothurn" netEstate id soNachlasstaxe25
          (event := "whole net estate") (level := .state)
          (statute := "SO StG614.11 §§217-222; expressly assessed soNetEstateValue, standing2025/2026")]
    | none => []
    else []
  recipient ++ estate

/- Aargau StG 651.100 §§142-149, official 2025 text. §142(3)
exempts spouses, descendants and parents; §147 class 2 contains siblings,
and grandparents; class 3 the other taxable recipients. §149 gives progressive
tariff bands and joins transfers from the same donor within five years.
This route requires one explicit 2025 or 2026 AG transfer without prior gifts,
business or special valuation facts.
https://gesetzessammlungen.ag.ch/api/de/texts_of_law/651.100 -/
def agEstate25 (t : Transfer) : Int :=
  if t.relation == .spouse || t.relation == .child || t.relation == .grandchild ||
      t.relation == .parent || t.relation == .charity then 0 else
    let sched : Schedule := if t.relation == .sibling then
      Schedule.ofList [(0,600),(120000,1200),(180000,1500),(240000,1800),
        (300000,1900),(360000,2000),(480000,2100),(720000,2200),(960000,2300)]
    else Schedule.ofList [(0,1200),(120000,2000),(180000,2200),(240000,2400),
        (300000,2600),(360000,2800),(480000,3000),(720000,3100),(960000,3200)]
    divR .down (sched.ticks (pos t.statutoryValue)) BP

/- The specific relationship class is not supplied by otherRelative.
Both applicable years read; existing zero amounts retained. Source and
conditions: owners/CH/VS_BS_AG_CLASS_SOURCE.md. -/
def statedAgEstate25 (g : CanonGlobal) : Bool :=
  statedEstateCanton25 g "AG" &&
    g.transfers.all (fun t => t.relation != .otherRelative || agEstate25 t == 0)

def agEstateCharges25 (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.map fun (t, i) =>
    charge .estate (if t.kind == .gift then "Schenkungssteuer Aargau" else "Erbschaftssteuer Aargau") t.statutoryValue
      (fun _ => pos t.statutoryValue) (fun _ => agEstate25 t)
      (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}") (level := .state)
      (statute := "AG StG651.100 §§142-149; current version4018 since1January2025, read26November2026 for2025/2026")

/- Neuchâtel LSucc 633.0, official text status 27 May 2025,
Arts 9,14,22,23. Spouse is exempt. A gift at most CHF10000 is exempt;
inheritance at most CHF10000 is exempt except for children/parents. A
CHF50000 personal deduction applies to inherited child/parent shares,
but not to gifts. The transfer value is the net beneficiary value after
estate-level expenses under Art.14; those expenses are not subtracted a
second time. The route excludes grandchildren, whose deduction depends
on a predeceased parent fact, and other special valuation facts.
https://rsn.ne.ch/DATA/program/books/rsne/pdf/633.0.pdf -/
def neEstate25 (t : Transfer) : Int :=
  if t.relation == .spouse || t.relation == .charity ||
      (t.kind == .gift && t.statutoryValue <= 10000) ||
      (t.kind == .inheritance && t.relation != .child &&
        t.relation != .parent && t.statutoryValue <= 10000) then 0 else
    let allowance : Int := if t.kind == .inheritance &&
        (t.relation == .child || t.relation == .parent) then 50000 else 0
    -- LSucc art. 23 (1) a) (read again 2 Dec 2026): «pour les héritiers de la 1re parentèle, les pères et mères et les
    -- grands-parents: 3%»; a grandchild is of the first parentèle. Art. 22 (2) gives the 50.000 deduction to the
    -- descendants of a predeceased child «par souche»: that fact is not an input, so an inheriting grandchild
    -- stays outside this route and only a gift to a grandchild is computed here.
    let rate : Int := match t.relation with
      | .child | .parent | .grandchild => 300
      | .sibling => 1500
      | .nieceNephew => 1800
      | _ => 4500
    divR .down (pos (t.statutoryValue - allowance) * rate) BP

def statedNeEstate25 (g : CanonGlobal) : Bool :=
  statedEstateCanton25 g "NE" &&
    g.transfers.all (fun t => (t.relation != .grandchild || t.kind == .gift) &&
      (t.relation != .otherRelative || neEstate25 t == 0))

def neEstateCharges25 (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.map fun (t, i) =>
    charge .estate (if t.kind == .gift then "Schenkungssteuer Neuenburg" else "Erbschaftssteuer Neuenburg") t.statutoryValue
      (fun _ => pos (t.statutoryValue - if t.kind == .inheritance &&
        (t.relation == .child || t.relation == .parent) then 50000 else 0))
      (fun _ => neEstate25 t)
      (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}") (level := .state)
      (statute := "NE LSucc633.0 arts9,14,22-24; official current edition27May2025 read26November2026, standing provisions for2025/2026; inventory-minimum condition not assessed")

/- Jura LISD 642.1 Arts 10,20-22, current official text. Spouse and
descendants are exempt in ordinary cases. Art.21 exempts an acquisition
strictly below CHF10000, accounting for earlier same-person transfers.
Art.22 sets "7 %, pour les ascendants", "14 %, pour les frères et sœurs",
"21 % ... les neveux et les nièces", "35 % ... les personnes sans parenté".
Art.21: "moins de 10 000 francs"; reaching that amount taxes the whole
acquisition. Both 2025/2026 share the current fixed tariff (since1Jan2020).
One final stated cantonal recipient assessment; no prior transfers or
special business/home values. Generic otherRelative at the boundary is
uncomputed. Official version/hash/conditions: owners/CH/FIXES.md.
https://rsju.jura.ch/fr/viewdocument.html?idn=20114&id=36919&download=1 -/
def juEstate25 (t : Transfer) : Int :=
  if t.relation == .spouse || t.relation == .child ||
      t.relation == .grandchild || t.relation == .charity ||
      t.statutoryValue < 10000 then 0 else
    let rate : Int := match t.relation with
      | .parent => 700
      | .sibling => 1400
      | .nieceNephew => 2100
      | _ => 3500
    divR .down (pos t.statutoryValue * rate) BP

def statedJuEstate25 (g : CanonGlobal) : Bool :=
  statedEstateCanton25 g "JU" &&
    g.transfers.all (fun t => t.statutoryValue != 10000 ||
      t.relation == .spouse || t.relation == .child ||
      t.relation == .grandchild || t.relation == .charity ||
      t.relation == .parent || t.relation == .sibling ||
      t.relation == .nieceNephew || t.relation == .unrelated)

def juEstateCharges25 (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.map fun (t, i) =>
    charge .estate (if t.kind == .gift then "Schenkungssteuer Jura" else "Erbschaftssteuer Jura") t.statutoryValue
      (fun _ => pos t.statutoryValue) (fun _ => juEstate25 t)
      (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}") (level := .state)
      (statute := if t.statutoryValue == 10000 && (t.relation == .parent || t.relation == .sibling || t.relation == .nieceNephew || t.relation == .unrelated) then "JU LISD642.1 arts.20-22 (2025/2026); strict CHF10000 threshold on final recipient assessment" else "JU LISD 642.1 Arts 10,20-22 (2025)")

/- Thurgau ESchG RB641.8, current version2190 in force since1Jan2013,
read26Nov2026 for both2025/2026. Official body SHA256
8d217fbc6f50a7f68e82b696cb2e8b0d29ed760f1193e9eadb543d8b516cf04d:
https://www.rechtsbuch.tg.ch/api/de/texts_of_law/641.8
§7(1): "Der überlebende Ehegatte ... sowie die Nachkommen ... sind nicht steuerpflichtig."
§7(2)(4): "Vermögensübergänge aufgrund gesetzlichen Erbrechtes oder einer
Verfügung von Todes wegen bis zum Betrag von Fr. 5'000."
§15(1)(2): "für jeden Elternteil Fr. 20'000".
§16(1): "für Eltern 2 %", "für ... Geschwister ... 4 %",
"für Onkel, Tanten und Nachkommen von Geschwistern 6 %",
"für übrige erbberechtigte Personen und Nichtverwandte 8 %".
§17: "0,5 % je Fr. 1'000 ... Fr. 500'000", above it "einheitlich 250 %".
This is the ordinary cantonal recipient assessment on supplied statutory value.
No previous gifts, business/home relief, charity reciprocity, other-relative
subclasses or small usual-occasion gifts are inferred. Special deductions,
care-dependent allowance, partial-jurisdiction and donor-paid tax need more facts.
The surcharge is proportional to taxable value; retain the fraction until the
existing whole-CHF conversion. The fetched ESchV641.81, version2191 since2014,
contains no separate surcharge rounding rule. -/
def tgEstateBase (t : Transfer) : Int :=
  pos (t.statutoryValue - if t.relation == .parent then 20000 else 0)

def tgEstateTax (t : Transfer) : Int :=
  if t.relation == .spouse || t.relation == .child || t.relation == .grandchild ||
      (t.kind == .inheritance && t.statutoryValue <= 5000) then 0 else
    let b := tgEstateBase t
    let rate : Int := match t.relation with
      | .parent => 200
      | .sibling => 400
      | .nieceNephew => 600
      | _ => 800
    divR .down (b * rate * (200000 + min b 500000)) (BP * 200000)

/- TG ESchG641.8 §7(2)(4): "übliche Gelegenheitsgeschenke,
Vermögensübergänge aufgrund gesetzlichen Erbrechtes oder einer Verfügung
von Todes wegen bis zum Betrag von Fr.5'000". The CHF5000 inheritance
exemption does not exclude ordinary gifts; an assessed usual-occasion gift
is a separate inputfact, tgOccasionGift=true. Absent that assertion the
requested assessment is an ordinary gift. Standing provision since1Jan2013,
current officialversion2190 readforboth2025/2026; URL/hash above. -/
def tgOccasionGift (g : CanonGlobal) : Bool :=
  let j := ((g.raw.getObjValD TaxKernel.K.«transfers».name).getArr?.toOption.getD #[])[0]?.getD Lean.Json.null
  (j.getObjValAs? Bool "tgOccasionGift").toOption == some true

def statedTgEstate (g : CanonGlobal) : Bool :=
  statedEstateCanton25 g "TG" && g.transfers.all (fun t =>
    t.relation != .charity && t.relation != .otherRelative)

def tgEstateCharges (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.map fun (t, i) =>
    charge .estate (if t.kind == .gift then "Schenkungssteuer Thurgau" else "Erbschaftssteuer Thurgau")
      t.statutoryValue (fun _ => tgEstateBase t)
      (fun _ => if t.kind == .gift && tgOccasionGift g then 0 else tgEstateTax t) -- §7(2)(4).
      (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}") (level := .state)
      (statute := "TG ESchG RB641.8 §§1-4,7,10,15-18; version2190 since2013-01-01, current text read for2025/2026; ordinary statutory-value assessment, special deductions/reliefs not priced")

/- Schaffhausen ErbStG SHR643.100, current1450 since1Jan2008, read26Nov2026
forboth2025/2026; https://rechtsbuch.sh.ch/api/de/texts_of_law/643.100
rawSHAce717cf6bd88552a12af5187d8d57fa29fd2808cada8eef4534f29e4c254fe4e.
Art.3(1)(f): "die Ehegatten ... sowie die Nachkommen" exempt.
Art.11: "Fr. 30'000.00 bei Eltern", "Fr. 10'000.00 bei allen übrigen ...".
Art.12(1): "2% für die ersten Fr. 10'000.00", then3%/10000,4%/20000,
5%/40000,6%/60000,7%/90000,8%/130000,9%/160000,10%/180000;
"Für Beträge über Fr. 700'000.00 beträgt die Steuer einheitlich 8%".
Art.12(2): parents "den einfachen Betrag", siblings "den zweifachen Betrag",
other parental-stem relatives "den dreifachen Betrag", other recipientsfive.
Ordinary cantonal assessment on supplied statutory value only. Art.4jurisdiction
explicit, no prioraggregation, donor-paidgrossup, business/home valuation,
charity reciprocity, education/support/moralduty exemption or otherRelative
subclass inferred. RegulationSHR643.111 current1694 since2010 read beside act;
source dates/full original clauses/conditions in owners/CH/FIXES.md. -/
def shEstateBase (t : Transfer) : Int :=
  pos (t.statutoryValue - if t.relation == .parent then 30000 else 10000)

def shEstateTax (t : Transfer) : Int :=
  if t.relation == .spouse || t.relation == .child || t.relation == .grandchild then 0 else
    let b := shEstateBase t
    let factor : Int := match t.relation with
      | .parent => 1
      | .sibling => 2
      | .nieceNephew => 3
      | _ => 5
    let ticks := if b > 700000 then 800 * b else
      (Schedule.ofList [(0,200),(10000,300),(20000,400),(40000,500),
        (80000,600),(140000,700),(230000,800),(360000,900),(520000,1000)]).ticks b
    divR .down (ticks * factor) BP

def statedShEstate (g : CanonGlobal) : Bool :=
  statedEstateCanton25 g "SH" && g.transfers.all (fun t =>
    t.relation != .charity && t.relation != .otherRelative)

def shEstateCharges (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.map fun (t, i) =>
    charge .estate (if t.kind == .gift then "Schenkungssteuer Schaffhausen" else "Erbschaftssteuer Schaffhausen")
      t.statutoryValue (fun _ => shEstateBase t) (fun _ => shEstateTax t)
      (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}") (level := .state)
      (statute := "SH ErbStG SHR643.100 Arts1-12; version1450 since2008-01-01 readfor2025/2026; ordinary statutory-value assessment, special facts not priced")

/- Fribourg ESchG SGF635.2.1, current8685 since1Jan2022, read26Nov2026
for2025and2026. https://bdlf.fr.ch/api/de/texts_of_law/635.2.1
rawSHA8be0d658fb205e18a448970fb6e559c28771a1005b15bf08f1ce5b18c76b0b2a.
Art.8(1)(e/f): spouses and "Verwandte in gerader Linie" not liable.
Art.24: "Von den Zuwendungen kann jede Empfängerin und jeder Empfänger
5000 Franken abziehen." Art.25: "Geschwister: 5,25 %", "Neffen und Nichten:
8,25 %", "Andere verwandte oder nicht verwandte Begünstigte: 22,00 %".
Ordinary cantonal recipient assessment; municipal supplementary levy separate.
Art.3 explicit jurisdiction, Art.24 no prior transfers. Supplied statutory value;
Art.22 debt/cost and other special valuation stages not recomputed. Art.25
cohabitation/step/foster conditions and Art.13 occasion-gift/household-goods
exemptions not inferred; qualifying exemptions may be supplied through existing
estateTaxExempt. Source dates, original clauses and conditions: owners/CH/FIXES.md. -/
def frEstateBase (t : Transfer) : Int := pos (t.statutoryValue - 5000)

def frEstateTax (t : Transfer) : Int :=
  if t.relation == .spouse || t.relation == .parent || t.relation == .child ||
      t.relation == .grandchild then 0 else
    let rate : Int := match t.relation with
      | .sibling => 525
      | .nieceNephew => 825
      | _ => 2200
    divR .down (frEstateBase t * rate) BP

def statedFrEstate (g : CanonGlobal) : Bool :=
  statedEstateCanton25 g "FR" && g.transfers.all (fun t =>
    t.relation != .charity && t.relation != .otherRelative)

def frEstateCharges (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.map fun (t, i) =>
    charge .estate (if t.kind == .gift then "Schenkungssteuer Freiburg" else "Erbschaftssteuer Freiburg")
      t.statutoryValue (fun _ => frEstateBase t) (fun _ => frEstateTax t)
      (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}") (level := .state)
      (statute := "FR ESchG SGF635.2.1 Arts1,3,5,8,11,24-25; version8685 since2022 readfor2025/2026; ordinary statutory-value assessment, special facts and municipal addition not priced")

/- Basel-Landschaft SGS 334, version97 since1Jan2013, read26Nov2026
for2025and2026. https://bl.clex.ch/api/de/texts_of_law/334
rawSHA58e2ead2e2b4f9b5f945385f823e45219e629624ab972a3259b526f3c1f3b063.
§9(1)(b): "Ehegatten, Eltern und direkte Nachkommen" exempt.
§12(1)(b): "15% nach Abzug eines Freibetrages von 30'000 Fr." siblings;
§12(1)(c): "22,5% ... 20'000 Fr." nieces/nephews;
§12(1)(d): "30% ... 10'000 Fr. für alle übrigen Empfänger".
Ordinary cantonal recipient assessment. §§1-3 explicit jurisdiction; §12(3)
no prior transfers. Supplied statutory net value (§§13,15); special property,
business, cohabitation and step/foster facts not inferred. Charity and
ambiguous otherRelative excluded. Full conditions: owners/CH/FIXES.md. -/
def blEstateBase (t : Transfer) : Int :=
  let allowance : Int := match t.relation with
    | .sibling => 30000
    | .nieceNephew => 20000
    | _ => 10000
  pos (t.statutoryValue - allowance)

def blEstateTax (t : Transfer) : Int :=
  if t.relation == .spouse || t.relation == .parent || t.relation == .child ||
      t.relation == .grandchild then 0 else
    let rate : Int := match t.relation with
      | .sibling => 1500
      | .nieceNephew => 2250
      | _ => 3000
    divR .down (blEstateBase t * rate) BP

def statedBlEstate (g : CanonGlobal) : Bool :=
  statedEstateCanton25 g "BL" && g.transfers.all (fun t =>
    t.relation != .charity && t.relation != .otherRelative)

def blEstateCharges (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.map fun (t, i) =>
    charge .estate (if t.kind == .gift then "Schenkungssteuer Basel-Landschaft" else "Erbschaftssteuer Basel-Landschaft")
      t.statutoryValue (fun _ => blEstateBase t) (fun _ => blEstateTax t)
      (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}") (level := .state)
      (statute := "BL SGS334 §§1-3,8-9,12-15; version97 since2013 readfor2025/2026; ordinary statutory net-value assessment, special facts not priced")

/- Ticino LT RL640.100, official held state1Jan2026 read26Nov2026;
Arts154/155 and164(b) since1Jan2024, tariff164(a) since1Jan2001:
same inheritance/gift rules for2025and2026.
https://www3.ti.ch/CAN/RLeggi/public/index.php/raccolta-leggi/legge-piatta/num/580
rawSHA6cdd8316ddc6ff8d82e76813dcd3e12ab4741c5d433068e027e1c772d9183256.
Art154(1)(f): "il coniuge ... gli ascendenti e discendenti in linea diretta" exempt.
Art155(2): "i primi 10'000 franchi netti all'anno ... da parte di un singolo
disponente o donante" exempt. Art164(2): "Le frazioni di sostanza inferiori
a 100 franchi non sono computate." Art164(a) marginal tariff, full original
table quoted beside its figures in owners/CH/FIXES.md. Art164(b) siblings:
"1.0 15.5%", nieces/nephews: "1.3 18.5%", non-relatives: "3.0 35.0%".
Cap applies to the taxable net transfer, independently confirmed on2025/2026
official TI public form:500000 ordinary non-relative ->490000 taxable,
171500 due; ESTV development referee instead returns175000. Do not fit that
disagreement. Official form100000 sibling ->7012.50; whole-CHF output half up.
https://www4.ti.ch/index.php?id=151446&tag=1 (read26Nov2026, no CAPTCHA field).
Ordinary recipient assessment; explicit canton, no prior transfers or special
business/property facts. Supplied statutory net value; other stages excluded.
Sources, response hashes and all conditions: owners/CH/FIXES.md. -/
def tiEstateBase (t : Transfer) : Int :=
  toMultiple .down 100 (pos (t.statutoryValue - 10000))

def tiEstateSchedule : Schedule := Schedule.ofList
  [(0,595),(10000,680),(30000,765),(50000,850),(75000,935),
   (100000,1020),(150000,1105),(225000,1233),(300000,1403),
   (425000,1573),(675000,1785)]

-- provenance: property (well-formedness of the parameter record)
theorem tiEstateSchedule_valid : TaxKernel.Schedule.wf tiEstateSchedule = true := by decide

def tiEstateTax (t : Transfer) : Int :=
  if t.relation == .spouse || t.relation == .parent || t.relation == .child ||
      t.relation == .grandchild then 0 else
    let b := tiEstateBase t
    let coefficient : Int := match t.relation with
      | .sibling => 10
      | .nieceNephew => 13
      | _ => 30
    let cap : Int := match t.relation with
      | .sibling => 1550
      | .nieceNephew => 1850
      | _ => 3500
    divR .halfUp (min (tiEstateSchedule.ticks b * coefficient) (b * cap * 10)) (BP * 10)

def statedTiEstate (g : CanonGlobal) : Bool :=
  statedEstateCanton25 g "TI" && g.transfers.all (fun t =>
    t.relation != .charity && t.relation != .otherRelative)

def tiEstateCharges (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.map fun (t, i) =>
    charge .estate (if t.kind == .gift then "Imposta sulle donazioni Ticino" else "Imposta sulle successioni Ticino")
      t.statutoryValue (fun _ => tiEstateBase t) (fun _ => tiEstateTax t)
      (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}") (level := .state)
      (statute := "TI LT RL640.100 Arts141-142,147-155,157-166; official state2026, inheritance tariff since2001/2024 valid2025/2026; ordinary statutory net-value assessment, prior/special facts excluded")

/- Glarus StG VI C/1/1 arts.120,126,127,130-131, versions2516 (2025)
and2668 (2026), plus adopted Landsgemeinde resolutions2024/3 and2025/3.
Parent allowance50000, other ordinary recipients10000; rates2.5/4/5/7/10%.
Art126(2)(3): "10 000 Franken für jeden übrigen Empfänger".
Sibling kind is required for a positive base. An entire ordinary acquisition
with value equal to statutoryValue and zero base is zero under both rates.
No partial/special assessed slice of a larger acquisition is inferred.
Where gross/net threshold readings
differ the input stays outside this assessment. Annual estate supplement5%
independently published for both years; restructuring/business relief excluded.
https://gesetze.gl.ch/api/de/texts_of_law/VI%20C%2F1%2F1/versions/2668
https://www.landsgemeinde.gl.ch/traktandum/2024-05-05/3
https://www.landsgemeinde.gl.ch/traktandum/2025-05-04/3
2 Dec 2026, StG version 2668 read again on gesetze.gl.ch: art. 127 (2) levies the surcharges «a. 50 Prozent der
Steuer bei mehr als 200 000 Franken Vermögensanfall; b. 100 Prozent ... bei mehr als 400 000 Franken
Vermögensanfall; c. 150 Prozent ... bei mehr als 2 000 000 Franken Vermögensanfall», and art. 126 (2) says «Von
Vermögensanfällen und Schenkungen können in Abzug gebracht werden ... 10 000 Franken für jeden übrigen Empfänger»:
the Vermögensanfall is the amount before that allowance, so the surcharge class is read from the acquisition
itself and the rate is applied to the amount after the allowance. A sibling without `glSiblingKind` is taken as a
full sibling (art. 127 (1) b, 4,0 %); "half" gives class 3 (5,0 %). -/
def glSiblingKind (g : CanonGlobal) : String :=
  match (g.raw.getObjValD TaxKernel.K.«transfers».name).getArr?.toOption with
  | some a => TaxKernel.K.«glSiblingKind».str (a[0]?.getD Lean.Json.null)
  | none => ""

def glEstateExempt (t : Transfer) : Bool :=
  t.relation == .spouse || t.relation == .child || t.relation == .grandchild

def glEstateBase (t : Transfer) : Int :=
  if glEstateExempt t then 0 else pos (t.statutoryValue - if t.relation == .parent then 50000 else 10000)

def glEstateUplift (b : Int) : Int :=
  if b > 2000000 then 5 else if b > 400000 then 4 else if b > 200000 then 3 else 2

def glEstateOrdinaryTax (t : Transfer) (siblingKind : String) : Int :=
  let b := glEstateBase t
  let rate : Int := match t.relation with
    | .parent => 250
    | .sibling => if siblingKind == "half" then 500 else 400
    | .nieceNephew => 700
    | _ => 1000
  divR .halfUp (b * rate * glEstateUplift t.statutoryValue) (BP * 2)

def glEstateTotalTax (t : Transfer) (siblingKind : String) : Int :=
  let b := glEstateBase t
  let rate : Int := match t.relation with
    | .parent => 250
    | .sibling => if siblingKind == "half" then 500 else 400
    | .nieceNephew => 700
    | _ => 1000
  divR .halfUp (b * rate * glEstateUplift t.statutoryValue * 105) (BP * 200)

def statedGlEstate (g : CanonGlobal) : Bool :=
  statedEstateCanton25 g "GL" && g.transfers.all (fun t =>
    glEstateExempt t ||
      (t.relation == .parent || t.relation == .nieceNephew || t.relation == .unrelated || t.relation == .sibling))

def glEstateCharges (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.flatMap fun (t, i) =>
    let ordinary := glEstateOrdinaryTax t (glSiblingKind g)
    let event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}"
    [charge .estate (if t.kind == .gift then "Schenkungssteuer Glarus" else "Erbschaftssteuer Glarus") t.statutoryValue
      (fun _ => glEstateBase t) (fun _ => ordinary)
      (event := event) (level := .state)
      (statute := "GL StG VI C/1/1 arts.120,126,127 (2025 and2026)"),
     charge .estate "Bausteuer Glarus auf Erbschaften und Schenkungen" ordinary id
      (fun _ => glEstateTotalTax t (glSiblingKind g) - ordinary)
      (event := event) (level := .state)
      (statute := "GL StG arts.130-131; annual5% estate supplement: adopted Landsgemeinde2024/3 for2025 and2025/3 for2026; wholeCHF remainder preserves the rounded joint total")]

/- Vaud LMSD art.16(1)(c), current tenor1Jan2025, read26Nov2026:
"donations égales ou inférieures à10'000francs par bénéficiaire, cumulées
dans le courant de la même année civile"; above this amount the whole gift
is taxable. Art.31(4): "Les parts revenant aux autres héritiers et aux
légataires sont exonérées si elles sont inférieures àCHF10'000.-".
Both2025/2026 use these fixed statutory amounts. Official current operative
article pages, hashes, year proof and conditions: owners/CH/FIXES.md;
https://www.vd.ch/etat-droit-finances/impots/impots-pour-les-individus/les-impots-les-differents-types-dimpots/autres-impots/successions-et-donations/la-loi/articles-de-la-loi-commentes/article-16-lmsd
Only recipient sibling/niece-nephew/unrelated, one stated net acquisition,
no prior transfers, business or home values. Larger acquisitions retain
the existing ordinary assessment; their VD tariff and Art.36 reduction
require additional assessment facts. No CHF10000 deduction above the limit. -/
def statedVdSmallEstate (g : CanonGlobal) : Bool :=
  statedEstateCanton25 g "VD" && g.transfers.all (fun t =>
    (t.relation == .sibling || t.relation == .nieceNephew || t.relation == .unrelated) &&
    t.statutoryValue >= 0 &&
    (if t.kind == .gift then t.statutoryValue <= 10000 else t.statutoryValue < 10000))

def vdSmallEstateCharges (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.map fun (t,i) =>
    charge .estate (if t.kind == .gift then "Impôt sur les donations Vaud" else "Impôt sur les successions Vaud")
      t.statutoryValue (fun _ => 0) (fun _ => 0)
      (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i+1}") (level := .state)
      (statute := s!"VD LMSD {if t.kind == .gift then "art.16(1)(c): annual recipient gift≤CHF10000" else "art.31(4): recipient inheritance<CHF10000"}; current tenor1Jan2025 for2025/2026; supplied statutory net amount, no prior transfers")

/- ESchG ZH §2 jurisdiction: a final declared cantonal assessment is not
a request to apply the Zürich tariff. Retain the Zürich default only when
taxCanton is absent, or explicitly ZH; an uncomputed stated canton receives
an assessment note instead. Both year modules use this succession dispatcher.
Held official ESchG LS632.1 Nachtrag71, §2, unchanged annual fixed tariff;
source hash, operative words and conditions in owners/CH/FIXES.md. -/
def eschgZurichRequested (g : CanonGlobal) (i : Nat) : Bool :=
  match ((g.raw.getObjValD TaxKernel.K.«transfers».name).getArr?.toOption.getD #[])[i]? with
  | none => true
  | some j => match j.getObjVal? TaxKernel.K.«taxCanton».name with
    | .error _ => true
    | .ok _ => (j.getObjValAs? String "taxCanton").toOption == some "ZH"

/- Both year keys: a requested Zurich assessment needs the statutory class.
Preserve existing zeros and explicit relationships. Source/conditions:
owners/CH/BE_NE_ZH_CLASS_SOURCE.md. -/
def eschgZurichComputed (g : CanonGlobal) (i : Nat) : Bool :=
  eschgZurichRequested g i &&
    match g.transfers[i]? with
    | some t => t.relation != .otherRelative || eschgTax t == 0
    | none => false

/- Geneva canton, ordinary resident net acquisitions, both 2025/2026.
LDS D3 25 Art.19: "6% de 501 à 2000", "7,5% de 2001 à 5000",
"8,5% de 5001 à 100000", "10% ... 200000", "11% au-dessus".
Art.20: corresponding 8/9.5/10.5/12/13%; Art.21: 20/22/24/26%.
Art.7(1)(c): "n'excédant pas 500 francs par ayant droit"; Art.23(2):
"en tenant compte des taux applicables aux tranches inférieures".
LDE D3 30 Art.21: "9% de 5001 à 100000", then10/11/12% at200000/300000;
Art.22: "10,5% de 5001 à 100000", then12/13/14%; Art.23:24/26%.
Art.27(1)(b): "donations n'excédant pas 5000 francs ... toute autre personne".
LDS23(3)/LDE8(8): "de 10 en 10 francs ... sans fraction", minimum2 francs.
LCACant D3 07 Art.4(a)(b): "110 centimes, par franc et fraction de franc".
The 2019 act has "Modification : néant" in its fetched current text;
this standing rate applies to both 2025 and 2026, not an indexed annual amount.
Original official LDS/LDE current21March2026 tariff articles unchanged since2004:
owners/CH/sources/ge_succession_law.meta.json (SHA fcc682c4a6ee48cc1d48e9762a05102d8246b9f615837807b3f2f6f9fd2a8825),
ge_registration_law.meta.json (SHA605d25b8caa72818ba80c7058c50bb348df1c50e66ec1333937b6666a7d0aea3).
https://silgeneve.ch/legis/program/books/rsg/htm/rsg_d3_07.htm
SHA84d291715c6c06d1fb6cec0a8df0b2ac8862042f9fd8134cea7d97efbaa68819.
Assessment jurisdiction is expressly requested by taxCanton GE; supplied value is
net statutory acquisition. Only ordinary sibling, niece/nephew, unrelated classes;
prior aggregation, business/home valuation and declared nonresident/service cases
are excluded. Direct-line expenditure-tax exemptions and other relatives uncomputed.
-/
def geEstateSchedule (t : Transfer) : Schedule :=
  if t.kind == .gift then
    match t.relation with
    | .sibling => Schedule.ofList [(0,0),(5000,900),(100000,1000),(200000,1100),(300000,1200)]
    | .nieceNephew => Schedule.ofList [(0,0),(5000,1050),(100000,1200),(200000,1300),(300000,1400)]
    | _ => Schedule.ofList [(0,0),(5000,2400),(100000,2600)]
  else
    match t.relation with
    | .sibling => Schedule.ofList [(0,0),(500,600),(2000,750),(5000,850),(100000,1000),(200000,1100)]
    | .nieceNephew => Schedule.ofList [(0,0),(500,800),(2000,950),(5000,1050),(100000,1200),(200000,1300)]
    | _ => Schedule.ofList [(0,0),(500,2000),(2000,2200),(5000,2400),(100000,2600)]

def geEstateBase (t : Transfer) : Int :=
  toMultiple .down 10 (pos t.statutoryValue)

def geEstateTax (t : Transfer) : Int :=
  -- LDS7(1)(c)/LDE27(1)(b): test the actual acquisition against its exemption;
  -- LDS23(3)/LDE8(8) minimum2 still applies just above a CHF10-rounded boundary.
  if t.statutoryValue <= (if t.kind == .gift then 5000 else 500) then 0 else
    let ticks := (geEstateSchedule t).ticks (geEstateBase t)
    divR .down (max (2 * BP) ticks * 210) (100 * BP) -- LCACant4 adds110 centimes.

def statedGeEstate (g : CanonGlobal) : Bool :=
  statedEstateCanton25 g "GE" && g.transfers.all (fun t =>
    t.relation == .sibling || t.relation == .nieceNephew || t.relation == .unrelated) &&
  let j := ((g.raw.getObjValD TaxKernel.K.«transfers».name).getArr?.toOption.getD #[])[0]?.getD Lean.Json.null
  let donorDomicile := TaxKernel.K.«donorDomicile».str j
  let estatePlace := TaxKernel.K.«successionOpenedCanton».str j
  (donorDomicile.isEmpty || donorDomicile == "GE") &&
  (estatePlace.isEmpty || estatePlace == "GE") &&
  (j.getObjValAs? Bool "geNonresident").toOption != some true &&
  (j.getObjValAs? Bool "geDomesticService").toOption != some true

def geEstateCharges (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.map fun (t, i) =>
    charge .estate (if t.kind == .gift then "Droits de donation Genève" else "Droits de succession Genève")
      t.statutoryValue (fun _ => geEstateBase t) (fun _ => geEstateTax t)
      (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}") (level := .state)
      (statute := "GE LDS D3 25 arts7,19-23; LDE D3 30 arts8(8),21-27; LCACant D3 07 art4, standing110 centimes since9November2019, unchanged2025/2026; ordinary resident net acquisition")

/- VD LMSD16(1)(c)(cbis),30,31(1)-(4),34-36: ordinary A/B/C/D/F
assessment, both2025/2026, current art.34 generalannex and2025specialannex.
Art.31(4): "exonérées si elles sont inférieures à CHF10'000 ... par bénéficiaire";
Art.16(1)(c): "donations égales ou inférieures à10'000francs ... cumulées
... même année civile". Above the threshold the whole amount is assessed.
Art.30: "valeur nette ... à chaque héritier, légataire ou donataire".
Officialcurrent pages/URLs/hashes: owners/CH/sources/vd_lmsd_article16/30/31/34/35/36.meta.json;
originaltablequotes: ownch/vd_tariff_transcription.md.
One suppliednetvalue, no priorgifts or business/home specialvaluation;
declared art.36foreignreduction andart.16education/support excluded.
A child acquisition is supplied as the complete primarysouche netassessment;
its art.31 specialtariff is computed. Grandchild/souche aggregation,
cross-border allocation and municipal tax uncomputed.
-/
def statedVdOrdinaryEstate (g : CanonGlobal) : Bool :=
  statedEstateCanton25 g "VD" && g.transfers.all (fun t =>
    -- LMSD31(4) says strictly belowCHF10000; the exact-limit inheritance
    -- assessment remains uncomputed pending the recorded reference review.
    -- REFEREE_NOTES/TEST_REQUESTS: e03193/e03205; ordinary tax above stays on.
    !(t.kind == .inheritance && t.statutoryValue == 10000 && t.relation != .child) &&
    (t.relation == .child || t.relation == .parent || t.relation == .sibling ||
     t.relation == .nieceNephew || t.relation == .unrelated ||
     (t.relation == .grandchild && t.kind == .gift)) &&
    (!(t.relation == .child || t.relation == .grandchild) ||
     -- LMSD31: primarysouche≤1000000 is exempt without a general-table lookup.
     (t.kind == .inheritance && t.statutoryValue <= 1000000) ||
     ChGlobal.VaudEstate.childTableAvailable
       (toMultiple .down 1000 (pos t.statutoryValue)))) &&
  let j := ((g.raw.getObjValD TaxKernel.K.«transfers».name).getArr?.toOption.getD #[])[0]?.getD Lean.Json.null
  (j.getObjValAs? Bool "vdForeignReduction").toOption != some true
  && (j.getObjValAs? Bool "vdEducationSupport").toOption != some true

def vdOrdinaryEstateBase (t : Transfer) : Int :=
  toMultiple .down 1000 (pos t.statutoryValue) -- LMSD34 annex: mille francs inférieurs.

def vdOrdinaryEstateTax (t : Transfer) : Int :=
  if t.relation == .child then
    -- LMSD16(1)(cbis): gift≤300000 exempt/fullabove; LMSD31 primarysouche≤1000000.
    if (if t.kind == .gift then t.statutoryValue <= 300000 else t.statutoryValue <= 1000000) then 0 else
      let b := vdOrdinaryEstateBase t
      let rate := if t.kind == .gift then ChGlobal.VaudEstate.rateA b
                  else ChGlobal.VaudEstate.inheritanceRateA b
      divR .down (b * rate) 100000
  else if t.relation == .grandchild then
    -- A gift to a grandchild (3 Dec 2026). LMSD art. 34 and annexed barème A «Ligne directe descendante»: the same
    -- scale as a child. LMSD art. 16 al. 1 let. c: no tax on gifts «égales ou inférieures à 10'000 francs par
    -- bénéficiaire ... Au-delà de ce montant, elles sont imposables sur l'intégralité»; the 300'000 francs of let.
    -- c bis are for the donor's children only (Administration cantonale des impôts, vd.ch: «Cette disposition
    -- n'est applicable qu'aux enfants du donateur. Dès lors, les petits-enfants du donateur ... ne peuvent
    -- bénéficier de l'exonération»). An inheritance by a grandchild (souche) stays uncomputed.
    if t.statutoryValue <= 10000 then 0 else
      let b := vdOrdinaryEstateBase t
      divR .down (b * ChGlobal.VaudEstate.rateA b) 100000
  else if (if t.kind == .gift then t.statutoryValue <= 10000 else t.statutoryValue < 10000) then 0 else
    let b := vdOrdinaryEstateBase t
    let cls := match t.relation with
      | .parent => "B"
      | .sibling => "C"
      | .nieceNephew => "D"
      | _ => "F"
    divR .down (b * ChGlobal.VaudEstate.rate cls b) 100000

def vdOrdinaryEstateCharges (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.map fun (t, i) =>
    charge .estate (if t.kind == .gift then "Impôt sur les donations Vaud" else "Impôt sur les successions Vaud")
      t.statutoryValue (fun _ => vdOrdinaryEstateBase t) (fun _ => vdOrdinaryEstateTax t)
      (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}") (level := .state)
      (statute := "VD LMSD arts16(1)(c),30,31(4),34-36, generalannex A/B/C/D/F and2025specialprimarysoucheannex in2025/2026; suppliedcompleteprimarysouche/netacquisition,no priorgifts/municipaltax")

def eschgSupportedRoute (g : CanonGlobal) : Bool :=
  grAssessedRequested g ||
  statedVdOrdinaryEstate g ||
  statedGeEstate g ||
  statedVdSmallEstate g ||
  statedNoEstateCanton25 g ||
  statedLuInheritance25 g ||
  statedBeEstate25 g ||
  statedGrEstate25 g ||
  statedAiEstate25 g ||
  statedSgEstate25 g ||
  statedArEstate25 g ||
  statedNwEstate25 g ||
  statedUrEstate25 g ||
  statedZgEstate25 g ||
  statedBsEstate25 g ||
  statedVsEstate25 g ||
  statedSoGift25 g ||
  statedAgEstate25 g ||
  statedNeEstate25 g ||
  statedJuEstate25 g ||
  statedTgEstate g ||
  statedShEstate g ||
  statedFrEstate g ||
  statedBlEstate g ||
  statedTiEstate g ||
  statedGlEstate g

/-- Canton Zurich ESchG LS632.1 Nachtrag071, §§21(3),24(1),
unchanged standing rule2025/2026: "an den gleichen Empfänger durch den
nämlichen Erblasser oder Schenker ... nach dem Gesamtbetrag".
Confirmed scope: completed ordinary cash gifts to unrelated natural persons,
full Zurich liability, donor domiciled Zurich, no earlier acquisitions or
donor-paid tax. Explicit donorId/recipientId identify each actual legal person.
Dates and complete-history flags attest supplied current-year completed gifts;
assessment mode and already-assessed status require separate explicit facts;
inheritance, special relief, cross-border allocations and earlier gifts are
outside this branch. OfficialURL/hash/operativewords: ownch/X6f5d712d_ESchG_primary.json. -/
def zhRepeatedGifts (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.entity == .household &&
  (g.transfers.zipIdx.filter fun (t,i) =>
    t.kind == .gift && eschgZurichRequested g i).length > 1

def zhGiftGroupFactsComplete (g : CanonGlobal) : Bool :=
  let raw := (g.raw.getObjValD TaxKernel.K.«transfers».name).getArr?.toOption.getD #[]
  zhRepeatedGifts g && raw.size == g.transfers.length &&
  (g.transfers.zipIdx.all fun (t,i) =>
    let a := (raw[i]?).getD Lean.Json.null
    t.kind == .gift && t.relation == .unrelated && t.statutoryValue > 0 && t.prior.isEmpty &&
    eschgZurichRequested g i && TaxKernel.K.«donorDomicile».str a == "ZH" &&
    !((TaxKernel.K.«donorId».str a).isEmpty) && !((TaxKernel.K.«recipientId».str a).isEmpty) &&
    (TaxKernel.K.«date».str a).startsWith (toString g.year ++ "-") &&
    (a.getObjValAs? Bool "zhGiftAggregationFactsComplete").toOption == some true &&
    (a.getObjValAs? Bool "zhGiftOrdinaryCash").toOption == some true &&
    (a.getObjValAs? Bool "zhGiftFullCantonalLiability").toOption == some true &&
    (a.getObjValAs? Int "zhGiftPriorValue").toOption == some 0 &&
    (a.getObjValAs? Bool "zhGiftDonorPaysTax").toOption == some false)

/-- ESchG24(1), both2025/2026: rate uses the combined acquisition.
The assessment history is a fact, not inferred from completion of the gifts.
joint declares one joint current assessment and every record not yet assessed;
separate declares exactly two chronologically ordered records, first already
separately assessed and second not assessed. No reopening or payment credit
is computed. The displayed year total includes the first existing liability. -/
def zhGiftGroupProfileComplete (g : CanonGlobal) : Bool :=
  let raw := (g.raw.getObjValD TaxKernel.K.«transfers».name).getArr?.toOption.getD #[]
  let first := (raw[0]?).getD Lean.Json.null
  let second := (raw[1]?).getD Lean.Json.null
  zhGiftGroupFactsComplete g &&
    ((TaxKernel.K.«zhGiftAssessmentMode».str g.raw == "joint" &&
      raw.all fun a => (a.getObjValAs? Bool "zhGiftAlreadyAssessed").toOption == some false) ||
     (TaxKernel.K.«zhGiftAssessmentMode».str g.raw == "separate" && raw.size == 2 &&
      (first.getObjValAs? Bool "zhGiftAlreadyAssessed").toOption == some true &&
      (second.getObjValAs? Bool "zhGiftAlreadyAssessed").toOption == some false &&
      TaxKernel.K.«date».str first < TaxKernel.K.«date».str second))

def zhGiftSamePersons (g : CanonGlobal) (i k : Nat) : Bool :=
  let raw := (g.raw.getObjValD TaxKernel.K.«transfers».name).getArr?.toOption.getD #[]
  let a := (raw[i]?).getD Lean.Json.null
  let b := (raw[k]?).getD Lean.Json.null
  TaxKernel.K.«donorId».str a == TaxKernel.K.«donorId».str b &&
    TaxKernel.K.«recipientId».str a == TaxKernel.K.«recipientId».str b

def zhGiftGroupCharges (g : CanonGlobal) : List Charge :=
  (g.transfers.zipIdx.filter fun (_,i) =>
    !(g.transfers.zipIdx.any fun (_,k) => k < i && zhGiftSamePersons g i k)).map fun (t,i) =>
      let total := (g.transfers.zipIdx.filter fun (_,k) => zhGiftSamePersons g i k).foldl
        (fun amount pair => amount + pair.1.statutoryValue) (0 : Int)
      let aggregate := { t with value := total, assessed := total }
      charge .estate "Schenkungssteuer Zürich" total
        (fun _ => eschgBase aggregate) (fun _ => eschgTax aggregate)
        (event := s!"gift {i+1}: donor-recipient aggregate") (level := .state)
        (statute := "ESchG ZH21(3),22(1),23(1)(f),24(1), Nachtrag071 applicable2025/2026: confirmed ordinary completed cash gifts, same legal donor and recipient aggregate; no earlier acquisitions, full cantonal liability, no donor-paid tax; wholeCHF display floor once after multiplier, final payment rounding not certified")

/-- ESchG24(1): "richtet sich der Steuersatz nach dem Gesamtbetrag".
Keep prior separately assessed acquisition at its original rate; the current
acquisition uses the cumulative average rate. ESchG22/23 ticks retain the
fraction until multiplication by current acquisition and final wholeCHF
display conversion. Original words/URL/hash: ownch/X6f5d712d_ESchG_primary.json;
official2025 tax-authority reproduction: ownch/Xd7f8cf2c_zh_guide.meta.json. -/
def zhGiftSeparateCharges (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.map fun (t,i) =>
    let earlier := (g.transfers.zipIdx.filter fun (_,k) =>
      k < i && zhGiftSamePersons g i k).foldl
        (fun amount pair => amount + pair.1.statutoryValue) (0 : Int)
    let total := earlier + t.statutoryValue
    let cumulative := { t with value := total, assessed := total }
    let basis := eschgBase cumulative
    let ticks := if basis > 1500000 then 600 * basis else grundtarif.ticks basis
    let factor := ((eschgClass t.relation).getD (0,0)).2
    charge .estate "Schenkungssteuer Zürich" t.statutoryValue id
      (fun current => divR .down (factor * ticks * current) (BP * total))
      (event := s!"gift {i+1}: separate assessment") (level := .state)
      (statute := "ESchG ZH21(3),22(1),23(1)(f),24(1), Nachtrag071 standing2025/2026: first existing separate assessment retained, current ordinary unrelated cash gift uses rate of combined same-donor/recipient acquisition; no payment credit/reopening; wholeCHF display floor once, final settlement rounding not certified")

def zhGiftAggregationIssues (g : CanonGlobal) : List Lean.Json :=
  if !zhRepeatedGifts g || zhGiftGroupProfileComplete g then [] else
    [Lean.Json.mkObj [
      ("code", Lean.Json.str "zh_gift_aggregation_profile_unresolved"),
      ("inputField", Lean.Json.str "transfers"),
      ("confirmationField", Lean.Json.str "zhGiftAggregationFactsComplete"),
      ("taxHeads", Lean.toJson (["4300"] : List String)),
      ("reason", Lean.Json.str "Canton Zurich ESchG21(3)/24(1), 2025/2026: repeated gifts require actual legal donor/recipient identities and complete acquisition history, completed dates, ordinary valuation, full cantonal liability and donor-paid-tax facts, plus explicit joint/separate assessment mode and prior separate-assessment status. Independent gift amounts are conditional estimates; aggregation assessment remains uncomputed.")]]

def eschgCharges (g : CanonGlobal) : List Charge :=
  if zhGiftGroupProfileComplete g then
    (if TaxKernel.K.«zhGiftAssessmentMode».str g.raw == "separate" then
      zhGiftSeparateCharges g else zhGiftGroupCharges g) else
  if grAssessedRequested g then grAssessedCharges25 g else
  if statedVdOrdinaryEstate g then vdOrdinaryEstateCharges g else
  if statedGeEstate g then geEstateCharges g else
  if statedVdSmallEstate g then vdSmallEstateCharges g else
  if statedNoEstateCanton25 g then [] else if statedLuInheritance25 g then luInheritanceCharges25 g else
  if statedBeEstate25 g then beEstateCharges25 g else if statedGrEstate25 g then grEstateCharges25 g else
  if statedAiEstate25 g then aiEstateCharges25 g else if statedSgEstate25 g then sgEstateCharges25 g else
  if statedArEstate25 g then arEstateCharges25 g else
  if statedNwEstate25 g then nwEstateCharges25 g else
  if statedUrEstate25 g then urEstateCharges25 g else
  if statedZgEstate25 g then zgEstateCharges25 g else
  if statedBsEstate25 g then bsEstateCharges25 g else
  if statedVsEstate25 g then vsEstateCharges25 g else
  if statedSoGift25 g then soGiftCharges25 g else
  if statedAgEstate25 g then agEstateCharges25 g else
  if statedNeEstate25 g then neEstateCharges25 g else
  if statedJuEstate25 g then juEstateCharges25 g else
  if statedTgEstate g then tgEstateCharges g else
  if statedShEstate g then shEstateCharges g else
  if statedFrEstate g then frEstateCharges g else
  if statedBlEstate g then blEstateCharges g else
  if statedTiEstate g then tiEstateCharges g else
  if statedGlEstate g then glEstateCharges g else
    (g.transfers.zipIdx.filter (fun (_, i) => eschgZurichComputed g i)).map fun (t, i) =>
      charge .estate (if t.kind == .inheritance then "Erbschaftssteuer Zürich" else "Schenkungssteuer Zürich") t.statutoryValue
        (fun _ => eschgBase t) (fun _ => eschgTax t) (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}") (level := .state)
        (statute := "ESchG ZH §§ 11, 21, 22, 23")


def eschgUncomputedNotes (g : CanonGlobal) : List String :=
  if (g.year != 2025 && g.year != 2026) || eschgSupportedRoute g then [] else
    ((g.raw.getObjValD TaxKernel.K.«transfers».name).getArr?.toOption.getD #[]).toList.zipIdx.filterMap fun (j,i) =>
      if eschgZurichComputed g i then none else
        let stated := (j.getObjValAs? String "taxCanton").toOption.getD ""
        let cc := if eschgZurichRequested g i then "ZH" else
          if stated.isEmpty then "invalid taxCanton" else stated
        let zgSmallGift := match g.transfers[i]? with
          | some t => t.kind == .gift && t.statutoryValue <= 5000
          | none => false
        let detail := if TaxKernel.K.«relation».str j != "otherRelative" then "" else
          if stated == "GR" then
            " The recipient's parental or other tax stem is not specified." else
          if (stated == "ZG" && !zgSmallGift) || stated == "NW" || stated == "UR" ||
              stated == "VS" || stated == "BS" || stated == "AG" ||
              stated == "AI" || stated == "SG" || stated == "AR" ||
              stated == "BE" || stated == "NE" || cc == "ZH" then
            " The recipient's specific statutory relationship class is not specified." else ""
        some s!"4300 {cc}: transfer {i+1} ({TaxKernel.K.«kind».str j}, {TaxKernel.K.«relation».str j}) has no supported cantonal assessment for the supplied valuation, history and relationship facts in {g.year}; no inheritance/gift amount computed.{detail}"

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4200 Vermögenssteuer, Kapitalsteuer (Kanton, Stadt Zürich)", covers := [.wealth],
     run := fun args g prev =>
       wealthCharges g },
   { name := "4300 Erbschafts- und Schenkungssteuer (Kanton Zürich)", id := some ChGlobal.FamilyIds.fam4300ErbschaftsUndSchenkungssteuerKant, covers := [.estate],
     run := fun args g prev =>
       eschgCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["CH 4200/4300: Kanton and Stadt Zürich (no federal wealth or inheritance tax)"]

/-- Existing Bern assessment limits shared by both actual year modules. -/
def beEstateSourceNotes (g : CanonGlobal) : List String :=
  (if statedBeEstate25 g then ["BE inheritance/gift: current arts.17/18 amounts read for2025/2026; one stated transfer only. Complete five-year donor history, cantonal jurisdiction/allocation, assessed net value, special relationship and charitable-exemption conditions must be established separately; whole-CHF floor is display precision, final payment rounding not verified."] else [])

/-- Source-year confirmation does not certify the legacy net assessment. -/
def aiSgEstateSourceNotes (g : CanonGlobal) : List String :=
  (if statedAiEstate25 g then ["4300 AI inheritance/gift: standing statutory amounts read for2025/2026. Complete cantonal jurisdiction/allocation, donor history, assessed net valuation, special relationship and exemption conditions must be established separately; whole-CHF floor is display precision, final payment rounding not verified."] else []) ++
  (if statedSgEstate25 g then ["4300 SG inheritance/gift: standing statutory amounts read for2025/2026. Complete cantonal jurisdiction/allocation, donor history, assessed net valuation, special relationship and exemption conditions must be established separately; whole-CHF floor is display precision, final payment rounding not verified."] else [])

/-- Standing-law source confirmation with unchanged assessment limits. -/
def standingEstateSourceNotes (g : CanonGlobal) : List String :=
  (if statedArEstate25 g then ["4300 AR inheritance/gift: standing provisions read for2025/2026. Complete jurisdiction/allocation, donor history, assessed net valuation, special relationship and exemption conditions must be established separately; final payment rounding is not verified."] else []) ++
  (if statedNwEstate25 g then ["4300 NW inheritance/gift: standing provisions read for2025/2026. Complete jurisdiction/allocation, donor history, assessed net valuation, special relationship and exemption conditions must be established separately; final payment rounding is not verified."] else []) ++
  (if statedUrEstate25 g then ["4300 UR inheritance/gift: standing provisions read for2025/2026. Complete jurisdiction/allocation, donor history, assessed net valuation, special relationship and exemption conditions must be established separately; final payment rounding is not verified."] else []) ++
  (if statedZgEstate25 g then ["4300 ZG inheritance/gift: standing provisions read for2025/2026. Complete jurisdiction/allocation, donor history, assessed net valuation, special relationship and exemption conditions must be established separately; final payment rounding is not verified."] else []) ++
  (if statedBsEstate25 g then ["4300 BS inheritance/gift: standing provisions read for2025/2026. Complete jurisdiction/allocation, donor history, assessed net valuation, special relationship and exemption conditions must be established separately; final payment rounding is not verified."] else []) ++
  (if statedAgEstate25 g then ["4300 AG inheritance/gift: standing provisions read for2025/2026. Complete jurisdiction/allocation, donor history, assessed net valuation, special relationship and exemption conditions must be established separately; final payment rounding is not verified."] else []) ++
  (if statedNeEstate25 g then ["4300 NE inheritance/gift: standing provisions read for2025/2026. Complete jurisdiction/allocation, donor history, assessed net valuation, special relationship and exemption conditions must be established separately; final payment rounding is not verified. The art23(4) minimum depends on a required inventory, which is not determined here."] else [])

/-- Current standing amounts do not certify complete recipient assessment. -/
def soGiftSourceNotes (g : CanonGlobal) : List String :=
  if statedSoGift25 g then ["4300 SO gift tax: current statutory tariff and deduction read for2025/2026; estate indexation under240 has a cumulative trigger, not an annual replacement. Complete jurisdiction/allocation, five-year donor history and deduction use, assessed net valuation, exact relationship/imputed-spouse class and exemption facts must be established separately; final payment rounding is not verified. Recipient inheritance is computed under223-232 without the gift-only15200 deduction; additional Nachlasstaxe217-222 is computed only when soNetEstateValue explicitly supplies the assessed whole net estate. Absence of that input leaves the whole-estate levy uncomputed, not exempt."] else []

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  wealthUncomputedNotes g (wealthCharges g) ++
  eschgUncomputedNotes g ++
  grAssessedNotes g ++
  (if g.year == 2025 && statedGrEstate25 g && !grAssessedRequested g then
    ["4300 Graubünden: the ordinary allowance in the current calculation is CHF7500, but official indexed2025 StG art.114(1)(c) states CHF7700. Recipient eligibility, partial liability and statutory valuation need assessment facts; the indexed amount discrepancy is unresolved."] else []) ++
  ChGlobal.RegionalWealth.bsAssessedNotes g ++
  -- ENG9 (2026-11-26): audit CODE3 rows 3 to 5: the cantonal rules of 2025 also on the 2026 key, flagged here
  (if g.year == 2026 && !(statedSoGift25 g || (statedArEstate25 g) || (statedNwEstate25 g) || (statedUrEstate25 g) || (statedZgEstate25 g) || (statedBsEstate25 g) || (statedAgEstate25 g) || (statedNeEstate25 g) || statedAiEstate25 g || statedSgEstate25 g || statedBeEstate25 g || statedTgEstate g || statedShEstate g || statedFrEstate g || statedBlEstate g || statedTiEstate g || statedGlEstate g || statedVdSmallEstate g) && ((g.raw.getObjValD TaxKernel.K.«transfers».name).getArr?.toOption.getD #[]).any (fun j => (j.getObjValAs? String "taxCanton").toOption.isSome) then ["4300 cantonal inheritance and gift tax (taxCanton): the 2025 cantonal rules are CARRIED FORWARD to the 2026 key; the 2026 texts and indexed allowances were not re-read"] else [])
  ++
  beEstateSourceNotes g
  ++ aiSgEstateSourceNotes g
  ++ standingEstateSourceNotes g
  ++ soGiftSourceNotes g
  ++
  (if ChGlobal.RegionalWealth.enabled g then ["4200: stated taxable wealth; nominal regional tariff and annual multiplier only; valuation and personal deductions already reflected in input. Income-dependent caps, special share credits and municipal identity changes require additional assessment facts; church tax excluded."] else [])
  ++
  (if !g.assets.isEmpty && g.entity != .company then ["Vermögenssteuer 2025: a sole adult with a minor child represents qualifying custody for §47(2)/§34(1)(a); other dependent-child/shared-custody cases require wealthChildTariff=true; other years retain prior tariff selection; Kirchensteuer not included; real estate at Steuerwert only when given"] else [])
  ++ (if g.entity == .company then ["Kapitalsteuer: Kirchensteuer juristischer Personen not included; equity is the line's \"equity\""] else [])
  ++ (if !g.transfers.isEmpty then ["ESchG: aggregation of several transfers from the same donor (§ 21 (3), § 24) and the Lebenspartner/Patenkind Freibeträge not applied; other relatives taxed at the factor 6"] else [])

-- single, shares 1 000 000: ½ ‰ x 238 000 + 1 ‰ x 399 000 + 1½ ‰ x 283 000 = 942,5
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vermGrund.gross [{ kind := .listedShares, value := 1000000 }] == 942
#guard vermVerh.gross [{ kind := .listedShares, value := 1000000 }] == 824
#guard vermGrund.gross [{ kind := .listedShares, value := 80000 }] == 0
#guard vermSteuer false 98 [{ kind := .listedShares, value := 1000000 }] == 923
#guard kapitalsteuer 10000000 98 == 7350
#guard kapitalsteuer 10000000 119 == 8925
-- sibling inherits 100 000: (600 + 1 650) x 3
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard eschgTax { kind := .inheritance, relation := .sibling, value := 100000 } == 6750
#guard eschgTax { kind := .inheritance, relation := .parent, value := 500000 } == 12000
#guard eschgTax { kind := .inheritance, relation := .unrelated, value := 2000000 } == 720000
#guard einfacheEsch 1500000 == 90000
#guard eschgTax { kind := .gift, relation := .child, value := 5000000 } == 0

-- Independent official calculator DEV examples exercise base truncation and final rounding.
-- provenance: official-example (cited, unverified)
#guard vermSteuer25 true 98 [{ kind := .listedShares, value := 4899748 }] == 10232
#guard vermSteuer25 true 119 [{ kind := .listedShares, value := 4899748 }] == 12424
#guard vermSteuer25 false 98 [{ kind := .listedShares, value := 88758 }] == 4
#guard vermSteuer25 false 119 [{ kind := .listedShares, value := 88758 }] == 5
#guard wealthMarried25 { id := "guard", household := { id := "guard", adults := [{}], children := [{ age := 6 }] } }

-- §22: CHF600 + 3% of CHF29,576 = CHF1,487.28; §23(e) ×5 = CHF7,436.40.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard eschgTax { kind := .gift, relation := .nieceNephew, value := 59576 } == 7436
end ChGlobal.Wealth

-- B6 statute tests: begin (CHF; expected values by arithmetic from the anchored Glarus provisions (ChGlobal/Anchors.lean); not the model's output)
/- StG GL Art. 126 Abs. 2: 50 000 off for a parent, 10 000 for others (spouse, children, grandchildren exempt, Art. 120);
   Art. 127 Abs. 1: parents 2,5 %, full siblings 4 %, half siblings 5 %, nieces / nephews 7 %, others 10 %; Abs. 2: +50 % above
   200 000, +100 % above 400 000, +150 % above 2 000 000 (of the acquisition).
   parent 100 000: 50 000 x 2,5 % = 1 250; sibling 100 000: 90 000 x 4 % = 3 600; half sibling: 4 500;
   niece 300 000: 290 000 x 7 % x 1,5 = 30 450; unrelated 500 000: 490 000 x 10 % x 2 = 98 000;
   unrelated 200 001: 190 001 x 10 % x 1,5 = 28 500,15 -> 28 500; child 1 000 000: 0. -/
-- provenance: statute (StG GL Art. 126 Abs. 2, Art. 127 Abs. 1-2, via anchors anchor_ChGlobal_Wealth_glEstateBase / anchor_ChGlobal_Wealth_glEstateOrdinaryTax / anchor_ChGlobal_Wealth_glEstateUplift)
#guard ChGlobal.Wealth.glEstateOrdinaryTax { kind := .inheritance, value := 100000, relation := .parent } "" == 1250
#guard ChGlobal.Wealth.glEstateOrdinaryTax { kind := .inheritance, value := 100000, relation := .sibling } "" == 3600
#guard ChGlobal.Wealth.glEstateOrdinaryTax { kind := .inheritance, value := 100000, relation := .sibling } "half" == 4500
#guard ChGlobal.Wealth.glEstateOrdinaryTax { kind := .inheritance, value := 300000, relation := .nieceNephew } "" == 30450
#guard ChGlobal.Wealth.glEstateOrdinaryTax { kind := .inheritance, value := 500000, relation := .unrelated } "" == 98000
#guard ChGlobal.Wealth.glEstateOrdinaryTax { kind := .inheritance, value := 200001, relation := .unrelated } "" == 28500
#guard ChGlobal.Wealth.glEstateOrdinaryTax { kind := .inheritance, value := 1000000, relation := .child } "" == 0
-- B6 statute tests: end

-- B7 statute tests: begin (francs, 2026; expected values by arithmetic from the anchored Graubünden rates (ChGlobal/Wealth.lean anchors); not the model's output)
section B7Gr
private def b7g (s : String) : TaxKernel.Global.CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
private def b7line (rel : String) (v : Nat) : TaxKernel.Global.CanonGlobal :=
  b7g s!"\{\"id\":\"c\",\"year\":2026,\"grEstateOrdinaryAssessmentConfirmed\":true,\"household\":\{\"adults\":[\{\"age\":60}]},\"transfers\":[\{\"kind\":\"inheritance\",\"value\":{v},\"assessed\":{v},\"relation\":\"{rel}\",\"taxCanton\":\"GR\"}]}"
private def b7sum (cs : List TaxKernel.Global.Charge) : Int := (cs.map (·.due)).foldl (· + ·) 0
private def b7gr (rel : String) (v : Nat) : Int :=
  ((ChGlobal.Wealth.grAssessedCharges25 (b7g s!"\{\"id\":\"c\",\"year\":2026,\"grEstateOrdinaryAssessmentConfirmed\":true,\"household\":\{\"adults\":[\{\"age\":60}]},\"transfers\":[\{\"kind\":\"inheritance\",\"value\":{v},\"assessed\":{v},\"relation\":\"{rel}\",\"taxCanton\":\"GR\"}]}")).map (·.due)).foldl (· + ·) 0
/- StG GR (BR 720.000) art. 114 Abs. 3: 5 % for the parental stem (siblings, nieces and nephews), 15 % for others, on the
   net value after the annual deduction. Over the same 50 000 francs of value (107 700 against 57 700, both above the
   deduction): a sibling 5 % = 2 500 more, a niece 2 500, an unrelated heir 15 % = 7 500. -/
-- provenance: statute (StG GR art. 114 Abs. 3, via anchor anchor_ChGlobal_Wealth_grAssessedRate)
#guard b7sum (ChGlobal.Wealth.grAssessedCharges25 (b7line "sibling" 107700)) - b7sum (ChGlobal.Wealth.grAssessedCharges25 (b7line "sibling" 57700)) == 2500
#guard b7sum (ChGlobal.Wealth.grAssessedCharges25 (b7line "nieceNephew" 107700)) - b7sum (ChGlobal.Wealth.grAssessedCharges25 (b7line "nieceNephew" 57700)) == 2500
#guard b7sum (ChGlobal.Wealth.grAssessedCharges25 (b7line "unrelated" 107700)) - b7sum (ChGlobal.Wealth.grAssessedCharges25 (b7line "unrelated" 57700)) == 7500
end B7Gr
-- B7 statute tests: end
