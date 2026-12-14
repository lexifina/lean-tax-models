import CaGlobal.Sub
import CaGlobal.Pit
import CaGlobal.CigaretteDuty
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Canada 2025 (Ontario): GST/HST (5111) and fuel and tobacco taxes (5121)

Sources (`ca/law/`): Justice Laws consolidations "current to 2026-10-29" of the **Excise Tax Act** (E-15) and the
**Excise Act, 2001** (E-14.1), read with their previous-version links (s. 165's only earlier version ended in 2007);
Ontario e-Laws API consolidations of the **Gasoline Tax Act** (dateFrom 2025-07-01, "2025, c. 10, Sched. 7"), **Fuel
Tax Act** (dateFrom 2025-07-01) and **Tobacco Tax Act** (dateFrom 2025-06-05).
* **ETA s. 165 (1)** "tax … at the rate of 5%"; **(2)** the participating-province rate, Schedule VIII "Ontario 8%":
  HST 13 % in Ontario; **(3)** zero-rated supplies 0 %: Schedule VI Part III basic groceries, Part I prescription
  drugs; exempt (Schedule V): Part I residential rent, Part II health care, Part III education, Part VI municipal
  water, Part VII financial services.
* **ETA Schedule I** s. 9 (a) "Unleaded gasoline … $0.10 per litre"; s. 9.1 "Diesel fuel … $0.04 per litre".
* **Ontario Gasoline Tax Act s. 2 (1)** "9 cents per litre"; **Fuel Tax Act s. 2 (1) (b)** "9 cents per litre on all
  clear fuel"; **Tobacco Tax Act s. 2 (1)** "11.1 cents on every cigarette and on every gram … of a tobacco product".
* Federal tobacco and alcohol duties (Excise Act, 2001 Schedules 1, 4, 6, beer Schedule) are base amounts "or … the
  adjusted rate" (indexed every 1 April; 2025 amounts in CRA notices, not read): unsupported.

**Customs (gap pass, kernel 2.8.0 `TariffRule`)**: Customs Tariff Schedule as published by the CBSA for 2025 (official tariff table, grade B). MFN lines for the representative goods; each preferential treatment (CUSMA UST/MXT, CETA, CPTPP, UK, Commonwealth Caribbean, the bilateral FTAs) as a `TariffPreference` with the lines on which the Schedule lists it Free (CPTPT 3 % on cigarettes, AUT/NZT 8.5 % and 11 % where listed). The GST/HST is charged on the duty-paid value (Excise Tax Act s. 215), so the duty is in the VAT base.
-/

namespace CaGlobal.Consumption
open TaxKernel TaxKernel.Global AmerCommon CaGlobal

def vat : Vat :=
  { name := "GST/HST (Ontario)", standard := 1300,
    classOf := fun gd => match gd with
      | .food | .medicines => .zero
      | .rent | .health | .education | .water | .financial | .insurance => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Excise Tax Act s. 165 (1) 5 %, (2) and Sched. VIII Ontario 8 %, (3); Sched. V Parts I-III, VI, VII; Sched. VI Parts I, III"

/-- Validate complete2025 calendar dates at the country input boundary. -/
def calendar2025 (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2025" && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

/-- Explicit province means the place of the domestic supply (ordinary tangible goods),
not merely residence. ETA s165(1)-(2) and Schedule VIII; New Harmonized Value-added Tax
System Regulations SOR/2010-117 ss33.3-33.6, Nova Scotia SOR/2025-77 from 2025-04-01.
https://laws-lois.justice.gc.ca/eng/acts/E-15/FullText.html
https://laws-lois.justice.gc.ca/eng/regulations/SOR-2010-117/FullText.html
The CRA historical table and calculator supply the gross-price composition including separate
PST/QST: https://www.canada.ca/en/revenue-agency/services/tax/businesses/topics/gst-hst-businesses/charge-collect-which-rate/calculator.html . -/
def provinceCode (g : CanonGlobal) : String :=
  (TaxKernel.K.«province».str (g.raw.getObjValD TaxKernel.K.«household».name) "").toUpper

def provinceRoute (g : CanonGlobal) : Bool :=
  g.entity != .company && !g.consumption.isEmpty && provinceCode g != "" && provinceCode g != "ON"

def provinceReady (g : CanonGlobal) : Bool :=
  g.year == 2025 && ["AB", "BC", "MB", "NB", "NL", "NT", "NS", "NU", "PE", "QC", "SK", "YT"].contains (provinceCode g)
  && (consumptionC g).all (fun (s, x, c) => s.good == .other && !x.imported && c.origin == TaxKernel.Global.OriginIn.absent
    && (if provinceCode g == "NS" then calendar2025 x.date.text
        else x.date == TaxKernel.Global.DateIn.absent || (calendar2025 x.date.text)))

/-- Rates per 100,000; this retains Quebec's 9.975% in the gross-price denominator exactly. -/
def provinceGstRate (p date : String) : Int :=
  if p == "NS" then (if date < "2025-04-01" then 15000 else 14000)
  else if ["NB", "NL", "PE"].contains p then 15000 else 5000

def provinceSeparateRate (p : String) : Int :=
  if p == "BC" || p == "MB" then 7000 else if p == "QC" then 9975 else if p == "SK" then 6000 else 0

def provinceGstCharge (g : CanonGlobal) : Charge :=
  let p := provinceCode g
  let due := isum ((consumptionX g).map fun (s, x) =>
    let r := provinceGstRate p x.date.text
    divR .down (pos s.amount * r) (100000 + r + provinceSeparateRate p))
  charge .vat s!"GST/HST ({p})" (isum (g.consumption.map (·.amount))) id (fun _ => due)
    (eventTag := some .basket) (bearer := .consumer)
    (statute := "Excise Tax Act s165(1)-(2), Sched VIII; SOR/2010-117 ss33.3-33.6; CRA historical province rates (2025); ordinary domestic taxable goods, gross includes applicable separate PST/QST")

def provinceNotes (g : CanonGlobal) : List String :=
  if !provinceRoute g then [] else
  if !provinceReady g then ["5111 grade C: explicit province GST/HST requires validated 2025 ordinary domestic goods (other), known province and a valid transaction date for Nova Scotia; other provincial product classifications and imports require separate facts"] else
  (if provinceCode g == "SK" then ["5112 grade C: Saskatchewan retail sales tax is in the gross-price composition; primary charging text not yet read"] else []) ++
  (if provinceCode g == "QC" then ["5111 grade C: separate Quebec sales tax is in the gross-price composition but is not a computed charge; the GST/HST charge is federal GST only"] else [])

/-- BC Provincial Sales Tax Act ss34(1),37(1); Manitoba Retail Sales Tax Act s2(1),
definition of general sales tax rate (7% after 2019-06-30). Ordinary domestic tangible
goods only; statutory product exemptions and special rates require product facts.
https://www.bclaws.gov.bc.ca/civix/document/id/complete/statreg/12035_03
https://web2.gov.mb.ca/laws/statutes/ccsm/r130.php -/
def provinceSalesCharges (g : CanonGlobal) : List Charge :=
  let p := provinceCode g
  if !(provinceReady g && ["BC", "MB"].contains p) then [] else
  let due := isum (g.consumption.map fun s => divR .down (pos s.amount * 7000) 112000)
  [charge .salesTax s!"Provincial retail sales tax ({p})" (isum (g.consumption.map (·.amount))) id (fun _ => due)
    (eventTag := some .basket) (bearer := .consumer) (level := .state)
    (statute := if p == "BC" then "BC Provincial Sales Tax Act ss34(1),37(1): 7% ordinary tangible goods"
      else "Manitoba Retail Sales Tax Act s2(1), general sales tax rate definition: 7% ordinary tangible goods")]

/-- ETA s165(1)-(2), ScheduleVIII and SOR/2010-117ss33.3-33.6:
explicit company province is the established place of ordinary taxable domestic supplies.
The caller supplies a registered-business transaction; registration eligibility is separate.
Only output supplies without input claims are covered here: input-credit allocation,
mixed places, exports, imports and product exemptions require additional facts.
https://laws-lois.justice.gc.ca/eng/acts/E-15/FullText.html
https://laws-lois.justice.gc.ca/eng/regulations/SOR-2010-117/FullText.html -/
def companyProvince (g : CanonGlobal) : String :=
  (TaxKernel.K.«province».str (g.raw.getObjValD TaxKernel.K.«company».name) "").toUpper

def companyProvinceRoute (g : CanonGlobal) : Bool :=
  g.entity == .company && !g.company.sales.isEmpty && companyProvince g != "" && companyProvince g != "ON"

def companyProvinceReady (g : CanonGlobal) : Bool :=
  let p := companyProvince g
  let date := TaxKernel.K.«date».str g.raw ""
  g.year == 2025 && ["AB", "BC", "MB", "NB", "NL", "NT", "NS", "NU", "PE", "QC", "SK", "YT"].contains p
  && g.company.inputs.isEmpty
  && g.company.sales.all (fun s => s.good == .other && !s.exported && decide (s.net >= 0))
  && (if p == "NS" then calendar2025 date
      else date == "" || (calendar2025 date))

def companyProvinceCharge (g : CanonGlobal) : Charge :=
  let p := companyProvince g
  let r := provinceGstRate p (TaxKernel.K.«date».str g.raw "")
  let due := isum (g.company.sales.map fun s => divR .down (pos s.net * r) 100000)
  charge .vat s!"GST/HST ({p})" (isum (g.company.sales.map (·.net))) id (fun _ => due)
    (eventTag := some .supplies) (bearer := .consumer)
    (statute := "Excise Tax Act s165(1)-(2), ScheduleVIII; SOR/2010-117ss33.3-33.6 and SOR/2025-77: registered ordinary domestic supplies at explicit place; national GST/HST only")

def companyProvinceNotes (g : CanonGlobal) : List String :=
  if !companyProvinceRoute g then [] else
  if !companyProvinceReady g then
    ["5111 grade C: explicit company province requires2025 ordinary domestic taxable supplies, known place and valid NovaScotia date; input-credit allocation, exports and product-specific treatment unpriced"]
  else if ["BC", "MB", "SK", "QC"].contains (companyProvince g) then
    ["Separate provincial business sales taxes are not computed; this charge is national GST only"] else []

/-- Tab vatclass (1 Dec 2026): Excise Tax Act Sch. VI Part III s. 1 (m) takes out of zero-rated basic groceries "cakes,
muffins, pies, pastries, tarts, cookies, doughnuts, brownies, croissants with sweetened filling or coating or similar
products" that are single servings, when pre-packaged in quantities of less than six or not pre-packaged and sold as
single servings in quantities of less than six (CRA GST/HST Memorandum 4.3, paras 87, 97). A basket line `food` with
sub-category `"singleServingBakery"` and a quantity of fewer than six items (`quantity` = items x 1000, 1 to 5999) is
taxable; six or more (or no quantity given) stays zero-rated. -/
def fewerThanSix (s : Spend) (x : SpendX) : Bool :=
  s.good == .food && CaGlobal.CaSub.ofText x.sub == CaGlobal.CaSub.«singleServingBakery» && decide (0 < s.quantity) && decide (s.quantity < 6000)

/-- The basket with those lines taken as a taxable good (only the GST/HST family sees it). -/
def bakeryRelabel (g : CanonGlobal) : CanonGlobal :=
  if (consumptionX g).any (fun (s, x) => fewerThanSix s x) then
    { g with consumption := (consumptionX g).map fun (s, x) => if fewerThanSix s x then { s with good := .other } else s }
  else g

def bakeryNote (g : CanonGlobal) : String :=
  if (consumptionX g).any (fun (s, x) => fewerThanSix s x) then
    "; Sch. VI Part III s. 1 (m): single-serving sweet baked goods in a quantity of fewer than six (line sub-category food/singleServingBakery) are taxable"
  else ""

def vatF : Family :=
  { name := "GST/HST (Ontario)", covers := [.vat, .salesTax], run := fun rs g ps =>
      if companyProvinceRoute g then (if companyProvinceReady g then [companyProvinceCharge g] else [])
      else if provinceRoute g then (if provinceReady g then [provinceGstCharge g] ++ provinceSalesCharges g else [])
      else ((vatFamily "GST/HST (Ontario)" vat vatStatute .vat .central).run rs (bakeryRelabel g) ps).map fun ch =>
        { ch with statute := ch.statute ++ bakeryNote g } }

-- tab vatclass: five doughnuts taxable, six zero-rated
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard fewerThanSix { good := .food, amount := 10, quantity := 5000 } { sub := "singleServingBakery" } == true
#guard fewerThanSix { good := .food, amount := 10, quantity := 6000 } { sub := "singleServingBakery" } == false
#guard fewerThanSix { good := .food, amount := 10 } { sub := "singleServingBakery" } == false
#guard fewerThanSix { good := .food, amount := 10, quantity := 5000 } {} == false

def lines : List ExLine :=
  [{ good := .petrol, name := "Excise tax + Ontario gasoline tax", num := 19, den := 100, statute := "Excise Tax Act Sched. I s. 9 (a) ($0.10/l); Gasoline Tax Act (Ont.) s. 2 (1) (9 cents/l)" },
    { good := .diesel, name := "Excise tax + Ontario fuel tax", num := 13, den := 100, statute := "Excise Tax Act Sched. I s. 9.1 ($0.04/l); Fuel Tax Act (Ont.) s. 2 (1) (b) (9 cents/l)" },
    { good := .cigarettes, name := "Ontario tobacco tax", num := 111, den := 1000, statute := "Tobacco Tax Act (Ont.) s. 2 (1) (11.1 cents per cigarette)" }]

/-- GGPPA ss8,17(1)-(3),40 and Schedule2Table5; 2025 ordinaryOntario
registered-distributor taxable delivery, explicitly declared through the existing subtype.
Quantity is the statutory chargeable volume at15C; no physicalvolume or blend conversion.
https://laws-lois.justice.gc.ca/eng/acts/G-11.55/section-17-20180621.html
https://laws-lois.justice.gc.ca/eng/acts/G-11.55/section-40-20180621.html
CRA FCRATES historicalTable1: January-March2025 gasoline0.1761/lightfueloil0.2139CAD/L.
SOR/2025-107s1 sets allrates tozero after31March2025:
https://gazette.gc.ca/rp-pr/p2/2025/2025-03-15-x2/html/sor-dors107-eng.html -/
def fuelChargeReady (g : CanonGlobal) (s : Spend) (x : SpendX) : Bool :=
  g.year == 2025 && provinceCode g == "ON" && calendar2025 x.date.text
  && CaGlobal.CaSub.ofText x.sub == CaGlobal.CaSub.«fuelChargeTaxableDelivery» && !x.imported && s.quantity > 0
  && (s.good == .petrol || s.good == .diesel)

def fuelChargeCharges (g : CanonGlobal) : List Charge :=
  ((consumptionX g).filter fun (s,x) => fuelChargeReady g s x).map fun (s,x) =>
    let rate : Int := if x.date.text >= "2025-04-01" then 0 else if s.good == .petrol then 1761 else 2139
    charge .excise "Federal fuel charge (Ontario)" s.quantity id
      (fun q => divR .down (q * rate) 10000000)
      (event := "taxable distributor delivery") (bearer := .consumer)
      (statute := "GGPPA8,17,40,Schedule2Table5; CRA FCRATES2024-25 gasoline0.1761CAD/L,diesel0.2139; SOR/2025-107s1 zerorateafter31March2025; statutorychargeablevolume,ordinarytaxabledelivery,noexemptioncertificate")

def exciseF : Family :=
  { name := "5121 excises", covers := [.excise],
    run := fun _ g _ => exciseCharges lines g.consumption ++ fuelChargeCharges g }

/-! ## 5123 customs import duties (kernel 2.8.0 `TariffRule`; gap pass 2026-11-21) -/

def tariff : TariffRule :=
  { name := "customs duty", country := (TaxKernel.Global.CountryIn.code TaxKernel.Global.Iso3166.CA), vatOf := some vat,
    lines := [{ hs := "1006.30", statute := "1006.30.00 Free" },
      { hs := "2202.10", adValoremBp := 1100, statute := "2202.10.00 11 %" },
      { hs := "2203.00", statute := "2203.00.00 Free" },
      { hs := "2204.21.10", perUnitNum := 187, perUnitDen := 10000, statute := "2204.21.10 (<= 13.7 % vol) 1.87 cents per litre" },
      { hs := "2204.21.21", perUnitNum := 468, perUnitDen := 10000, statute := "2204.21.21 (13.7-14.9 % vol) 4.68 cents per litre" },
      { hs := "2208.30", statute := "2208.30.00 Free" },
      { hs := "2402.20", adValoremBp := 1250, statute := "2402.20.00 12.5 %" },
      { hs := "2710.12.90", statute := "2710.12.90 Free" },
      { hs := "2710.19.99", statute := "2710.19.99 Free" },
      { hs := "3004.90", statute := "3004.90.00 Free" },
      { hs := "4901.99", statute := "4901.99.00 Free" },
      { hs := "6109.10", adValoremBp := 1800, statute := "6109.10.00 18 %" },
      { hs := "6203.42", adValoremBp := 1700, statute := "6203.42.00 17 %" },
      { hs := "8471.30", statute := "8471.30.00 Free" },
      { hs := "8517.13", statute := "8517.13.00 Free" },
      { hs := "8703.23", adValoremBp := 610, statute := "8703.23.00 6.1 %" },
      { hs := "8703.80", adValoremBp := 610, statute := "8703.80.00 6.1 %" }],
    otherBp := -1,
    preferences := [{ name := "UST (CUSMA United States Tariff)", partners := [TaxKernel.Global.Iso3166.US], hsOnly := ["2202.10", "2204.21.10", "2204.21.21", "2402.20", "6109.10", "6203.42", "8703.23", "8703.80"], statute := "Customs Tariff Schedule, UST column" },
      { name := "MXT (CUSMA Mexico Tariff)", partners := [TaxKernel.Global.Iso3166.MX], hsOnly := ["2202.10", "2204.21.10", "2204.21.21", "2402.20", "6109.10", "6203.42", "8703.23", "8703.80"], statute := "Customs Tariff Schedule, MXT column" },
      { name := "CT (Chile Tariff)", partners := [TaxKernel.Global.Iso3166.CL], hsOnly := ["2202.10", "2204.21.10", "2204.21.21", "2402.20", "6109.10", "6203.42", "8703.23", "8703.80"], statute := "Customs Tariff Schedule, CT column" },
      { name := "PT (Peru Tariff)", partners := [TaxKernel.Global.Iso3166.PE], hsOnly := ["2202.10", "2204.21.10", "2204.21.21", "2402.20", "6109.10", "6203.42", "8703.23", "8703.80"], statute := "Customs Tariff Schedule, PT column" },
      { name := "UKT (United Kingdom Tariff)", partners := [TaxKernel.Global.Iso3166.GB], hsOnly := ["2202.10", "2204.21.10", "2204.21.21", "2402.20", "6109.10", "6203.42", "8703.23", "8703.80"], statute := "Customs Tariff Schedule, UKT column" },
      { name := "CIAT (Canada-Israel Agreement Tariff)", partners := [TaxKernel.Global.Iso3166.IL], hsOnly := ["2202.10", "2204.21.10", "2204.21.21", "6109.10", "6203.42", "8703.23", "8703.80"], statute := "Customs Tariff Schedule, CIAT column" },
      { name := "CRT (Costa Rica Tariff)", partners := [TaxKernel.Global.Iso3166.CR], hsOnly := ["2202.10", "2204.21.10", "2204.21.21", "2402.20", "6109.10", "6203.42", "8703.23", "8703.80"], statute := "Customs Tariff Schedule, CRT column" },
      { name := "IT (Iceland Tariff)", partners := [TaxKernel.Global.Iso3166.IS], hsOnly := ["2202.10", "2204.21.10", "2204.21.21", "2402.20", "6109.10", "6203.42", "8703.23", "8703.80"], statute := "Customs Tariff Schedule, IT column" },
      { name := "NT (Norway Tariff)", partners := [TaxKernel.Global.Iso3166.NO], hsOnly := ["2202.10", "6109.10", "6203.42", "8703.23", "8703.80"], statute := "Customs Tariff Schedule, NT column" },
      { name := "SLT (Switzerland-Liechtenstein Tariff)", partners := [TaxKernel.Global.Iso3166.CH, TaxKernel.Global.Iso3166.LI], hsOnly := ["2202.10", "6109.10", "6203.42", "8703.23", "8703.80"], statute := "Customs Tariff Schedule, SLT column" },
      { name := "COLT (Colombia Tariff)", partners := [TaxKernel.Global.Iso3166.CO], hsOnly := ["2202.10", "2204.21.10", "2204.21.21", "2402.20", "6109.10", "6203.42", "8703.23", "8703.80"], statute := "Customs Tariff Schedule, COLT column" },
      { name := "JT (Jordan Tariff)", partners := [TaxKernel.Global.Iso3166.JO], hsOnly := ["2202.10", "2204.21.10", "2204.21.21", "2402.20", "6109.10", "6203.42", "8703.23", "8703.80"], statute := "Customs Tariff Schedule, JT column" },
      { name := "PAT (Panama Tariff)", partners := [TaxKernel.Global.Iso3166.PA], hsOnly := ["2202.10", "2204.21.10", "2204.21.21", "2402.20", "6109.10", "6203.42", "8703.23", "8703.80"], statute := "Customs Tariff Schedule, PAT column" },
      { name := "HNT (Honduras Tariff)", partners := [TaxKernel.Global.Iso3166.HN], hsOnly := ["2202.10", "2204.21.10", "2204.21.21", "2402.20", "6109.10", "6203.42", "8703.23", "8703.80"], statute := "Customs Tariff Schedule, HNT column" },
      { name := "KRT (Korea Tariff)", partners := [TaxKernel.Global.Iso3166.KR], hsOnly := ["2202.10", "2204.21.10", "2204.21.21", "2402.20", "6109.10", "6203.42", "8703.23", "8703.80"], statute := "Customs Tariff Schedule, KRT column" },
      { name := "CEUT (CETA (Canada-European Union Tariff))", partners := [TaxKernel.Global.Iso3166.AT, TaxKernel.Global.Iso3166.BE, TaxKernel.Global.Iso3166.BG, TaxKernel.Global.Iso3166.HR, TaxKernel.Global.Iso3166.CY, TaxKernel.Global.Iso3166.CZ, TaxKernel.Global.Iso3166.DK, TaxKernel.Global.Iso3166.EE, TaxKernel.Global.Iso3166.FI, TaxKernel.Global.Iso3166.FR, TaxKernel.Global.Iso3166.DE, TaxKernel.Global.Iso3166.GR, TaxKernel.Global.Iso3166.HU, TaxKernel.Global.Iso3166.IE, TaxKernel.Global.Iso3166.IT, TaxKernel.Global.Iso3166.LV, TaxKernel.Global.Iso3166.LT, TaxKernel.Global.Iso3166.LU, TaxKernel.Global.Iso3166.MT, TaxKernel.Global.Iso3166.NL, TaxKernel.Global.Iso3166.PL, TaxKernel.Global.Iso3166.PT, TaxKernel.Global.Iso3166.RO, TaxKernel.Global.Iso3166.SK, TaxKernel.Global.Iso3166.SI, TaxKernel.Global.Iso3166.ES, TaxKernel.Global.Iso3166.SE], hsOnly := ["2202.10", "2204.21.10", "2204.21.21", "2402.20", "6109.10", "6203.42", "8703.23", "8703.80"], statute := "Customs Tariff Schedule, CEUT column" },
      { name := "UAT (Ukraine Tariff)", partners := [TaxKernel.Global.Iso3166.UA], hsOnly := ["2202.10", "2204.21.10", "2204.21.21", "2402.20", "6109.10", "6203.42", "8703.23", "8703.80"], statute := "Customs Tariff Schedule, UAT column" },
      { name := "CCCT (Commonwealth Caribbean Countries Tariff)", partners := [TaxKernel.Global.Iso3166.AG, TaxKernel.Global.Iso3166.AI, TaxKernel.Global.Iso3166.BB, TaxKernel.Global.Iso3166.BM, TaxKernel.Global.Iso3166.BS, TaxKernel.Global.Iso3166.BZ, TaxKernel.Global.Iso3166.DM, TaxKernel.Global.Iso3166.GD, TaxKernel.Global.Iso3166.GY, TaxKernel.Global.Iso3166.JM, TaxKernel.Global.Iso3166.KN, TaxKernel.Global.Iso3166.KY, TaxKernel.Global.Iso3166.LC, TaxKernel.Global.Iso3166.MS, TaxKernel.Global.Iso3166.TC, TaxKernel.Global.Iso3166.TT, TaxKernel.Global.Iso3166.VC, TaxKernel.Global.Iso3166.VG], hsOnly := ["2202.10", "2204.21.10", "2204.21.21", "2402.20", "6109.10", "6203.42", "8703.23", "8703.80"], statute := "Customs Tariff Schedule, CCCT column" },
      { name := "CPTPT (CPTPP Tariff)", partners := [TaxKernel.Global.Iso3166.AU, TaxKernel.Global.Iso3166.BN, TaxKernel.Global.Iso3166.JP, TaxKernel.Global.Iso3166.MY, TaxKernel.Global.Iso3166.NZ, TaxKernel.Global.Iso3166.SG, TaxKernel.Global.Iso3166.VN, TaxKernel.Global.Iso3166.GB, TaxKernel.Global.Iso3166.MX, TaxKernel.Global.Iso3166.CL, TaxKernel.Global.Iso3166.PE], byHs := [("2402.20", 300)], hsOnly := ["2202.10", "2204.21.10", "2204.21.21", "6109.10", "6203.42", "8703.23", "8703.80", "2402.20"], statute := "Customs Tariff Schedule, CPTPT column" },
      { name := "AUT (Australia Tariff)", partners := [TaxKernel.Global.Iso3166.AU], byHs := [("2202.10", 850), ("6109.10", 1100)], hsOnly := ["8703.23", "2202.10", "6109.10"], statute := "Customs Tariff Schedule, AUT column" },
      { name := "NZT (New Zealand Tariff)", partners := [TaxKernel.Global.Iso3166.NZ], byHs := [("2202.10", 850), ("6109.10", 1100)], hsOnly := ["8703.23", "2202.10", "6109.10"], statute := "Customs Tariff Schedule, NZT column" }],
    mfnIfOriginUnknown := true,
    statute := "Customs Tariff (S.C. 1997, c. 36) Schedule, MFN Tariff and preferential tariff treatments (CBSA Customs Tariff 2025, effective 1 January 2025)" }

def customsF : Family := customsFamily [tariff] "5123 customs import duties (Customs Tariff)"

/-- Imported lines whose duty this model cannot settle (grade C lines; the MFN or preferential duty is still shown). -/
def customsFlags (g : CanonGlobal) : List String :=
  (consumptionC g).zipIdx.flatMap fun ((s, x, c), i) =>
    let hs := (c.hsRaw.code?).getD ""
    if !(x.imported || c.origin != TaxKernel.Global.OriginIn.absent) || tariff.isDomestic c || !tariff.takesGood s.good then [] else
    let o := if c.origin == TaxKernel.Global.OriginIn.absent then "not given" else c.origin.text
    let pre := s!"5120 customs duty: line {i + 1} ({s.good.name}), origin {o}, hs {hs}: "
    (if c.origin == (TaxKernel.Global.OriginIn.code TaxKernel.Global.Iso3166.US) then [pre ++ "United States Surtax Order (2025): a 25 % surtax on listed US goods from 4 March 2025 (most removed from 1 September 2025); the list and the entry date are not read, not computed (grade C)"] else []) ++
    (if c.origin == (TaxKernel.Global.OriginIn.code TaxKernel.Global.Iso3166.CN) && (hs.startsWith "870380" || hs.startsWith "870340" || hs.startsWith "870360" || hs.startsWith "870370") then [pre ++ "China Surtax Order (2024): 100 % surtax on Chinese electric vehicles from 1 October 2024, not computed (grade C)"] else [])

def customsUnknown (g : CanonGlobal) : List String := tariff.unknown g ++ customsFlags g

/-- A one-household line with the given consumption lines (for the guards). -/
def custLine (lines : String) : CanonGlobal :=
  match Lean.Json.parse ("{\"id\":\"h\",\"schema\":\"global/2.0\",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]},\"consumption\":[" ++ lines ++ "]}") with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default

/-- 2025 fix (builder 5, research reviewer I c2025/ca.json entry 4): federal tobacco and alcohol duties, indexed every
1 April. Excise Act, 2001 Sched. 1 (cigarettes, per 5), Sched. 4 (spirits above 7 % vol, per litre of absolute ethyl
alcohol), Sched. 6 (wine above 7 %, per litre), Excise Act (R.S.C. 1985, c. E-14) Schedule (beer above 2.5 %, per
hectolitre); the indexed amounts as the CRA's 'Excise duty rates' tables give them for 1.4.2024-31.3.2025 and
1.4.2025-31.3.2026 (official secondary, grade B; Internet Archive captures in y2026/c2025/src/ca/). Lower-strength
products, tobacco other than cigarettes and the Ontario beer and wine taxes are not charged. -/
def dutyRules : List ExciseRule :=
  let cig := "Excise Act, 2001 s. 42, Sched. 1 s. 1 (indexed; CRA excise duty rates)"
  let sp := "Excise Act, 2001 s. 122, Sched. 4 (a) (above 7 % vol, per litre of absolute ethyl alcohol; indexed; CRA EDN100)"
  let wi := "Excise Act, 2001 s. 135, Sched. 6 (b) (above 7 % vol, per litre; indexed; CRA EDN100)"
  let be := "Excise Act (R.S.C. 1985, c. E-14) s. 170, Schedule Part II (above 2.5 % vol, per hectolitre; indexed; CRA EDBN35)"
  [{ good := .cigarettes, name := "Federal excise duty on cigarettes", perUnitNum := 92883, perUnitDen := 500000, validTo := some (TaxKernel.Global.CalDay.ymd 2025 4 1), statute := cig ++ ": $0.92883 per 5 cigarettes to 31.3.2025" },
   { good := .cigarettes, name := "Federal excise duty on cigarettes", perUnitNum := 95391, perUnitDen := 500000, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 4 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 4 1), statute := cig ++ ": $0.95391 per 5 cigarettes from 1.4.2025" },
   { good := .spirits, name := "Federal excise duty on spirits", perUnitNum := 13569, perUnitDen := 1000, onPureAlcohol := true, minAbvBp := 700, validTo := some (TaxKernel.Global.CalDay.ymd 2025 4 1), statute := sp ++ ": $13.569 to 31.3.2025" },
   { good := .spirits, name := "Federal excise duty on spirits", perUnitNum := 1384, perUnitDen := 100, onPureAlcohol := true, minAbvBp := 700, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 4 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 4 1), statute := sp ++ ": $13.840 from 1.4.2025" },
   { good := .wine, name := "Federal excise duty on wine", perUnitNum := 716, perUnitDen := 1000, minAbvBp := 700, validTo := some (TaxKernel.Global.CalDay.ymd 2025 4 1), statute := wi ++ ": $0.716 to 31.3.2025" },
   { good := .wine, name := "Federal excise duty on wine", perUnitNum := 73, perUnitDen := 100, minAbvBp := 700, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 4 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 4 1), statute := wi ++ ": $0.730 from 1.4.2025" },
   { good := .beer, name := "Federal excise duty on beer", perUnitNum := 3623, perUnitDen := 10000, minAbvBp := 250, validTo := some (TaxKernel.Global.CalDay.ymd 2025 4 1), statute := be ++ ": $36.23 per hl to 31.3.2025" },
   { good := .beer, name := "Federal excise duty on beer", perUnitNum := 3695, perUnitDen := 10000, minAbvBp := 250, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 4 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 4 1), statute := be ++ ": $36.95 per hl from 1.4.2025" }]

def dutyF : Family :=
  { name := "5121 federal tobacco and alcohol duties", covers := [.excise],
    run := fun _ g _ => CaGlobal.CigaretteDuty.charges dutyRules g }

def dutyNotes (g : CanonGlobal) : List String :=
  when (g.consumption.any fun s => s.good == .cigarettes || s.good == .tobaccoOther || s.good == .beer || s.good == .wine || s.good == .spirits) "federal duties by the purchase date (rates change every 1 April; an undated purchase takes the line's event date); beer up to 2.5 %, wine and spirits up to 7 %, tobacco other than cigarettes, and the Ontario beer and wine taxes not charged (grade B: CRA rate tables)" ++ CaGlobal.CigaretteDuty.notes g

def families : List Family := [vatF, exciseF, customsF, dutyF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=  (if (consumptionX g).any (fun (s,x) => CaGlobal.CaSub.ofText x.sub == CaGlobal.CaSub.«fuelChargeTaxableDelivery» && !fuelChargeReady g s x) then
    ["5121 grade C: federalfuelcharge needs2025 taxpoint, Ontario delivery, gasolineorlightfueloil andpositive statutorychargeablevolume; otherprovinces/fuels/reliefs andOBPS unpriced"] else []) ++
 companyProvinceNotes g ++ provinceNotes g ++ (dutyNotes g ++ when (g.consumption.any fun s => s.good == .petrol || s.good == .diesel || s.good == .gas || s.good == .heatingOil) "federal fuel charge: only explicit2025 Ontario taxablegasoline/lightfueloildeliveries priced; statutoryquantity at15C andvaliddate required; otherfuels/provinces/reliefs/OBPS unpriced" ++ when (g.consumption.any fun s => s.good == .books || s.good == .clothing || s.good == .restaurants || s.good == .transport) "Ontario point-of-sale rebates of the 8 % component (books, children's clothing, meals ≤ $4) and the municipal transit exemption not modelled; the GST/HST holiday (14 Dec 2024 - 15 Feb 2025) not modelled" ++ when (g.consumption.any (·.good == .food)) "food read as basic groceries (zero-rated); prepared and snack foods are taxable") ++ customsUnknown g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 1130 } == 130
#guard vat.embedded { good := .food, amount := 1130 } == 0
#guard (lines.find? (·.good == .petrol)).get!.duty { good := .petrol, amount := 1500, quantity := 1000000 } == 190
#guard (lines.find? (·.good == .cigarettes)).get!.duty { good := .cigarettes, amount := 15, quantity := 20000 } == 2
-- cotton T-shirts from China (MFN 18 %): 11 300 / 1,13 = 10 000; / 1,18 = 8 474; 18 % = 1 525
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (tariff.charges (custLine "{\"good\":\"clothing\",\"amount\":11300,\"hs\":\"6109.10\",\"origin\":\"CN\"}")).map (·.due) == [1525]
-- the same from the United States (UST Free): 0
#guard (tariff.charges (custLine "{\"good\":\"clothing\",\"amount\":11300,\"hs\":\"6109.10\",\"origin\":\"US\"}")).map (·.due) == [0]
-- from Australia: CPTPT Free comes first (AUT 11 % not lower)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (tariff.charges (custLine "{\"good\":\"clothing\",\"amount\":11300,\"hs\":\"6109.10\",\"origin\":\"AU\"}")).map (·.due) == [0]
-- US origin: surtax flag
#guard (customsUnknown (custLine "{\"good\":\"clothing\",\"amount\":11300,\"hs\":\"6109.10\",\"origin\":\"US\"}")).length == 1

-- 2025 fix guards (builder 5): 200 cigarettes; 100 l (quantity in ml) of spirits at 40 %, wine at 12 %, beer at 5 %, either side of 1.4.2025
def dutyG (good : String) (q abv : Int) (date : String) : CanonGlobal :=
  match parseGlobal ((Lean.Json.parse s!"\{\"id\":\"d\",\"schema\":\"global/2.0\",\"year\":{date.take 4},\"household\":\{\"id\":\"d\",\"year\":{date.take 4},\"adults\":[\{\"age\":40}]},\"consumption\":[\{\"good\":\"{good}\",\"amount\":100000,\"quantity\":{q},\"abvBp\":{abv},\"date\":\"{date}\"}]}").toOption.getD Lean.Json.null) with
  | .ok g => g | .error _ => default
def dutyDue (fs : List Family) (g : CanonGlobal) : Int := ((fs.flatMap fun f => f.run [] g []).map (·.due)).foldl (· + ·) 0
-- 200 x 0.92883 / 5 = 37.15; x 0.95391 / 5 = 38.16 (the kernel rounds down)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dutyDue [dutyF] (dutyG "cigarettes" 200000 0 "2025-03-31") == 37
#guard dutyDue [dutyF] (dutyG "cigarettes" 200000 0 "2025-04-01") == 38
-- spirits: 0.4 l of absolute alcohol x 13.569 = 5.43, x 13.84 = 5.54 (whole dollars, down)
#guard dutyDue [dutyF] (dutyG "spirits" 100000 4000 "2025-03-01") == 542
#guard dutyDue [dutyF] (dutyG "spirits" 100000 4000 "2025-05-01") == 553
#guard dutyDue [dutyF] (dutyG "spirits" 100000 500 "2025-05-01") == 0
#guard dutyDue [dutyF] (dutyG "wine" 100000 1200 "2025-05-01") == 73
#guard dutyDue [dutyF] (dutyG "beer" 100000 500 "2025-05-01") == 36
#guard dutyDue [dutyF] (dutyG "beer" 100000 500 "2025-03-01") == 36

-- PwC: "British Columbia, Manitoba, and Saskatchewan each levy a PST ... at 7%, 7%, and 6%"; "QST ... 9.975%".
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries: Canada, 2026)
#guard [provinceSeparateRate "BC", provinceSeparateRate "MB", provinceSeparateRate "SK", provinceSeparateRate "QC", provinceSeparateRate "AB", provinceSeparateRate "ON"] == [7000, 7000, 6000, 9975, 0, 0]

end CaGlobal.Consumption

-- B6 statute tests: begin (cents of the household's tax-inclusive basket, 2026 lines read by parseGlobal; expected values by arithmetic from the anchored GST rate (CaGlobal/Anchors.lean); not the model's output)
section B6Gst
private def b6g (s : String) : TaxKernel.Global.CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
/- Excise Tax Act s. 165 (1): GST 5 % on the consideration. Alberta (no provincial tax): price 105 000 = 100 000 + 5 %,
   GST 5 000. Quebec (QST 9,975 % on the same value): price 114 975 = 100 000 x (1 + 5 % + 9,975 %), GST 5 000. -/
-- provenance: statute (Excise Tax Act s. 165 (1) 5 %, via anchor anchor_CaGlobal_provinceGstRate_gst)
#guard (CaGlobal.Consumption.provinceGstCharge (b6g "{\"id\":\"c\",\"year\":2026,\"household\":{\"province\":\"AB\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"amount\":105000}]}")).due == 5000
#guard (CaGlobal.Consumption.provinceGstCharge (b6g "{\"id\":\"c\",\"year\":2026,\"household\":{\"province\":\"QC\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"amount\":114975}]}")).due == 5000
end B6Gst
-- B6 statute tests: end
