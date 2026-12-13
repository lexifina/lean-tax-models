import PkGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import PkGlobal.ChargeIds

/-!
# Pakistan 2025: federal sales tax on goods (5111); provincial sales tax on services and federal excise not modelled

Source: Sales Tax Act, 1990 "As amended up to 30th June, 2025" (FBR consolidation, Finance Act 2025;
`download1.fbr.gov.pk/Docs/202586148252375SalesTaxActupdatedupto2025-26.pdf`, fetched 2026-11-21;
`pk/law/pk_sales_tax_act1990_upto_2025-06-30.pdf`, sha256 in `SHA256SUMS`).
* **s. 3 (1)**: "there shall be charged, levied and paid a tax known as sales tax at the rate of [eighteen] per cent of the
  value of (a) taxable supplies made by a registered person …" (18 % unchanged through 2025).
* **Sixth Schedule Table-1** (exempt, s. 13 (1)): S. No. 19 rice, wheat and meslin and other unprocessed food items of the
  Table; S. No. 32 books, newsprint; S. No. 176 (inserted by Finance Act 2024) "POL products: (i) MS (Petrol) (ii) High
  Speed Diesel Oil (iii) Kerosene (iv) Light Diesel Oil".
* **Eighth Schedule S. No. 81**: "Substances registered as drugs under the Drugs Act, 1976": 1 %, charged at manufacture or
  import as final discharge (`superReduced` 1 %, applied to the retail amount: flagged).
The federal Act taxes goods; services (restaurants, hotels, transport, telecoms, health, education, finance, insurance)
fall under provincial sales tax on services (Punjab Sales Tax on Services Act 2012), not modelled: those classes carry no
federal tax here. Rent of dwellings is not a supply of goods. Grade B (class-level mapping of HS-coded schedules).

**Federal excise duty (session 6, grade A)**: Federal Excise Act 2005 s. 3, First Schedule Table I (FBR consolidations
as amended up to 30 June 2024 and up to 30 June 2025: the entries below are the same in both). **S. No. 9**: locally
produced cigarettes whose on-pack printed retail price exceeds Rs 12,500 per thousand: Rs 16,500 per thousand;
**S. No. 10**: not exceeding Rs 12,500 per thousand: Rs 5,050 per thousand. The tier is chosen from the household's price
per stick (tax-inclusive, as printed on the pack). **S. No. 8** (imported cigarettes: 65 % of retail price or the S. No. 9
rate, whichever is higher) is not applied (the basket has no origin). **S. Nos. 4-6** aerated waters 20 % of retail price:
the non-alcoholic class mixes aerated waters with other drinks: not modelled. No duty on alcoholic beverages in the
First Schedule.
-/

namespace PkGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Sales tax", standard := 1800, superReduced := 100,
    classOf := fun gd => match gd with
      | .food | .books | .newspapers | .petrol | .diesel | .heatingOil | .rent | .restaurants | .hotels | .transport | .communication | .health | .education | .financial | .insurance => .exempt
      | .medicines => .superReduced
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Sales Tax Act, 1990 s. 3 (1) (18 %), Sixth Schedule Table-1 S. Nos. 19, 32, 176; Table-2 S. No. 51, Eighth Schedule S. No. 81 (1 %) (as amended up to 30 June 2025)"

/-- SalesTaxAct1990, official FBR consolidation30June2025, ss2(5AB),3,13,14,
SixthSchedule Table1nos19/32,Table2no3; EighthSchedule78/81.
https://download1.fbr.gov.pk/Docs/202586148252375SalesTaxActupdatedupto2025-26.pdf
Explicit July-December2025 domestic actual-registration/active-registered-buyer facts;
digital orders, further-tax notifications, imports, withholding and general input
adjustment are outside this route. Ordinary goods assert no other special schedule.
Drug manufacture1% is final discharge: downstream supply has zero additional tax only
when prior final tax was charged and deposited. Drug and local jewellery3% carry no
input adjustment. Book exemption excludes brochures, leaflets and directories.
Manufacturing status asserts a domestic manufacturing concern; all four s2(5AB)
conditions must be supplied. Labour includes the total labour force, and annual value
includes all supplies, distinct from a sale's amount. Actual registration is supplied; an eligible cottage manufacturer need not register
under14(1)(a). Failure of an exemption condition does not assert registration. -/
def pkDate (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2025" && ms.length == 2 && ds.length == 2 && month >= 7 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

def pkRegime (g : CanonGlobal) : String := TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name)
def pkActive (g : CanonGlobal) : Bool := (pkRegime g).startsWith "pk"
def pkFact (g : CanonGlobal) (key : String) : Int := intField (g.raw.getObjValD TaxKernel.K.«company».name) key (-1)

def pkCottage (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  !TaxKernel.K.«vatIndustrialGasOrElectricity».bool co true
  && TaxKernel.K.«vatResidentialLocation».bool co false
  && pkFact g "vatTotalLabourForce" <= 10 && pkFact g "vatAnnualAllSupplies" <= 8000000

def pkRate (s : Supply) (j co : Lean.Json) : Option Int :=
  match s.good, TaxKernel.K.«sub».str j with
  | .other, "pkOrdinaryDomestic" => some 1800
  | .books, "pkQualifyingBook" | .other, "pkNewsprint" | .food, "pkRiceWheatFlour" => some 0
  | .books, "pkBrochureLeafletDirectory" => some 1800
  | .medicines, "pkRegisteredDrugManufacturer" => some 100
  | .medicines, "pkDrugDownstreamFinalPaid" => if TaxKernel.K.«vatDrugFinalTaxPaid».bool co false then some 0 else none
  | .other, "pkLocalPreciousJewelleryManufacturer" => some 300
  | _, _ => none

def pkRates (g : CanonGlobal) : List (Option Int) :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let raw := TaxKernel.K.«sales».arr co
  g.company.sales.zipIdx.map fun (s,i) => pkRate s ((raw[i]?).getD Lean.Json.null) co

def pkRestrictedInputRoute (g : CanonGlobal) : Bool :=
  let raw := TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  raw.toList.all (fun j => ["pkRegisteredDrugManufacturer", "pkDrugDownstreamFinalPaid", "pkLocalPreciousJewelleryManufacturer"].contains (TaxKernel.K.«sub».str j))

def pkReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  g.year == 2025 && pkDate (TaxKernel.K.«date».str g.raw)
  && (co.getObjValAs? Bool "vatRegistered").isOk
  && (TaxKernel.K.«vatRegistered».bool co false || (pkRegime g == "pkManufacturing2025" && pkCottage g))
  && TaxKernel.K.«vatBuyerActiveRegistered».bool co false
  && (co.getObjValAs? Bool "vatDigitallyOrdered").isOk && !TaxKernel.K.«vatDigitallyOrdered».bool co true
  && TaxKernel.K.«inputVat».int co 0 == 0
  && g.company.sales.all (fun s => s.net >= 0 && !s.exported)
  && (if pkRegime g == "pkManufacturing2025" then
        (co.getObjValAs? Bool "vatIndustrialGasOrElectricity").isOk
        && (co.getObjValAs? Bool "vatResidentialLocation").isOk
        && pkFact g "vatTotalLabourForce" >= 0 && pkFact g "vatAnnualAllSupplies" >= 0
        && isum (g.company.sales.map (·.net)) <= pkFact g "vatAnnualAllSupplies"
        && g.company.inputs.isEmpty
        && ((TaxKernel.K.«sales».arr co).toList.all (fun j => TaxKernel.K.«sub».str j == "pkOrdinaryDomestic"))
        && g.company.sales.all (fun s => s.good == .other)
      else pkRegime g == "pkQualifiedDomestic2025" && (pkRates g).all (·.isSome)
        && (g.company.inputs.isEmpty || pkRestrictedInputRoute g)
        && g.company.inputs.all (fun s => s.net >= 0 && !s.exported))

def pkBusiness (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty then [] else
  if !pkActive g then [vat.businessCharge g.company vatStatute] else
  if !pkReady g then [] else
  let due := if pkRegime g == "pkManufacturing2025" then
      if pkCottage g then 0 else isum (g.company.sales.map fun s => divR .down (s.net*1800) BP)
    else isum ((g.company.sales.zip (pkRates g)).map fun (s,r) => divR .down (s.net*r.getD 0) BP)
  [charge .vat vat.name (isum (g.company.sales.map (·.net))) id (fun _ => due)
    (eventTag := some .supplies) (bearer := .consumer)
    (statute := "SalesTaxAct1990ss2(5AB)/3/13/14;SixthTable1nos19/32,Table2no3;Eighth78/81: qualified domestic goods/manufacturing status, reduced final-discharge rates without input adjustment; https://download1.fbr.gov.pk/Docs/202586148252375SalesTaxActupdatedupto2025-26.pdf")]

/-- Federal Excise Act 2005, First Schedule Table I S. Nos. 9-10: rupees per thousand locally produced cigarettes,
chosen by the printed retail price per thousand (amount × 10^6 / quantity, quantity in thousandths of a stick). -/
def fedCigRate (s : Spend) : Int :=
  if s.quantity <= 0 then 0
  else if s.amount * 1000000 > 12500 * s.quantity then 16500 else 5050

def fedCig (s : Spend) : Int := divR .down (s.quantity * fedCigRate s) 1000000

def fedCharges (xs : List Spend) : List Charge :=
  (xs.filter fun s => s.good == .cigarettes).map fun s =>
    charge .excise "Federal excise duty (cigarettes)" (chargeId := some PkGlobal.ChargeIds.FederalExciseDutyCigarettes) s.amount id (fun _ => fedCig s) (event := s.good.name) (bearer := .consumer)
      (statute := s!"Federal Excise Act 2005 s. 3, First Schedule Table I S. No. {(if fedCigRate s == 16500 then 9 else 10 : Int)} (Rs {fedCigRate s} per thousand)")

def families : List Family :=
  [{ name := "5111 Sales tax on goods (federal)", covers := [.vat, .excise],
     run := fun _ g _ =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute])
       ++ pkBusiness g
       ++ fedCharges g.consumption }]

def absent : List Absent :=
  []

def notes : List String := ["PK 5111: Sales Tax Act 1990 (as amended up to 30 June 2025) s. 3 (1), Sixth and Eighth Schedules", "PK 5121: Federal Excise Act 2005 First Schedule Table I S. Nos. 9-10 (cigarettes), FBR consolidations to 30 June 2024 and 30 June 2025"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company && pkActive g && !g.company.sales.isEmpty && !pkReady g then
    ["5111 grade C: July-December2025 registered domestic status, active registered buyer, non-digital order and qualified product/manufacturing facts required; unknown qualification, registration, imports, exports and ordinary input adjustment unpriced"] else []) ++
  (if g.consumption.any (fun s => s.good == .food) then ["food taken as exempt (Sixth Schedule Table-1: unprocessed staples); processed and packaged food is taxable at 18 % or under the Third Schedule on retail price"] else [])
  ++ (if g.consumption.any (fun s => s.good == .medicines) then ["drugs: 1 % on the manufacturer's or importer's value (Eighth Schedule S. No. 81) applied to the retail amount"] else [])
  ++ (if g.consumption.any (fun s => s.good == .restaurants || s.good == .hotels || s.good == .transport || s.good == .communication || s.good == .health || s.good == .education || s.good == .financial || s.good == .insurance) then ["provincial sales tax on services (e.g. Punjab Sales Tax on Services Act 2012, 16 %) not modelled"] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes) then ["federal excise duty: cigarettes taken as locally produced (First Schedule Table I S. Nos. 9-10); imported cigarettes (S. No. 8: 65 % of retail price or the S. No. 9 rate, whichever is higher) not distinguished; a line without a quantity bears no duty"] else [])
  ++ (if g.consumption.any (fun s => s.good == .nonAlcoholic) then ["federal excise duty on aerated waters, 20 % of retail price (First Schedule Table I S. Nos. 4-6): not modelled (the class mixes aerated waters with other drinks)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .tobaccoOther) then ["federal excise duty on other tobacco (S. Nos. 7, 8a-8d: per kg) not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 11800 } == 1800
#guard vat.embedded { good := .petrol, amount := 11800 } == 0
#guard vat.embedded { good := .medicines, amount := 10100 } == 100
#guard fedCig { good := .cigarettes, amount := 400, quantity := 20000 } == 330
#guard fedCig { good := .cigarettes, amount := 200, quantity := 20000 } == 101
#guard fedCig { good := .cigarettes, amount := 400 } == 0

end PkGlobal.Consumption


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: Gregorian calendar, 2025 is not a leap year; month lengths 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31; dates are YYYY-MM-DD as the input schema documents)
#guard (PkGlobal.Consumption.pkDate "2025-07-31") && !(PkGlobal.Consumption.pkDate "2025-07-32")
#guard (PkGlobal.Consumption.pkDate "2025-08-31") && !(PkGlobal.Consumption.pkDate "2025-08-32")
#guard (PkGlobal.Consumption.pkDate "2025-09-30") && !(PkGlobal.Consumption.pkDate "2025-09-31")
#guard (PkGlobal.Consumption.pkDate "2025-10-31") && !(PkGlobal.Consumption.pkDate "2025-10-32")
#guard (PkGlobal.Consumption.pkDate "2025-11-30") && !(PkGlobal.Consumption.pkDate "2025-11-31")
#guard (PkGlobal.Consumption.pkDate "2025-12-31") && !(PkGlobal.Consumption.pkDate "2025-12-32")
-- provenance: property (independent expected value: calendar, there is no month 13 and no day 0)
#guard !(PkGlobal.Consumption.pkDate "2025-13-01") && !(PkGlobal.Consumption.pkDate "2025-07-00")
-- B1 helper tests: end
