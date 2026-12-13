import MyGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import MyGlobal.FamilyIds

/-!
# Malaysia 2025: service tax (Act 807); qualified manufacturer/import sales tax (Act 806)

Source: Service Tax (Rate of Tax) (Amendment) Order 2024, P.U. (A) 64 (Attorney General's Chambers; Royal Malaysian
Customs MySST page "SST Orders", `mysst.customs.gov.my/wp-content/uploads/2025/03/PERINTAH-CUKAI-PERKHIDMATAN-KADAR-CUKAI-PINDAAN-2024.pdf`,
fetched 2026-11-21; `my/law/my_service_tax_rate_amendment_order_2024.pdf`, sha256 in `SHA256SUMS`), made under Service Tax
Act 2018 [Act 807] s. 10 (2), in force from 1 March 2024:
* **para. 2 (a)**: in para. 3 (a) of the Service Tax (Rate of Tax) Order 2018 [P.U. (A) 213/2018] "enam peratus" is
  replaced by "… lapan peratus" (8 %) for taxable services other than food and beverage, telecommunications, parking and
  logistics;
* **para. 2 (c)**: new para. 3 (c): for "perkhidmatan penyediaan makanan dan minuman, perkhidmatan telekomunikasi,
  perkhidmatan penyediaan tempat letak kenderaan atau perkhidmatan logistik, enam peratus" (6 %).
Basket: restaurants 6 %, communication 6 %, hotels 8 % (`reduced` = 6 %, `standard` = 8 %); goods are outside service
tax. Separate qualified Act806 manufacturer/import sales-tax support follows below.
Which services are taxable is fixed by the First Schedule to the Service Tax Regulations 2018 (as widened from 1 July 2025),
not read: restaurants are taxable only above the operator threshold there, and fee-based financial services, rental and
other services added on 1 July 2025 are not modelled (flagged). Grade B.

**Session 12 (year in force).** Service Tax (Rate of Tax) (Amendment) Order 2025, **P.U. (A) 173** (Federal Gazette 9 June
2025; para. 1 (2): in force 1 July 2025; MySST "SST Orders", Internet Archive 2026-01-22,
`my/law/my_service_tax_rate_amendment_order_2025_pua173_wb20260122.pdf`) replaces para. 3 of P.U. (A) 213/2018: (1) 8 % on
all taxable services; (2) (a) 6 % for the new First Schedule: 1-4 food and beverage, 5-6 telecommunications, 7 parking,
8 logistics, 9-11 health care, traditional and allied health, 12 construction work, 13 education; (b) Second Schedule
fixed amounts (credit cards RM 25 a card). The modelled services keep their rates across 1 July 2025: restaurants 6 %,
communication 6 %, hotels (accommodation) 8 % (no split). The scope widening (Service Tax Regulations First Schedule, from
1 July 2025: rental, fee-based financial services, private health and education with their exclusions) is not read:
flagged, grade B.

**Motor vehicle licence fee (LKM, 5200, session 10, grade B)**: JPJ guideline on the LKM rates for Peninsular Malaysia,
Sabah and Sarawak as amended after Budget 2009 (official; listed on JPJ's LKM page throughout 2025). Peninsular Malaysia,
petrol or diesel: **private saloon cars of individuals (code AB)**: flat RM 20 (to 1,000 cc), 55 (to 1,200), 70 (to
1,400), 90 (to 1,600); above 1,600 cc a base plus a rate per cc above the band floor: RM 200 + 0.40 (to 1,800), 280 + 0.50
(to 2,000), 380 + 1.00 (to 2,500), 880 + 2.50 (to 3,000), 2,130 + 4.50 (above). **Company-owned saloons (AC)**: RM 20, 110,
140, 180; above 1,600 cc 400 + 0.80, 560 + 1.00, 760 + 3.00, 2,260 + 7.50, 6,010 + 13.50. **Motorcycles above 150 cc**:
RM 30 (to 200 cc), 50 (to 250), 180 (to 500), 250 (to 800), 350 (above); 150 cc and below "kept at the existing rate"
(not stated: C). Reading: a vehicle of kind "car" is a saloon; the entity kind picks AB or AC; Peninsular rates
(Sabah, Sarawak, Langkawi and Pangkor differ); electric vehicles (separate kW guideline) not modelled.
-/

namespace MyGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Service tax", standard := 800, reduced := 600,
    classOf := fun gd => match gd with
      | .restaurants | .communication => .reduced
      | .food | .nonAlcoholic | .beer | .wine | .spirits | .cigarettes | .tobaccoOther | .clothing | .rent | .water | .electricity | .gas | .petrol | .diesel | .heatingOil | .medicines | .health | .transport | .recreation | .books | .newspapers | .education | .financial | .insurance | .other => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Service Tax Act 2018 s. 10 (2); Service Tax (Rate of Tax) Order 2018 para. 3 (a), (c) as amended by P.U. (A) 64/2024 (8 %; 6 % food and beverage, telecommunications) from 1 March 2024"



def myLkmSt : String := "JPJ guideline on LKM rates (amended after Budget 2009), Peninsular Malaysia, "

/-- Private saloon cars, petrol / diesel: individual (AB) or company (AC) rates. -/
def myLkmCar (company : Bool) : VehicleTax :=
  { name := if company then "Lesen kenderaan motor (motokar saloon, syarikat)" else "Lesen kenderaan motor (motokar saloon, individu)",
    kinds := [.car], fuels := [.petrol, .diesel],
    parts := [(.engineCcm,
      if company then { bands := [(0, 20), (1001, 110), (1201, 140), (1401, 180), (1601, 400)],
                        steps := [(1600, 80), (1800, 100), (2000, 300), (2500, 750), (3000, 1350)], den := 100 }
      else { bands := [(0, 20), (1001, 55), (1201, 70), (1401, 90), (1601, 200)],
             steps := [(1600, 40), (1800, 50), (2000, 100), (2500, 250), (3000, 450)], den := 100 })],
    statute := myLkmSt ++ (if company then "1.1.3 (code AC)" else "1.1.2 (code AB)") }

/-- Motorcycles above 150 cc (1.1.1 ii); 150 cc and below: rate not stated (unmatched, C). -/
def myLkmMoto : VehicleTax :=
  { name := "Lesen kenderaan motor (motosikal)", kinds := [.motorcycle], when := [(.engineCcm, 150, VehicleTax.noBound)],
    parts := [(.engineCcm, { bands := [(151, 30), (201, 50), (251, 180), (501, 250), (801, 350)] })],
    statute := myLkmSt ++ "1.1.1 ii (above 150 cc)" }

def myLkm (g : CanonGlobal) : List VehicleTax := [myLkmCar (g.entity == .company), myLkmMoto]


/- Sales Tax Act806 ss8-14,35; official Customs primary sources read26Nov2026:
https://mysst.customs.gov.my/wp-content/uploads/2025/03/Sales-Tax-Act-2018.pdf
https://mysst.customs.gov.my/wp-content/uploads/2025/07/1-PUA-170_2025.pdf
https://mysst.customs.gov.my/wp-content/uploads/2025/07/3-PUA-171-2025.pdf
Orders170/171 effective1July2025, as amended by199/200 of30June2025.
Exact ten-digit HS classification is an established input fact, not inferred from Good.
Ordinary customs territory only; no special-area/person relief or low-value regime.
Manufacturers: net is the s9 established sale value. Effective registered status is
explicit; unregisteredBelowThreshold asserts no registration/succession/direction,
and both s12 rolling tests must not exceed RM500000 (PUA209/2018para2).
Commercial imports: s9(2) customs value plus actual customs and excise duties payable.
No VAT-style input deduction. July transition requires an invoice on/after1July.
The selected product list is deliberately incomplete; unknown codes remain grade C.
-/
def salesTaxSource : String := "Sales Tax Act2018[Act806]ss8-14,35; PUA170/2025paras1-3/FirstSchedule,PUA171/2025para2/Schedule as amendedPUA199/200; https://mysst.customs.gov.my/wp-content/uploads/2025/07/1-PUA-170_2025.pdf"

def salesTaxRate (j : Lean.Json) : Option Int :=
  let hs := TaxKernel.K.«hs».str j
  let gd := Good.ofString (TaxKernel.K.«good».str j)
  if hs == "1806320000" && gd == .other then some 1000 else
  if hs == "4901100000" && gd == .books then some 500 else
  if (hs == "1006305000" || hs == "0401101000" || hs == "0702000000") && gd == .food then some 0 else
  if hs == "3004101600" && gd == .medicines then some 0 else
  if hs == "4901991000" && gd == .books then some 0 else
  if hs == "3924109100" && gd == .other then some 0 else
  if hs == "4902100000" && gd == .newspapers then some 0 else none

def salesTaxDate (s : String) : Bool :=
  dateYear? s == some 2025 && (dayOfYear? 2025 s).isSome && dateKey s >= 20250701

def salesTaxCompany (g : CanonGlobal) : Lean.Json := g.raw.getObjValD TaxKernel.K.«company».name
def salesTaxSupplies (g : CanonGlobal) : List Lean.Json := (TaxKernel.K.«sales».arr (salesTaxCompany g)).toList
def salesTaxStatus (g : CanonGlobal) : String := TaxKernel.K.«salesTaxStatus».str (salesTaxCompany g)

def salesTaxBusinessReady (g : CanonGlobal) : Bool :=
  let co := salesTaxCompany g
  let dt := (g.str? "date").getD ""
  let inv := TaxKernel.K.«salesTaxInvoiceDate».str co
  g.year == 2025 && TaxKernel.K.«salesTaxArea».str co == "principal"
  && salesTaxDate dt && salesTaxDate inv && dateKey inv <= dateKey dt
  && (salesTaxSupplies g).all (fun j => (salesTaxRate j).isSome && nonnegField j "net" >= 0 && !TaxKernel.K.«export».bool j)
  && (salesTaxStatus g == "registeredManufacturer" ||
      -- Sales Tax Act 2018 (Act 806) ss. 8, 12(1)-(2), 13(1)-(3); P.U. (A) 209/2018 para. 2 ("lima ratus ribu ringgit", RM500,000):
      -- unregistered manufacturer is not liable to register while both rolling 12-month tests (and current supply) do not exceed RM500,000;
      -- prior or succeeding 12-month value may be 0 (new or ceasing manufacturer) without invalidating unregisteredBelowThreshold.
      (salesTaxStatus g == "unregisteredBelowThreshold"
       && nonnegField co "salesTaxPrevious12MonthsValue" >= 0
       && nonnegField co "salesTaxPrevious12MonthsValue" <= 500000
       && nonnegField co "salesTaxNext12MonthsValue" >= 0
       && nonnegField co "salesTaxNext12MonthsValue" <= 500000
       && isum ((salesTaxSupplies g).map (fun j => nonnegField j "net")) <= 500000))

def salesTaxBusinessCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty || !salesTaxBusinessReady g then [] else
  let net := isum ((salesTaxSupplies g).map (fun j => nonnegField j "net"))
  let due := if salesTaxStatus g == "unregisteredBelowThreshold" then 0 else
    isum ((salesTaxSupplies g).map fun j => divR .down (nonnegField j "net" * (salesTaxRate j).getD 0) BP)
  [charge .salesTax "Sales tax (Act 806)" net id (fun _ => due)
    (eventTag := some .supplies) (bearer := .consumer) (statute := salesTaxSource)]

def salesTaxImports (g : CanonGlobal) : List Lean.Json :=
  (TaxKernel.K.«consumption».arr g.raw).toList.filter (fun j => TaxKernel.K.«salesTaxEvent».str j != "")

def salesTaxImportReady (g : CanonGlobal) (j : Lean.Json) : Bool :=
  let dt := TaxKernel.K.«date».str j
  let inv := TaxKernel.K.«salesTaxInvoiceDate».str j
  g.year == 2025 && TaxKernel.K.«salesTaxEvent».str j == "commercialImport"
  && TaxKernel.K.«salesTaxArea».str j == "principal" && TaxKernel.K.«imported».bool j
  && salesTaxDate dt && salesTaxDate inv && dateKey inv <= dateKey dt
  && (salesTaxRate j).isSome && nonnegField j "amount" >= 0
  && nonnegField j "customsValue" >= 0 && nonnegField j "customsDutyPaid" >= 0
  && nonnegField j "exciseDutyPaid" >= 0

def salesTaxImportCharges (g : CanonGlobal) : List Charge :=
  (salesTaxImports g).filterMap fun j =>
    if !salesTaxImportReady g j then none else
    let base := nonnegField j "customsValue" + nonnegField j "customsDutyPaid" + nonnegField j "exciseDutyPaid"
    some (charge .salesTax "Sales tax (Act 806)" base id
      (fun b => divR .down (b * (salesTaxRate j).getD 0) BP)
      (event := "basket commercial import") (bearer := .consumer) (statute := salesTaxSource))

def salesTaxFamily : Family :=
  { name := "5112 Sales tax (Act 806)", covers := [.salesTax],
    run := fun _ g _ => salesTaxBusinessCharges g ++ salesTaxImportCharges g }

/-! ## Sales Tax Act 806: retail basket (OriginLevy)

Sales Tax Act 2018 s. 8(1): "A tax to be known as sales tax shall be charged and levied on
all taxable goods" manufactured in Malaysia by a registered manufacturer and sold, used or
disposed of by him, or imported into Malaysia by any person.
Sales Tax (Rate of Sales Tax) Order 2025, P.U. (A) 170/2025, in force 1 July 2025:
para. 2(1) fixes the general rate at "sepuluh peratus" (10 %); para. 2(3)(a) fixes the
First Schedule rate at "lima peratus" (5 %). Section 35 exemptions, noncommercial personal
imports under para. 2(1)(b), and the scheduled rates remain conditions of the statutory rule.
The basket mapping of clothing and "other" to the general rate is an approximation:
HS classifications and the statutory manufacturer/importer value are not supplied.

The retail-price base is a standard approximation used for OECD basket scoring: since the
statutory charging event is at the manufacturer or importer (s. 8-9), the retail price is
tax-inclusive and the embedded formula `price × 10 / 110` recovers the tax element.
Source: official AGC Act 806 text as at 1 January 2025, held at
`exchange/law/MY/p3-my-salestax2018-act806-2026.raw.gz`, original PDF SHA256
6431b678a30025dc4a5f8777d42e91f8409df63e0592c2e63446bec004e19233;
https://lom.agc.gov.my/ilims/upload/portal/akta/outputaktap/3439682_BI/Act%20806%20%28Online%202026%29.pdf
Official Customs P.U. (A) 170/2025, fetched 28 November 2026, original PDF SHA256
4f32cc4707be6eac278d1337ce248e2107e2a79cf83cce539afc8c79ae340fac;
https://mysst.customs.gov.my/wp-content/uploads/2025/07/1-PUA-170_2025.pdf
held at `jobs/ownmy/my_pua170_2025_official_20261128.pdf.gz`.
The numerical basket approximation is unchanged; the 2026 amount remains carried forward,
with its existing 2026-unverified provenance.
-/
def salesTaxBasketStatute : String :=
  "Sales Tax Act 2018 [Act 806] s. 8(1) (charge on manufacture and import); Sales Tax (Rate of Sales Tax) Order 2025 P.U. (A) 170/2025 para. 2(1): \"sepuluh peratus\" (10 %) general rate, subject to statutory exceptions and para. 2(3) scheduled rates; retail-price-embedded approximation (manufacturer's s. 9 value and HS-specific exceptions not given in basket lines)"

def salesTaxBasketLevy : List OriginLevy :=
  [{ tax := "Sales tax (Act 806) basket", goods := [.clothing, .other],
     rateNum := 10, rateDen := 100, inside := true,
     statute := salesTaxBasketStatute }]

def salesTaxBasketFamily : Family :=
  let f := originFamily "5112 Sales tax (Act 806) basket" salesTaxBasketLevy
  -- Sales Tax Act 2018 (Act 806) ss. 8, 9(2): do not apply retail-embedded approximation when explicit commercial import events are assessed under salesTaxFamily
  { f with run := fun a g p => if !(salesTaxImports g).isEmpty then [] else f.run a g p }

def salesTaxUnsupported (g : CanonGlobal) : List String :=
  (if g.entity == .company && !g.company.sales.isEmpty && !salesTaxBusinessReady g then
    ["5112 grade C: Act806 manufacturer sales need valid status, selected ten-digit HS classification, ordinary territory, s9value and July-December2025 event/invoice dates; unregistered status also needs both rolling12month values<=RM500000; registration transitions and person exemptions unpriced"] else []) ++
  (if (salesTaxImports g).any (fun j => !salesTaxImportReady g j) then
    ["5112 grade C: commercial import needs selected HS, ordinary territory, valid2025 event/invoice dates and s9(2)customs value plus actual customs/excise duties payable; special/low-value/traveller regimes unpriced"] else [])

def families : List Family :=
  [{ name := "5126 Service tax (Act 807)", id := some MyGlobal.FamilyIds.fam5126ServiceTaxAct807, covers := [.goodsOther, .useOfGoods],
     run := fun _ g _ =>
       (if g.consumption.isEmpty then [] else [{ vat.basketCharge g.consumption vatStatute with oecd := .goodsOther }])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [{ vat.businessCharge g.company vatStatute with oecd := .goodsOther }] else [])
       ++ vehicleTaxCharges (myLkm g) g (firstOnly := true) }, salesTaxFamily, salesTaxBasketFamily]

def absent : List Absent :=
  []

def notes : List String := ["MY 5126: service tax 8 % / 6 % (P.U. (A) 64/2024, from 1 March 2024)", "MY 5200: motor vehicle licence fee (LKM) by engine capacity, JPJ guideline (Budget 2009 rates), via kernel VehicleTax", "MY 5112: sales tax 10 % embedded in retail basket (clothing, other); Act 806 s. 8 charges manufacturer/importer; retail-price-embedded approximation (PUA 170/2025 First Schedule general rate)"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  salesTaxUnsupported g
  ++ (if !g.consumption.isEmpty && (salesTaxImports g).isEmpty then ["sales tax (Act806) basket 10 % (clothing, other): retail-price-embedded approximation; manufacturer or import value (s. 9) not given"] else [])
  ++ (if g.consumption.any (fun s => s.good == .restaurants || s.good == .financial || s.good == .insurance || s.good == .rent || s.good == .health || s.good == .education || s.good == .transport || s.good == .recreation) then ["service tax First Schedule (Service Tax Regulations 2018, widened 1 July 2025) not read: restaurants taxed whatever the operator's turnover; the 2025 additions (fee-based financial services, rental, private health and education for non-citizens) not modelled"] else [])
  ++ vehicleTaxUnknown "LKM" (myLkm g) g
  ++ vehicleTaxUnmatched "LKM" (myLkm g) g
  ++ (if g.vehicles.isEmpty then [] else ["LKM: Peninsular Malaysia rates (Sabah, Sarawak, Langkawi, Pangkor differ); a car is read as a saloon (other private vehicles, codes AD / AE, have other rates); electric vehicles (kW guideline) and motorcycles of 150 cc or less not modelled"])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .restaurants, amount := 10600 } == 600
#guard vat.embedded { good := .hotels, amount := 10800 } == 800
#guard vat.embedded { good := .food, amount := 10800 } == 0
#guard ((myLkmCar false).parts.map (fun (_, t) => t.amount 1500)) == [90]
#guard ((myLkmCar false).parts.map (fun (_, t) => t.amount 2000)) == [380]
#guard ((myLkmCar false).parts.map (fun (_, t) => t.amount 3500)) == [4380]
#guard ((myLkmCar true).parts.map (fun (_, t) => t.amount 2000)) == [760]
-- basket levy math: clothing floor(2191*10/110)=199, other floor(10754*10/110)=977, food 0 (not taxable)
-- (OriginLevy dueOn proven in kernel: Attributes.lean)

end MyGlobal.Consumption
