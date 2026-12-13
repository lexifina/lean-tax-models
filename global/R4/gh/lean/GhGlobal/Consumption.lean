import R4Common
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Ghana 2025: VAT (5111) and excises (5121) (generated from `R4/specs/gh.json` by `R4/tools/gen_country.py`)

Sources: VAT Act 2013 (Act 870) (registry fetch `global/registry/afm_data/fetch/GH/gh_vat870.pdf.txt`); Income Tax Act 2015 (Act 896) OCR (`world/B10-anglophone-africa/gh/law/act896_ocr.txt`).

s. 3: "Except as otherwise provided in this Act, the rate of the tax is fifteen percent and is calculated on the value of the taxable supply". The NHIL, GETFund levy and COVID-19 levy charged with VAT (separate acts), the flat-rate scheme and the exempt schedule were not read; the 2025 VAT reform (Act 1151, 2025) not checked.


-/

namespace GhGlobal
open TaxKernel TaxKernel.Global

def vatX : Vat :=
  { name := "Value Added Tax", standard := 1500, reduced := 0, reduced2 := 0,
    threshold := 0,
    classOf := fun gd => match gd with
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vatX_valid : TaxKernel.Global.Vat.wf vatX = true := by decide

def vatLegacy : Family := R4.vatFamily vatX "VAT Act 2013 (Act 870) s. 3 (15 %) [text version: Act 870 (2013) and Act 896 (2015) as enacted (gazetted copies), Act 896 para 3 (1) as restated by Act 1094 (2023); later amending Acts not consolidated (flag)]"

/-- Ghana qualified 2025 VAT. Act870 ss3,4,35,36,43 and First Schedule;
Act1087 s1 (15 percent and conditional retailer 3 percent), Act1107 ss1,4,5
(property 5 percent, domestic passenger transport, financial services and textiles).
Official texts: https://gra.gov.gh/wp-content/uploads/2020/09/vat_act_870.pdf
https://gra.gov.gh/wp-content/uploads/2023/01/VAT-AMENDMENT-2022.pdf
https://gra.gov.gh/wp-content/uploads/2025/07/Value-Added-Tax-Amendment-Act-2023-Act-1107.pdf
Act1068 s1 and GRA2025 property guidance: flat rates share the pre-levy base
with COVID levy1; standard VAT includes NHIL2.5/GETFund2.5/COVID1 in its base.
https://gra.gov.gh/domestic-tax/tax-types/vat/ (explicit before-2026 illustration).
Only VAT is booked here; separate levy liabilities and input credits remain unpriced. -/
def ghDate (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2025" && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

def ghLineDate (line : Lean.Json) (g : CanonGlobal) : String :=
  let date := TaxKernel.K.«date».str line
  if date == "" then TaxKernel.K.«date».str g.raw else date

/-- 0 exempt/zero-rated, 1 standard, 2 property flat, 3 retailer facts required. -/
def ghClass (good : Good) (sub : String) : Option Nat :=
  match good, sub with
  | .other, "ghOrdinaryDomestic" => some 1
  | .food, "ghLocalRawListedFood" => some 0
  | .food, "ghProcessedConfectionery" => some 1
  | .food, "ghHumanConsumptionSalt" => some 0
  | .water, "ghUnpackagedWater" => some 0
  | .water, "ghConsumerBottledWater" => some 1
  | .education, "ghLicensedEducation" => some 0
  | .education, "ghNonqualifyingCommercialTraining" => some 1
  | .health, "ghRegisteredMedicalServices" => some 0
  | .health, "ghGymServices" => some 1
  | .books, "ghLocalApprovedTextbook" => some 0
  | .books, "ghImportedTextbookDomesticSale" => some 1
  | .transport, "ghDomesticRoadRailWaterPassenger" => some 0
  | .transport, "ghDomesticVehicleHire" => some 1
  | .transport, "ghDomesticPassengerAir" => some 1
  | .rent, "ghNoncommercialDwellingLease" => some 0
  | .rent, "ghBareCommercialPremisesLease" => some 2
  | .rent, "ghFurnishedOfficeServices" => some 1
  | .other, "ghEstateDeveloperDwellingSupply" => some 2
  | .financial, "ghFinancialServiceOtherThanInsurance" => some 0
  | .insurance, "ghLifeInsurance" => some 0
  | .clothing, "ghApprovedLocalManufacturerTextiles" => some 0
  | .other, "ghLocallyManufacturedSanitaryTowels" => some 0
  | .clothing, "ghImportedOrdinaryClothingDomesticSale" => some 1
  | .other, "ghRetailOrdinaryGoods" => some 3
  | _, _ => none

def ghRetailClass (facts : Lean.Json) : Option Nat :=
  let annual := TaxKernel.K.«vatRelevant12MonthSupplies».int facts (-1)
  if !TaxKernel.K.«vatRetailerGoodsOnly».bool facts false || annual < 0 then none else
  let noDirection := TaxKernel.K.«vatNoCommissionerDirection».bool facts false
  let standardDirected := TaxKernel.K.«vatStandardRateDirected».bool facts false
  if noDirection == standardDirected then none else
  if standardDirected then some 1 else
  if annual >= 200000 && annual <= 500000 then some 3 else some 1

def ghDue (good : Good) (line facts : Lean.Json) (value : Int) (inclusive : Bool) : Option Int := do
  let category ← ghClass good (TaxKernel.K.«sub».str line)
  if value < 0 || TaxKernel.K.«imported».bool line false then none else do
    let selected ← if category == 3 then ghRetailClass facts else some category
    let annual := TaxKernel.K.«vatRelevant12MonthSupplies».int facts (-1)
    if category == 3 && inclusive &&
      value * (if selected == 3 then 100 else 1000) > annual * (if selected == 3 then 104 else 1219) then none else
    if selected == 0 then some 0 else
    if selected == 2 then some (divR .down (value*5) (if inclusive then 106 else 100)) else
    if selected == 3 then some (divR .down (value*3) (if inclusive then 104 else 100)) else
    some (divR .down (value*(if inclusive then 15 else 159)) (if inclusive then 115 else 1000))

def ghBasketActive (g : CanonGlobal) : Bool :=
  (TaxKernel.K.«consumption».arr g.raw).any (fun line => (TaxKernel.K.«sub».str line).startsWith "gh")

def ghBasketAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.consumption.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    if !ghDate (ghLineDate line g) then none else ghDue s.good line line s.amount true

def ghBasketReady (g : CanonGlobal) : Bool :=
  g.year == 2025 && ghDate (TaxKernel.K.«date».str g.raw) && (ghBasketAmounts g).all (·.isSome)

def ghBusinessActive (g : CanonGlobal) : Bool :=
  TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name) == "ghRegistered2025"

def ghBusinessAmounts (g : CanonGlobal) : List (Option Int) :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let raw := TaxKernel.K.«sales».arr co
  g.company.sales.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    if s.exported || !ghDate (ghLineDate line g) then none else ghDue s.good line co s.net false

def ghBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let retail := g.company.sales.any (fun s => s.good == .other) &&
    (TaxKernel.K.«sales».arr co).any (fun l => TaxKernel.K.«sub».str l == "ghRetailOrdinaryGoods")
  g.year == 2025 && ghDate (TaxKernel.K.«date».str g.raw) && TaxKernel.K.«vatDomesticResident».bool co false
  && TaxKernel.K.«vatLiabilityEstablished».bool co false && TaxKernel.K.«vatPricesExcludeVatAndLevies».bool co false
  && TaxKernel.K.«vatNoOtherDutiesOrLevies».bool co false
  && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
  && (!retail || TaxKernel.K.«vatRelevant12MonthSupplies».int co (-1) >= isum (g.company.sales.map (·.net)))
  && (ghBusinessAmounts g).all (·.isSome)

def ghStatute : String := "Ghana VATAct870ss3/4/35/36/43,FirstSchedule;Act1087s1;Act1107ss1/4/5;Act1068s1;qualified2025VATonly;GRApre2026levybaseand2025propertyguidance https://gra.gov.gh/wp-content/uploads/2023/01/VAT-AMENDMENT-2022.pdf https://gra.gov.gh/wp-content/uploads/2025/07/Value-Added-Tax-Amendment-Act-2023-Act-1107.pdf"

def vat : Family :=
  { name := vatLegacy.name, covers := vatLegacy.covers, run := fun es g rs =>
    let old := vatLegacy.run es g rs
    (if ghBasketActive g then
      if !ghBasketReady g || g.consumption.isEmpty then [] else
      [charge .vat vatX.name (isum (g.consumption.map (·.amount))) id
        (fun _ => isum ((ghBasketAmounts g).map (·.getD 0)))
        (eventTag := some .basket) (bearer := .consumer) (statute := ghStatute)]
    else old.filter (fun c => !c.isEvent .supplies)) ++
    (if ghBusinessActive g && g.entity == .company then
      if !ghBusinessReady g || g.company.sales.isEmpty then [] else
      [charge .vat vatX.name (isum (g.company.sales.map (·.net))) id
        (fun _ => isum ((ghBusinessAmounts g).map (·.getD 0)))
        (eventTag := some .supplies) (bearer := .consumer) (statute := ghStatute)]
    else old.filter (fun c => c.isEvent .supplies)) }

-- the standard rate as printed: 15 % inside a tax-inclusive 11500
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vatX.embedded { good := .other, amount := 11500 } == 1500

def consumptionNotesLegacy (g : CanonGlobal) : List String :=
  if g.consumption.isEmpty then [] else
  ["Ghana: NHIL, GETFund and COVID-19 levies (separate acts) and the VAT exempt schedule not modelled; every line at 15 %", "excises not modelled: only an abridged guide of Act 878 is held (a secondary text) and the 2023-2025 amendments are not"]

def consumptionNotes (g : CanonGlobal) : List String :=
  (if (ghBasketActive g && !ghBasketReady g) ||
      (ghBusinessActive g && g.entity == .company && !g.company.sales.isEmpty && !ghBusinessReady g) then
    ["5111 grade C: qualified2025domestic supply/date and establishedregistration facts required; businessprice must explicitly excludeVATandlevies; retailer12monthband/directionfacts required; automaticregistration/inputcredits/imports unpriced"] else []) ++
  (if (ghBasketActive g && ghBasketReady g && !g.consumption.isEmpty) ||
      (ghBusinessActive g && g.entity == .company && ghBusinessReady g && !g.company.sales.isEmpty) then
    ["Ghana qualified2025VAT: selected exemptions/zero and flat rates; NHIL/GETFund/COVID amounts affect the VAT base or inclusive fraction but separate levy liabilities are not booked; input credits and general registration thresholds remain unpriced"] else []) ++
  (consumptionNotesLegacy g).filter (fun n => !(ghBasketActive g && ghBasketReady g &&
    n.startsWith "Ghana: NHIL"))

end GhGlobal


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: Gregorian calendar, 2025 is not a leap year; month lengths 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31; dates are YYYY-MM-DD as the input schema documents)
#guard (GhGlobal.ghDate "2025-01-31") && !(GhGlobal.ghDate "2025-01-32")
#guard (GhGlobal.ghDate "2025-02-28") && !(GhGlobal.ghDate "2025-02-29")
#guard (GhGlobal.ghDate "2025-03-31") && !(GhGlobal.ghDate "2025-03-32")
#guard (GhGlobal.ghDate "2025-04-30") && !(GhGlobal.ghDate "2025-04-31")
#guard (GhGlobal.ghDate "2025-05-31") && !(GhGlobal.ghDate "2025-05-32")
#guard (GhGlobal.ghDate "2025-06-30") && !(GhGlobal.ghDate "2025-06-31")
#guard (GhGlobal.ghDate "2025-07-31") && !(GhGlobal.ghDate "2025-07-32")
#guard (GhGlobal.ghDate "2025-08-31") && !(GhGlobal.ghDate "2025-08-32")
#guard (GhGlobal.ghDate "2025-09-30") && !(GhGlobal.ghDate "2025-09-31")
#guard (GhGlobal.ghDate "2025-10-31") && !(GhGlobal.ghDate "2025-10-32")
#guard (GhGlobal.ghDate "2025-11-30") && !(GhGlobal.ghDate "2025-11-31")
#guard (GhGlobal.ghDate "2025-12-31") && !(GhGlobal.ghDate "2025-12-32")
-- provenance: property (independent expected value: calendar, there is no month 13 and no day 0)
#guard !(GhGlobal.ghDate "2025-13-01") && !(GhGlobal.ghDate "2025-01-00")
-- B1 helper tests: end

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3, applied by B4; not the model's output)
-- provenance: statute (law/gh_gra_acts_page_2026-11-26.html: "egistration E-Commerce Digital Services Registration for Non-Resident E-Commerce Filing Corporate Income Tax Personal Income Tax VAT – Standard Rate (15%) NHIL/GETFund VAT – Flat Rate (3%) C", quoted): standard rate 15 % on a round base; a supply not listed for another rate (`.other`) of net 1,000,000 bears 150,000, and a tax-inclusive price of 1,150,000 holds 150,000
#guard GhGlobal.vatX.outputTax [{ good := .other, net := 1000000 }] == 150000
#guard GhGlobal.vatX.embedded { good := .other, amount := 1150000 } == 150000
-- B3 statute tests: end
