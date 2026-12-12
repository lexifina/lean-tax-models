import R4Common
import R4Common.K21
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Tanzania 2025: VAT (5111) — grade B; excise not modelled

Source: Value Added Tax Act Cap. 148 (registry fetch `global/registry/afm_data/fetch/TZ/tz_vat.pdf.txt`): s. 5 (1)
"… the value added tax rate, which shall be eighteen percent" (Act No. 2 of 2016 s. 91); (2) "Where the supply or
import is zero-rated, the value added tax rate shall be zero percent". The Schedule of exempt supplies was not read
(OCR watermark noise): every basket line at 18 %. Finance Act 2025 s. 124 adds s. 5 (5) (supplies to withholding agents: 18 %,
of which the agent withholds 3 % on goods and 6 % on services) and s. 5 (6) (16 % for unregistered buyers paying through a bank or an
approved electronic system, from 1 September 2025, eligible persons by public notice): the payment method is not an input, 18 % kept
all year (twentieth pass).

Excise (Cap. 147 R.E. 2023 Fourth Schedule, `global/registry/afm_data/fetch/TZ/tz_exc.pdf.txt`, TRA's print of the Act): the table prints two rate columns per line (e.g.
non-alcoholic beer "Tshs. 561.00 per litre | Tshs. 673.20 per litre") and the Finance Act 2025 (from 1 July 2025)
re-rates many headings; which column and which half-year apply was not settled: not modelled (`unsupported`).
-/

namespace TzGlobal
open TaxKernel TaxKernel.Global

def vatT : Vat := { name := "Value Added Tax", standard := 1800 }

-- provenance: property (well-formedness of the parameter record)
theorem vatT_valid : TaxKernel.Global.Vat.wf vatT = true := by decide

def vatLegacy : Family := R4.vatFamily vatT "VAT Act Cap. 148 s. 5 (1) (18 %); exempt schedule not read"

/-- TanzaniaVATCap148RE2023ss5-6/ScheduleI,FA2024s110,FA2025ss2/124/135;qualifiedMainland2025;cashhousehold/registeredbuyer;credits-registrationthreshold-16percentnoticeunpriced. Sources: https://www.tra.go.tz/images/uploads/acts/The_Value_Added_Tax_Act.pdf https://www.tra.go.tz/images/uploads/acts/THE_FINANCE_ACT%2C_2025.pdf https://www.tra.go.tz/images/uploads/acts/Finance_Act_2024_%281%29.pdf -/
def tzDate (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2025" && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

def tzLineDate (line : Lean.Json) (g : CanonGlobal) : String :=
  let date := TaxKernel.K.«date».str line
  if date == "" then TaxKernel.K.«date».str g.raw else date

def tzRate (good : Good) (sub date : String) : Option Int :=
  match good, sub with
  | .other, "tzOrdinaryDomestic" => some 1800 -- 5
  | .food, "tzUnprocessedListedVegetables" => some 0 -- ScheduleI3.11
  | .food, "tzProcessedConfectionery" => some 1800 -- 5
  | .food, "tzPasteurisedCowMilk" => some 0 -- ScheduleI3.8
  | .food, "tzWheatMaizeFlour" => some 0 -- ScheduleI3.17-18
  | .food, "tzLocalDoubleRefinedOilLocalSeeds" => some 0 -- ScheduleI27/FA2024s110/FA2025s135
  | .medicines, "tzMinisterApprovedEssentialMedicine" => some 0 -- ScheduleI7.1
  | .books, "tzPrintedBook" => some 0 -- ScheduleI9.2
  | .newspapers, "tzLocalLicensedPrintedNewspaper" => some 0 -- ScheduleI9.3/FA2025s135
  | .newspapers, "tzForeignPrintedNewspaperDomesticSale" => some (if date < "2025-07-01" then 0 else 1800) -- ScheduleI9.3/FA2025s135
  | .health, "tzApprovedInstitutionRegisteredHealthcare" => some 0 -- ScheduleI10.1
  | .health, "tzNonqualifyingWellnessService" => some 1800 -- 5
  | .education, "tzMinisterApprovedEducation" => some 0 -- ScheduleI12
  | .education, "tzNonapprovedCommercialTraining" => some 1800 -- 5
  | .rent, "tzResidentialOccupancy" => some 0 -- ScheduleI11.2
  | .rent, "tzCommercialOfficeRent" => some 1800 -- 5
  | .insurance, "tzLifeHealthInsurance" => some 0 -- ScheduleI13.3
  | .insurance, "tzNonlifePropertyInsurance" => some 1800 -- 5
  | .insurance, "tzReinsurance" => some (if date < "2025-07-01" then 1800 else 0) -- FA2025s135/ScheduleI13.7
  | .financial, "tzFeeBasedFinancialService" => some 1800 -- ScheduleI13.1exception/5
  | .water, "tzUnpackagedWater" => some 0 -- ScheduleI16
  | .water, "tzBottledWater" => some 1800 -- ScheduleI16exception/5
  | .transport, "tzPublicBusPassengerFare" => some 0 -- ScheduleI17
  | .transport, "tzTaxiFare" => some 1800 -- ScheduleI17exception/5
  | .transport, "tzScheduledAirPassengerFare" => some 0 -- ScheduleI17
  | .other, "tzFuneralServices" => some 0 -- ScheduleI19
  | .other, "tzSolarPanel" => some 0 -- ScheduleI21
  | .water, "tzWaterAuthoritySewerage" => some 0 -- FA2024s110ScheduleI34
  | _, _ => none

def tzBasketActive (g : CanonGlobal) : Bool :=
  (TaxKernel.K.«consumption».arr g.raw).any (fun line => (TaxKernel.K.«sub».str line).startsWith "tz")

def tzBasketAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.consumption.zipIdx.map fun (s,i) => do
    let line := (raw[i]?).getD Lean.Json.null
    let rate ← tzRate s.good (TaxKernel.K.«sub».str line) (tzLineDate line g)
    if !tzDate (tzLineDate line g) || s.amount < 0 || TaxKernel.K.«imported».bool line false
      || !TaxKernel.K.«vatPaidCash».bool line false || !TaxKernel.K.«vatMainlandDomestic».bool line false then none
    else some (divR .down (s.amount * rate) (10000 + rate))

def tzBasketReady (g : CanonGlobal) : Bool :=
  g.year == 2025 && tzDate (TaxKernel.K.«date».str g.raw) && (tzBasketAmounts g).all (·.isSome)

def tzBusinessActive (g : CanonGlobal) : Bool :=
  TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name) == "tzRegistered2025"

def tzBusinessAmounts (g : CanonGlobal) : List (Option Int) :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let raw := TaxKernel.K.«sales».arr co
  g.company.sales.zipIdx.map fun (s,i) => do
    let line := (raw[i]?).getD Lean.Json.null
    let rate ← tzRate s.good (TaxKernel.K.«sub».str line) (tzLineDate line g)
    if s.exported || s.net < 0 || !tzDate (tzLineDate line g) then none
    else some (divR .down (s.net * rate) 10000)

def tzBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  g.year == 2025 && tzDate (TaxKernel.K.«date».str g.raw)
  && TaxKernel.K.«vatDomesticResident».bool co false && TaxKernel.K.«vatLiabilityEstablished».bool co false
  && TaxKernel.K.«vatMainlandDomestic».bool co false && TaxKernel.K.«vatBuyerRegistered».bool co false
  && TaxKernel.K.«vatNoWithholding».bool co false
  && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
  && (tzBusinessAmounts g).all (·.isSome)

def tzStatute : String := "TanzaniaVATCap148RE2023ss5-6/ScheduleI,FA2024s110,FA2025ss2/124/135;qualifiedMainland2025;cashhousehold/registeredbuyer;credits-registrationthreshold-16percentnoticeunpriced https://www.tra.go.tz/images/uploads/acts/The_Value_Added_Tax_Act.pdf https://www.tra.go.tz/images/uploads/acts/THE_FINANCE_ACT%2C_2025.pdf https://www.tra.go.tz/images/uploads/acts/Finance_Act_2024_%281%29.pdf"

def tzCharges (g : CanonGlobal) : List Charge :=
  (if tzBasketReady g && !g.consumption.isEmpty then
    [charge .vat vatT.name (isum (g.consumption.map (·.amount))) id
      (fun _ => isum ((tzBasketAmounts g).map (·.getD 0)))
      (event := "basket") (bearer := .consumer) (statute := tzStatute)] else []) ++
  (if g.entity == .company && tzBusinessReady g && !g.company.sales.isEmpty then
    [charge .vat vatT.name (isum (g.company.sales.map (·.net))) id
      (fun _ => isum ((tzBusinessAmounts g).map (·.getD 0)))
      (event := "supplies") (bearer := .consumer) (statute := tzStatute)] else [])

def vat : Family :=
  { name := vatLegacy.name, covers := vatLegacy.covers, run := fun es g rs =>
      let old := vatLegacy.run es g rs
      (old.filter (fun c => (c.event == "basket" && !tzBasketActive g) ||
        (c.event == "supplies" && !tzBusinessActive g))) ++
      ((tzCharges g).filter (fun c => (c.event == "basket" && tzBasketActive g) ||
        (c.event == "supplies" && tzBusinessActive g))) }

def consumptionNotesLegacy (g : CanonGlobal) : List String :=
  (if g.consumption.isEmpty then [] else
    ["VAT Act Cap. 148 Schedule (exemptions) not read: every basket line at 18 %",
     "fuel levies (Road and Fuel Tolls Act): not modelled",
     "VAT Act Cap. 148 s. 5 (6) (added by FA 2025 s. 124, in operation 1 September 2025): 16 % on standard-rated supplies to an unregistered person who pays through a bank or an electronic payment system approved by the Commissioner General, the persons eligible and the manner by public notice (not held); the payment method is not an input: 18 % applied to every line"])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vatT.embedded { good := .food, amount := 11800 } == 1800


/-! Excise (5121), beer made from malt (HS 2203.00): Finance Act 2025 (No. 11) amending the Fourth Schedule to the
Excise (Management and Tariff) Act Cap. 147: "Beer made from malt ... Made from wholly or partially Imported Barley
Tshs. 918.00 per litre [old] Tshs. 928.00 per litre [new] ... Imported TZS. 963.90 per litre [old] TZS. 973.90 per
litre [new]" (100 % locally grown barley: 620.00 / 630.00). The new rates apply from 1 July 2025: kernel 2.1 dated
rules, an undated basket line is split by days. Local beer is taken as brewed from imported or partly imported
barley. -/
def beerRules : List ExciseRule :=
  [{ good := .beer, name := "Excise duty (beer, local)", perUnitNum := 918, imported := some false, validTo := "2025-07-01", statute := "Cap. 147 Fourth Schedule 2203.00 (Tshs 918/l to 30 June 2025, FA 2025 old rate)" },
   { good := .beer, name := "Excise duty (beer, local)", perUnitNum := 928, imported := some false, validFrom := "2025-07-01", statute := "Cap. 147 Fourth Schedule 2203.00 as amended by FA 2025 (Tshs 928/l from 1 July 2025)" },
   { good := .beer, name := "Excise duty (beer, imported)", perUnitNum := 96390, perUnitDen := 100, imported := some true, validTo := "2025-07-01", statute := "Cap. 147 Fourth Schedule 2203.00 (Tshs 963.90/l to 30 June 2025)" },
   { good := .beer, name := "Excise duty (beer, imported)", perUnitNum := 97390, perUnitDen := 100, imported := some true, validFrom := "2025-07-01", statute := "Cap. 147 Fourth Schedule 2203.00 as amended by FA 2025 (Tshs 973.90/l from 1 July 2025)" },
   { good := .spirits, name := "Excise duty (spirits)", perUnitNum := 438606, perUnitDen := 100, validTo := "2025-07-01", statute := "Cap. 147 Fourth Schedule 2208.30-2208.70 (whisky, rum, gin, vodka, liqueurs: Tshs 4,386.06/l, FA 2025 old rate)" },
   { good := .spirits, name := "Excise duty (spirits)", perUnitNum := 441106, perUnitDen := 100, validFrom := "2025-07-01", statute := "Cap. 147 Fourth Schedule 2208.30-2208.70 as amended by FA 2025 (Tshs 4,411.06/l from 1 July 2025)" },
   { good := .nonAlcoholic, name := "Excise duty (sweetened / flavoured waters)", perUnitNum := 6710, perUnitDen := 100, statute := "Cap. 147 R.E. 2023 Fourth Schedule 2202.10.00 (Tshs 67.10/l, local and imported; not amended by FA 2024 or FA 2025)" },
   { good := .wine, name := "Excise duty (wine, domestic grapes > 75 %)", perUnitNum := 200, imported := some false, validTo := "2025-07-01", statute := "Cap. 147 R.E. 2023 Fourth Schedule 2204.21.00 (Tshs 200/l to 30 June 2025)" },
   { good := .wine, name := "Excise duty (wine, domestic grapes > 75 %)", perUnitNum := 215, imported := some false, validFrom := "2025-07-01", statute := "Cap. 147 Fourth Schedule 2204.21.00 as substituted by FA 2025 (Tshs 215/l from 1 July 2025)" },
   { good := .wine, name := "Excise duty (wine, other)", perUnitNum := 5600, imported := some true, validTo := "2025-07-01", statute := "Cap. 147 R.E. 2023 Fourth Schedule 2204.21.00 other (Tshs 5,600/l to 30 June 2025)" },
   { good := .wine, name := "Excise duty (wine, other)", perUnitNum := 5615, imported := some true, validFrom := "2025-07-01", statute := "Cap. 147 Fourth Schedule 2204.21.00 other, as substituted by FA 2025 (Tshs 5,615/l from 1 July 2025)" },
   { good := .cigarettes, name := "Excise duty (cigarettes, filter, domestic tobacco > 75 %)", perUnitNum := 3531, perUnitDen := 100, imported := some false, statute := "Cap. 147 R.E. 2023 Fourth Schedule 2402.20.10 (Tshs 35,310 per mille; FA 2024 only adds the words 'Locally produced', FA 2025 does not amend it)" },
   { good := .cigarettes, name := "Excise duty (cigarettes, other)", perUnitNum := 670761, perUnitDen := 10000, imported := some true, statute := "Cap. 147 R.E. 2023 Fourth Schedule 2402.20.10 other (Tshs 67,076.10 per mille)" },
   { good := .petrol, name := "Excise duty (motor spirit)", perUnitNum := 379, statute := "Cap. 147 R.E. 2023 Fourth Schedule 2710.12.10 (Tshs 379/l; not amended by FA 2024-2025)" },
   { good := .diesel, name := "Excise duty (gas oil)", perUnitNum := 255, statute := "Cap. 147 R.E. 2023 Fourth Schedule 2710.19.31 (Tshs 255/l; not amended by FA 2024-2025)" }]

/-- Finance Act 11/2025 s.2 and Part VIII, Fourth Schedule HS2203/2204/2208.
Official Ministry of Finance gazette, https://www.mof.go.tz/ ; held
world/B10-anglophone-africa/tz/law/THE_FINANCE_ACT_2025.txt.
The explicit sub-category states ingredients and production, independently of origin. -/
def classifiedRule (good : Good) (sub : String) (rate : Int) (den : Int := 1)
    (maxAbv : Int := 100000) : ExciseRule :=
  { good, sub, name := "Excise duty (classified domestic product)", imported := some false,
    perUnitNum := rate, perUnitDen := den, maxAbvBp := maxAbv,
    validFrom := "2025-07-01", validTo := "2026-01-01",
    statute := "Finance Act 11/2025 Part VIII, Fourth Schedule HS2203/2204/2208 (effective1July2025)" }

def classifiedRules : List ExciseRule :=
  [classifiedRule .beer "localBarley100" 630,
   classifiedRule .beer "importedBarley" 928,
   classifiedRule .wine "domesticGrapesOver75" 215,
   classifiedRule .wine "otherGrapes" 5615,
   classifiedRule .spirits "localVodka" 4003,
   classifiedRule .spirits "localVodkaReadyToDrink" 249145 100 700,
   classifiedRule .spirits "localGrapeMarc" 565]

def excise : Family :=
  { exciseRuleFamily "excise duty (Cap. 147 Fourth Schedule, FA 2025)" beerRules with
    run := fun _ g _ => (consumptionX g).flatMap fun (s, x) =>
      let cs := if g.year == 2025 && x.date >= "2025-07-01" && x.date < "2026-01-01"
                then classifiedRules.filter (·.appliesTo g.year s x) else []
      let rs := if cs.isEmpty then beerRules.filter (·.appliesTo g.year s x) else cs
      rs.map (·.toCharge g.year s x) }


def excT1 : CanonGlobal := { id := "x", household := { id := "x" }, consumption := [{ good := .beer, amount := 0, quantity := 1000000 }] }
-- 1 000 litres of local beer bought over the year: two dated charges (181 days at 918, 184 at 928), between the two rates
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges beerRules excT1).length == 2
#guard let t := ((exciseRuleCharges beerRules excT1).map (·.due)).foldl (· + ·) 0; 918000 ≤ t && t ≤ 928000

def excT2 : CanonGlobal := { id := "x", household := { id := "x" }, consumption := [{ good := .spirits, amount := 0, quantity := 1000000, abvBp := 4000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard let t := ((exciseRuleCharges beerRules excT2).map (·.due)).foldl (· + ·) 0; 4386060 ≤ t && t ≤ 4411060

-- the other goods' printed rates: 1 000 l of soft drinks, 1 000 l of local wine (half a year at 200, half at 215),
-- 1 000 local filter cigarettes, 1 000 l of petrol and of diesel
def excT3 : CanonGlobal := { id := "x", household := { id := "x" }, consumption := [{ good := .nonAlcoholic, amount := 0, quantity := 1000000 }, { good := .cigarettes, amount := 0, quantity := 1000000 }, { good := .petrol, amount := 0, quantity := 1000000 }, { good := .diesel, amount := 0, quantity := 1000000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((exciseRuleCharges beerRules excT3).map (·.due)) == [67100, 35310, 379000, 255000]
def excT4 : CanonGlobal := { id := "x", household := { id := "x" }, consumption := [{ good := .wine, amount := 0, quantity := 1000000, abvBp := 1200 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard let t := ((exciseRuleCharges beerRules excT4).map (·.due)).foldl (· + ·) 0; 200000 ≤ t && t ≤ 215000

def consumptionNotes (g : CanonGlobal) : List String :=
  (if (tzBasketActive g && !tzBasketReady g) ||
      (tzBusinessActive g && !g.company.sales.isEmpty && !tzBusinessReady g) then
    ["5111 grade C: qualified Mainland2025 category/date, cash household price or registered business buyer/no withholding, and established supplier liability required; credits/imports/registration threshold/16percent public notice unpriced"] else []) ++
  (consumptionNotesLegacy g).filter (fun n => !(tzBasketActive g && tzBasketReady g &&
    (n.startsWith "VAT Act Cap. 148 Schedule" || n.startsWith "VAT Act Cap. 148 s. 5 (6)")))

end TzGlobal


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: Gregorian calendar, 2025 is not a leap year; month lengths 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31; dates are YYYY-MM-DD as the input schema documents)
#guard (TzGlobal.tzDate "2025-01-31") && !(TzGlobal.tzDate "2025-01-32")
#guard (TzGlobal.tzDate "2025-02-28") && !(TzGlobal.tzDate "2025-02-29")
#guard (TzGlobal.tzDate "2025-03-31") && !(TzGlobal.tzDate "2025-03-32")
#guard (TzGlobal.tzDate "2025-04-30") && !(TzGlobal.tzDate "2025-04-31")
#guard (TzGlobal.tzDate "2025-05-31") && !(TzGlobal.tzDate "2025-05-32")
#guard (TzGlobal.tzDate "2025-06-30") && !(TzGlobal.tzDate "2025-06-31")
#guard (TzGlobal.tzDate "2025-07-31") && !(TzGlobal.tzDate "2025-07-32")
#guard (TzGlobal.tzDate "2025-08-31") && !(TzGlobal.tzDate "2025-08-32")
#guard (TzGlobal.tzDate "2025-09-30") && !(TzGlobal.tzDate "2025-09-31")
#guard (TzGlobal.tzDate "2025-10-31") && !(TzGlobal.tzDate "2025-10-32")
#guard (TzGlobal.tzDate "2025-11-30") && !(TzGlobal.tzDate "2025-11-31")
#guard (TzGlobal.tzDate "2025-12-31") && !(TzGlobal.tzDate "2025-12-32")
-- provenance: property (independent expected value: calendar, there is no month 13 and no day 0)
#guard !(TzGlobal.tzDate "2025-13-01") && !(TzGlobal.tzDate "2025-01-00")
-- B1 helper tests: end
