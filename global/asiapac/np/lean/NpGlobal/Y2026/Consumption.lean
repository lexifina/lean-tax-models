import NpGlobal.Consumption
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import NpGlobal.FamilyIds

/-! Selected Nepal FA2083 VAT changes. Actualgazettepp2/23/24/26/37 read:
art55(1)(a) adds VAT7(1kha)5% for resident-platform ridesharing and finalconsumer
electricity; this subclause startsShrawan1/17July2026. Art55(10) replacesSchedule1
immediately14July: Group2electricity exemption onlyenergy-trader-to-trader supplies
and householdmonthly50units/customer. IRD2083bookletp7 explains householdexcess5%,
otherbusiness13%. The original13% generalrate is retained and qualified.
Tariffallocation above50units needs declaredtaxableamount/net; fullinvoice fallback
is explicit approximation. Registration/inputcredit rules are not settled here. -/

namespace NpGlobal.Y2026.ConsumptionRead
open TaxKernel TaxKernel.Global

def lineDate (g : CanonGlobal) (j : Lean.Json) : String :=
  TaxKernel.K.«date».str j ((g.str? "date").getD "")

def after14 (g : CanonGlobal) (j : Lean.Json) : Bool :=
  lineDate g j >= "2026-07-14" && lineDate g j <= "2026-12-31"

def after17 (g : CanonGlobal) (j : Lean.Json) : Bool :=
  lineDate g j >= "2026-07-17" && lineDate g j <= "2026-12-31"

def selectedRate? (g : CanonGlobal) (j : Lean.Json) (good : Good) : Option Int :=
  if good == .electricity && after14 g j then
    let purpose := TaxKernel.K.«npElectricityPurpose».str j
    if purpose == "resale" && TaxKernel.K.«npElectricitySellerTrader».bool j false &&
        TaxKernel.K.«npElectricityBuyerTrader».bool j false then some 0
    else if purpose == "household" && TaxKernel.K.«npElectricityMonthlyUnits».int j (-1) >= 0 then
      if TaxKernel.K.«npElectricityMonthlyUnits».int j <= 50 then some 0
      else some (if after17 g j then 500 else 1300)
    else if purpose == "business" then some 1300
    else none
  else if good == .transport && TaxKernel.K.«sub».str j == "rideSharing" &&
      TaxKernel.K.«npResidentOperator».bool j false && after17 g j then some 500
  else none

def vat : Vat :=
  { NpGlobal.Consumption.vat with
    reduced := 500
    classOf := fun good => if good == .electricity then .reduced else NpGlobal.Consumption.vat.classOf good }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def mappedGood (good : Good) (bp : Option Int) : Good :=
  match bp with
  | some 0 => .water
  | some 500 => .electricity
  | some _ => .other
  | none => if good == .electricity then .water else good

def spend (g : CanonGlobal) (s : Spend) (j : Lean.Json) : Spend :=
  let r := selectedRate? g j s.good
  let amount := if s.good == .electricity && TaxKernel.K.«npElectricityPurpose».str j == "household" &&
      TaxKernel.K.«npElectricityMonthlyUnits».int j (-1) > 50 && r.isSome then
      TaxKernel.K.«npElectricityTaxableAmount».int j s.amount else s.amount
  { s with good := mappedGood s.good r, amount := min (pos s.amount) (pos amount) }

def supply (g : CanonGlobal) (s : Supply) (j : Lean.Json) : Supply :=
  let r := selectedRate? g j s.good
  let net := if s.good == .electricity && TaxKernel.K.«npElectricityPurpose».str j == "household" &&
      TaxKernel.K.«npElectricityMonthlyUnits».int j (-1) > 50 && r.isSome then
      TaxKernel.K.«npElectricityTaxableNet».int j s.net else s.net
  { s with good := mappedGood s.good r, net := min (pos s.net) (pos net) }

def statute : String :=
  "FA2083 actualgazettepp2/23/24/26/37: art55(10) Schedule1Group2 trader-to-trader electricity and householdmonthly50units exempt from14July; art55(1)(a)/VAT7(1kha) qualifiedhouseholdexcess and resident-platformrideshare5% from17July. ActualIRD2083bookletp7 otherbusiness13%. Original13% standardrate and14-16July generalrate retained, carried forward, 2026 unverified. Declaredtaxableamount/net needed aboveexemptunits; fullinvoice fallback qualified. Supplierregistration/inputcredit/allocation not established."

def family : Family :=
  { name := "5111 Value added tax", id := some NpGlobal.FamilyIds.fam5111ValueAddedTax, covers := [.vat],
    run := fun _ g _ =>
      let xs := g.consumption.zipIdx.map fun (s, i) =>
        spend g s ((TaxKernel.K.«consumption».arr g.raw).toList.getD i Lean.Json.null)
      let cj := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Lean.Json.null
      let sales := g.company.sales.zipIdx.map fun (s, i) =>
        supply g s ((TaxKernel.K.«sales».arr cj).toList.getD i Lean.Json.null)
      let inputs := g.company.inputs.zipIdx.map fun (s, i) =>
        supply g s ((TaxKernel.K.«inputs».arr cj).toList.getD i Lean.Json.null)
      (if xs.isEmpty then [] else [vat.basketCharge xs statute]) ++
      (if g.entity == .company && !sales.isEmpty then
        [vat.businessCharge { g.company with sales := sales, inputs := inputs } statute] else []) }

def notes (g : CanonGlobal) : List String :=
  ["NP selectedVAT: electricity needs linepurpose household/business/resale; household monthlyunits and taxableamount above50units, resale bothseller/buyerenergytraders. Missingfacts/undatedlines retain prior exemption, carried forward, 2026 unverified. Quantity is not assumed monthlybillingquantity",
   "NP household electricity: declared npElectricityTaxableAmount (taxinclusive) or npElectricityTaxableNet covers onlycharge above50monthlyexemptunits; absentvalue uses fullinvoice proxy, qualified. No marginaltariffallocation established",
   "NP rideshare5% requires sub=rideSharing and declared npResidentOperator=true, perline date from17July; othertransport remains broadoldexemption, carried forward, 2026 unverified",
   "NP finalelectricitysupplier inputcredit prohibition is stated in actualIRD2083bookletp7, operativeVATRules text/commencement unread: genericinputcredit/prorata is retained unverified here. Registrationthreshold/otherSchedule1 categories and latermultiratenotices not verified"] ++
  NpGlobal.Consumption.unsupported [] g

-- provenance: statute (VAT Act 2052 s.7(1) as amended to FA 2082, IRD consolidation: "करको दर तेह्र प्रतिशतको एकल दर हुनेछ" (13 %);
--   FA 2083 s.55 (gazette p.23 OCR) new s.7(1kha): electricity supply to final consumers "पाँच प्रतिशतका दरले" (5 %)).
--   Tax-inclusive 154,923 = 137,100 x 1.13 -> VAT 17,823; 246,435 = 234,700 x 1.05 -> VAT 11,735.
#guard vat.embedded { good := .clothing, amount := 154923 } == 17823
#guard vat.embedded { good := .electricity, amount := 246435 } == 11735

end NpGlobal.Y2026.ConsumptionRead
