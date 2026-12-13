import BsGlobal.Sub
import BsGlobal.Model
import TaxKernel.Global2
import TaxKernel.WellFormed

/-!
# The Bahamas 2026: Value Added Tax (5111), builder B14 (research bs 1, reviewer R9, B)

PublishedVAT(Amendment)Act4/2026,assent23March,effective1April2026,ss1-4read.
SecondSchedulePartI(19)/PartII(10)/PartIII exemptlistedunpreparedfoodsuppliedby,
orimportedbyafoodstore. Thisisexemption,notzerorating. ReadPartIIIheadings10.01wheat
and10.06rice, 02.01fresh/chilledbovinemeat, and03.02fresh/chilledfish
(excludingfillets/other03.04fishmeat) are represented by explicitbasket
subfacts foodStoreUnpreparedWheat/Rice/Bovine0201/Fish0302. Also02.07poultry
(Heading01.05,fresh/chilled/frozen) and04.01milk/cream(notconcentrated,
noaddedsweetener) have explicitPoultry0207/Milk0401 subfacts. Headings07.01potatoes and07.02tomatoes (fresh/chilled)
have explicitPotatoes0701/Tomatoes0702 subfacts. Headings07.03alliums and07.04brassicas
(fresh/chilled) have explicitAlliums0703/Brassicas0704 subfacts. Unclassifiedfoodisnotassumedeligible; standard10% applies
afterAprilunlessqualificationisgiven. Earlyqualifiedfood5%is2025Act6(1)(b);unqualifiedfoodstandard10%.
Act19/2026ss1-5read; ordinaryfoodexemptionunchangedbythatAct. Otherlistgoods and
companysupplyeligibilityarenotcomputedwithoutmatchingfacts.
-/

namespace BsGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global AmerCommon BsGlobal BsGlobal.Consumption

def vat26 : Vat := { vat with classOf := fun gd => match gd with | .food => .exempt | _ => vat.classOf gd }

-- provenance: property (well-formedness of the parameter record)
theorem vat26_valid : TaxKernel.Global.Vat.wf vat26 = true := by decide

def vatOrdinary : Vat := { vat with classOf := fun gd =>
  match gd with | .food | .insurance | .education => .standard | _ => vat.classOf gd }

-- provenance: property (well-formedness of the parameter record)
theorem vatOrdinary_valid : TaxKernel.Global.Vat.wf vatOrdinary = true := by decide

def vatEarlyOrdinary : Vat :=
  { vat with classOf := fun gd =>
      if gd == .insurance || gd == .education then .standard else vat.classOf gd }

-- provenance: property (well-formedness of the parameter record)
theorem vatEarlyOrdinary_valid : TaxKernel.Global.Vat.wf vatEarlyOrdinary = true := by decide

def foodQualified (s : Spend) (x : SpendX) : Bool :=
  s.good == .food && [BsGlobal.BsSub.«foodStoreUnpreparedWheat», BsGlobal.BsSub.«foodStoreUnpreparedRice», BsGlobal.BsSub.«foodStoreUnpreparedBovine0201», BsGlobal.BsSub.«foodStoreUnpreparedFish0302», BsGlobal.BsSub.«foodStoreUnpreparedPoultry0207», BsGlobal.BsSub.«foodStoreUnpreparedMilk0401», BsGlobal.BsSub.«foodStoreUnpreparedPotatoes0701», BsGlobal.BsSub.«foodStoreUnpreparedTomatoes0702», BsGlobal.BsSub.«foodStoreUnpreparedAlliums0703», BsGlobal.BsSub.«foodStoreUnpreparedBrassicas0704»].contains (BsGlobal.BsSub.ofText x.sub)

/-! Official Acts No. 45 of 2025 ss. 1(3), 22(f), No. 4 of 2026 ss. 1(2), 2, 4:
from 1 April 2026 the Fourth Schedule's medical Part II is Part I, and s. 6(1)(b)
no longer requires sale unprepared in a food store. Before that date the older
condition is asserted by the explicit input sub fact. -/
def medicalQualified (s : Spend) (x : SpendX) (late : Bool) : Bool :=
  s.good == .medicines &&
    (BsGlobal.BsSub.ofText x.sub == BsGlobal.BsSub.«foodStoreUnpreparedMedicalPartII» ||
     (late && BsGlobal.BsSub.ofText x.sub == BsGlobal.BsSub.«medicalPartII»))

def ev26 : String := "PublishedVAT(Amendment)Act4/2026ss1(2),2,3,4:assent23March,effective1April; SecondSchedulePartI(19),II(10),III:listedunpreparedfoodby/importedbyafoodstore; wheat10.01/rice10.06/bovine02.01/fish03.02/poultry02.07/milk04.01/potatoes07.01/tomatoes07.02/alliums07.03/brassicas07.04read; standard10%VATAct6(1)(c)"

def vatEarly : Family :=
  vatFamily "Value Added Tax" vatEarlyOrdinary (vatStatute ++ "; 2026: 10 % unchanged; Fourth Schedule unprepared food 5 % to 31.3.2026 (" ++ ev26 ++ ")") .vat .central

def vatLate : Family :=
  { name := "Value Added Tax", covers := [.vat],
    run := fun _ g _ =>
      let items := consumptionX g
      let exemptItems := (items.filter fun sx => foodQualified sx.1 sx.2).map Prod.fst
      let ordinaryItems := (items.filter fun sx => !(foodQualified sx.1 sx.2)).map Prod.fst
      (if ordinaryItems.isEmpty then [] else [vatOrdinary.basketCharge ordinaryItems ev26]) ++
      (if exemptItems.isEmpty then [] else [vat26.basketCharge exemptItems ev26]) ++
      (if g.entity == .company && !g.company.sales.isEmpty then [vatOrdinary.businessCharge g.company (ev26 ++ "; companyfoodstoreeligibilitynotprovided:standardrate")] else []) }

def vatVersions : Dated Family := versions [((TaxKernel.Global.CalDay.ymd 2026 1 1), vatEarly), ((TaxKernel.Global.CalDay.ymd 2026 4 1), vatLate)]

/-- EachbasketdatecontrolstheApriltransition; undatedqualifiedbasketsarespreadacrosstheAprilboundary. -/
def foodPeriods26 : DatedVat :=
  { periods := [{ vat := vat, statute := ev26 ++ "; before 1 April 2026: 5 %" },
                { start := some (TaxKernel.Global.CalDay.ymd 2026 4 1), vat := vat26, statute := ev26 ++ "; from 1 April 2026: exempt" }] }

def medicalPeriods26 : DatedVat :=
  { periods := [{ vat := vatOrdinary, statute := ev26 ++ "; before 1 April 2026: ordinary 10 %" },
                { start := some (TaxKernel.Global.CalDay.ymd 2026 4 1), vat := BsGlobal.Consumption.vatMedical,
                  statute := ev26 ++ "; from 1 April 2026: listed medical 5 %" }] }

def vatByLine : Family :=
  { name := "Value Added Tax", covers := [.vat],
    run := fun a g p =>
      ((consumptionX g).flatMap fun sx =>
        let food := foodQualified sx.1 sx.2
        let medLate := sx.1.good == .medicines && BsGlobal.BsSub.ofText sx.2.sub == BsGlobal.BsSub.«medicalPartII»
        match dayOfYear? g.year sx.2.date.text with
        | none =>
          if food then foodPeriods26.basketChargesOf g.year [sx]
          else if medLate then medicalPeriods26.basketChargesOf g.year [sx]
          else if utilityAboveCap sx.1 sx.2 then
            [BsGlobal.Consumption.vatUtilityOrdinary.basketCharge [sx.1] utilityStatute]
          else if sx.1.good == .health then
            let v := if publicMedicalService sx.1 sx.2 || careFacilityExempt sx.1 sx.2
                     then vatOrdinary else BsGlobal.Consumption.vatHealthOrdinary
            [v.basketCharge [sx.1]
              (if careFacilityExempt sx.1 sx.2 then careStatute else healthStatute)]
          else if insuranceExempt sx.1 sx.2 then
            [vat.basketCharge [sx.1] insuranceStatute]
          else if financialExplicitFee sx.1 sx.2 then
            [vatFinancialOrdinary.basketCharge [sx.1] financialStatute]
          else if educationExempt sx.1 sx.2 then
            [vat.basketCharge [sx.1] educationStatute]
          else if daycareExempt sx.1 sx.2 then
            [vat.basketCharge [sx.1] daycareStatute]
          else if rentDwelling sx.1 sx.2 then
            [vat.basketCharge [sx.1] rentStatute]
          else if rentCommercial sx.1 sx.2 then
            [vatRentOrdinary.basketCharge [sx.1] rentStatute]
          else if aircraftServiceExempt sx.1 sx.2 then
            [vatSpecialServiceExempt.basketCharge [sx.1] aircraftServiceStatute]
          else if religiousServiceExempt sx.1 sx.2 then
            [vatSpecialServiceExempt.basketCharge [sx.1] religiousServiceStatute]
          else if charityServiceExempt sx.1 sx.2 then
            [vatSpecialServiceExempt.basketCharge [sx.1] charityServiceStatute]
          else if internationalPassengerSegment sx.1 sx.2 then
            [vatInternationalTransport.basketCharge [sx.1] internationalPassengerStatute]
          else if continuousInternationalDomesticPassengerSegment sx.1 sx.2 then
            [vatInternationalTransport.basketCharge [sx.1] continuousPassengerStatute]
          else if sx.1.good == .rent then []
          else
            let v := if medicalQualified sx.1 sx.2 true then BsGlobal.Consumption.vatMedical else vatOrdinary
            [v.basketCharge [sx.1] (ev26 ++ "; same rate throughout 2026")]
        | some day =>
          let late := decide (day ≥ startDay g.year "2026-04-01")
          let med := medicalQualified sx.1 sx.2 late
          let v := if utilityAboveCap sx.1 sx.2 then BsGlobal.Consumption.vatUtilityOrdinary
                   else if sx.1.good == .health then
                     (if publicMedicalService sx.1 sx.2 || careFacilityExempt sx.1 sx.2
                      then vatOrdinary else BsGlobal.Consumption.vatHealthOrdinary)
                   else if insuranceExempt sx.1 sx.2 then vat
                   else if financialExplicitFee sx.1 sx.2 then vatFinancialOrdinary
                   else if educationExempt sx.1 sx.2 then vat
                   else if daycareExempt sx.1 sx.2 then vat
                   else if rentCommercial sx.1 sx.2 then vatRentOrdinary
                   else if rentDwelling sx.1 sx.2 then vat
                   else if aircraftServiceExempt sx.1 sx.2 ||
                           religiousServiceExempt sx.1 sx.2 ||
                           charityServiceExempt sx.1 sx.2 then vatSpecialServiceExempt
                   else if internationalPassengerSegment sx.1 sx.2 ||
                           continuousInternationalDomesticPassengerSegment sx.1 sx.2 then
                     vatInternationalTransport
                   else if food then (if late then vat26 else vat)
                   else if med then BsGlobal.Consumption.vatMedical else vatOrdinary
          let statute := if utilityAboveCap sx.1 sx.2 then utilityStatute
            else if careFacilityExempt sx.1 sx.2 then careStatute
            else if sx.1.good == .health then healthStatute
            else if insuranceExempt sx.1 sx.2 then insuranceStatute
            else if financialExplicitFee sx.1 sx.2 then financialStatute
            else if educationExempt sx.1 sx.2 then educationStatute
            else if daycareExempt sx.1 sx.2 then daycareStatute
            else if rentCommercial sx.1 sx.2 || rentDwelling sx.1 sx.2 then rentStatute
            else if aircraftServiceExempt sx.1 sx.2 then aircraftServiceStatute
            else if religiousServiceExempt sx.1 sx.2 then religiousServiceStatute
            else if charityServiceExempt sx.1 sx.2 then charityServiceStatute
            else if internationalPassengerSegment sx.1 sx.2 then internationalPassengerStatute
            else if continuousInternationalDomesticPassengerSegment sx.1 sx.2 then continuousPassengerStatute
            else if med then
              "VAT (Amendment) (No. 2) Act 2025 ss. 1(3), 22(f): listed medical supplies 5 %; VAT (Amendment) Act 2026 ss. 2, 4: food-store condition removed from 1 April"
            else ev26
          if sx.1.good == .rent && !rentDwelling sx.1 sx.2 &&
             !rentCommercial sx.1 sx.2 then []
          else [v.basketCharge [sx.1] (statute ++ (if late then "; basketdatefrom1April" else "; basketdatebefore1April:2025Act6(1)(b)qualifiedfood5%"))]) ++
      (Family.dated "Value Added Tax" [.vat] vatVersions).run a { g with consumption := [] } p }

def families : List Family := [vatByLine]

def unsupported26 (g : CanonGlobal) : List String :=
  ((BsGlobal.Consumption.unsupported [] g).filter fun s =>
    !s.startsWith "food: " && !s.startsWith "medical: ") ++
  (if g.consumption.any fun s => s.good == .food then
    ["Food from1April2026:Act4/2026exemptswheat/rice/bovine02.01/fish03.02/poultry02.07/milk04.01/potatoes07.01/tomatoes07.02/alliums07.03/brassicas07.04onlywhenexplicitsubfoodStoreUnpreparedWheat/Rice/Bovine0201/Fish0302/Poultry0207/Milk0401/Potatoes0701/Tomatoes0702/Alliums0703/Brassicas0704confirmslistedunpreparedfoodby/importedbyafoodstore. Otherfoodswithouteligibilityfactsarestandard10%;earlyqualifiedfood5%under2025Act6(1)(b). OtherPartIIIfoodsandcompanyfoodstoreeligibilitynotcomputed."] else []) ++
  (if ((g.consumption.any fun s => s.good == .medicines) ||
       (g.company.sales.any fun s => s.good == .medicines) ||
       (g.company.inputs.any fun s => s.good == .medicines)) then
    ["Medical supplies: Act45/2025 FourthSchedulePartII 5% from1September2025. Before1April2026 explicit foodStoreUnpreparedMedicalPartII confirms old s6 conditions; from1April2026 Act4/2026 ss2,4 removes them and explicit medicalPartII confirms listing. Unclassified supplies use10%; eligible company supplies not computed."] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat26.embedded { good := .food, amount := 1050 } == 0
#guard vatOrdinary.embedded { good := .food, amount := 1100 } == 100
#guard foodQualified { good := .food, amount := 1100 } { sub := "foodStoreUnpreparedRice" }
#guard !foodQualified { good := .food, amount := 1100 } { sub := "domesticRawAgriculturalFood" }
#guard vat.embedded { good := .food, amount := 1050 } == 50
#guard vat26.embedded { good := .clothing, amount := 1100 } == 100
#guard vat26.embedded { good := .electricity, amount := 1100 } == 0
#guard vat26.embedded { good := .medicines, amount := 1100 } == 100
#guard medicalQualified { good := .medicines, amount := 1100 }
  { sub := BsGlobal.BsSub.«foodStoreUnpreparedMedicalPartII».text } false
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard !medicalQualified { good := .medicines, amount := 1100 }
  { sub := BsGlobal.BsSub.«medicalPartII».text } false
#guard medicalQualified { good := .medicines, amount := 1100 }
  { sub := BsGlobal.BsSub.«medicalPartII».text } true
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vatVersions.wellFormed

end BsGlobal.Y2026.Consumption
