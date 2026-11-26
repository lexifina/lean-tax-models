import BsGlobal.Model
import TaxKernel.Global2

/-!
# The Bahamas 2026: Value Added Tax (5111)

PublishedVAT(Amendment)Act4/2026,assent23March,effective1April2026,ss1-4read.
SecondSchedulePartI(19)/PartII(10)/PartIII exemptlistedunpreparedfoodsuppliedby,
orimportedbyafoodstore. Thisisexemption,notzerorating. ReadPartIIIheadings10.01wheat
and10.06rice are represented by explicitbasket subfacts foodStoreUnpreparedWheat
andfoodStoreUnpreparedRice. Unclassifiedfoodisnotassumedeligible; standard10% applies
afterAprilunlessqualificationisgiven. Earlyqualifiedfood5%is2025Act6(1)(b);unqualifiedfoodstandard10%.
Act19/2026ss1-5read; ordinaryfoodexemptionunchangedbythatAct. Otherlistgoods and
companysupplyeligibilityarenotcomputedwithoutmatchingfacts.
-/

namespace BsGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global AmerCommon BsGlobal BsGlobal.Consumption

def vat26 : Vat := { vat with classOf := fun gd => match gd with | .food => .exempt | _ => vat.classOf gd }

def vatOrdinary : Vat := { vat with classOf := fun gd => match gd with | .food => .standard | _ => vat.classOf gd }

def foodQualified (s : Spend) (x : SpendX) : Bool :=
  s.good == .food && ["foodStoreUnpreparedWheat", "foodStoreUnpreparedRice"].contains x.sub

def ev26 : String := "PublishedVAT(Amendment)Act4/2026ss1(2),2,3,4:assent23March,effective1April; SecondSchedulePartI(19),II(10),III:listedunpreparedfoodby/importedbyafoodstore; wheat10.01/rice10.06read; standard10%VATAct6(1)(c)"

def vatEarly : Family :=
  vatFamily "Value Added Tax" vat (vatStatute ++ "; 2026: 10 % unchanged; Fourth Schedule unprepared food 5 % to 31.3.2026 (" ++ ev26 ++ ")") .vat .central

def vatLate : Family :=
  { name := "Value Added Tax", covers := [.vat],
    run := fun _ g _ =>
      let items := consumptionX g
      let exemptItems := (items.filter fun sx => foodQualified sx.1 sx.2).map Prod.fst
      let ordinaryItems := (items.filter fun sx => !(foodQualified sx.1 sx.2)).map Prod.fst
      (if ordinaryItems.isEmpty then [] else [vatOrdinary.basketCharge ordinaryItems ev26]) ++
      (if exemptItems.isEmpty then [] else [vat26.basketCharge exemptItems ev26]) ++
      (if g.entity == .company && !g.company.sales.isEmpty then [vatOrdinary.businessCharge g.company (ev26 ++ "; companyfoodstoreeligibilitynotprovided:standardrate")] else []) }

def vatVersions : Dated Family := versions [("2026-01-01", vatEarly), ("2026-04-01", vatLate)]

/-- EachbasketdatecontrolstheApriltransition; undatedbasketsretainJuly1assumption. -/
def vatByLine : Family :=
  { name := "Value Added Tax", covers := [.vat],
    run := fun a g p =>
      ((consumptionX g).map fun sx =>
        let late := (dayOfYear? g.year sx.2.date).getD 181 ≥ startDay g.year "2026-04-01"
        let v := if foodQualified sx.1 sx.2 then (if late then vat26 else vat) else vatOrdinary
        v.basketCharge [sx.1] (ev26 ++ (if late then "; basketdatefrom1April" else "; basketdatebefore1April:2025Act6(1)(b)qualifiedfood5%"))) ++
      (Family.dated "Value Added Tax" [.vat] vatVersions).run a { g with consumption := [] } p }

def families : List Family := [vatByLine]

def unsupported26 (g : CanonGlobal) : List String :=
  ((BsGlobal.Consumption.unsupported [] g).filter fun s => !s.startsWith "food: ") ++
  (if g.consumption.any fun s => s.good == .food then
    ["Food from1April2026:Act4/2026exemptswheat/riceonlywhenexplicitsubfoodStoreUnpreparedWheat/Riceconfirmslistedunpreparedfoodby/importedbyafoodstore. Otherfoodswithouteligibilityfactsarestandard10%;earlyqualifiedfood5%under2025Act6(1)(b). OtherPartIIIfoodsandcompanyfoodstoreeligibilitynotcomputed."] else [])

#guard vat26.embedded { good := .food, amount := 1050 } == 0
#guard vatOrdinary.embedded { good := .food, amount := 1100 } == 100
#guard foodQualified { good := .food, amount := 1100 } { sub := "foodStoreUnpreparedRice" }
#guard !foodQualified { good := .food, amount := 1100 } { sub := "domesticRawAgriculturalFood" }
#guard vat.embedded { good := .food, amount := 1050 } == 50
#guard vat26.embedded { good := .clothing, amount := 1100 } == 100
#guard vat26.embedded { good := .electricity, amount := 1100 } == 0
#guard vat26.embedded { good := .medicines, amount := 1100 } == 100
#guard vatVersions.wellFormed

end BsGlobal.Y2026.Consumption
