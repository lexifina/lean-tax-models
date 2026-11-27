import R4Common

/-!
# Kenya 2025: VAT (5111) and excise duty (5121)

Sources (Kenya Law consolidations at 2025-07-01, archived by the registry):
* **VAT Act No. 35 of 2013**: s. 5 (2) "The rate of tax shall
  be— (a) in the case of a zero-rated supply, zero per cent; … (b) in any other case, sixteen per cent of the taxable
  value". First Schedule (exempt supplies): medicaments (heading 3003-3004), "Supply by way of sale, renting, leasing,
  hiring, letting of land or residential premises", "financial services", "Insurance and reinsurance services",
  "Transportation of passengers by any means of conveyance excluding international air transport", unprocessed milk,
  eggs and vegetables. Second Schedule (zero-rated): "27. Liquefied Petroleum Gas" (Act No. 4 of 2023, s. 38).
* **Excise Duty Act No. 23 of 2015**, First Schedule: "Beer, Cider, … of alcoholic strength
  not exceeding 6% KSh. 22.50 per centilitre of pure alcohol"; "Wines including fortified wines … KSh. 22.50 per
  centilitre of pure alcohol"; "Spirits of undenatured ethyl alcohol; spirits liqueurs and other spirituous beverages of
  alcoholic strength exceeding 6% KSh. 10 per centilitre of pure alcohol" (as printed); "Cigarette with filters …
  KSh. 4,100 per mille"; "Bottled or similarly packaged waters and other non-alcoholic beverages, not including fruit
  or vegetable juices. Shs. 6.41 per litre"; "2710.12.20 Motor Spirit (gasoline) premium per 1000 litres @ 20degC
  21,953.02"; "2710.19.31 Gas oil (automotive …) per 1000 litres @ 20degC 11,370.99". Specific rates only: no base
  question.
-/

namespace KeGlobal
open TaxKernel TaxKernel.Global

def vatK : Vat :=
  { name := "Value Added Tax", standard := 1600,
    classOf := fun gd => match gd with
      | .gas => .zero
      | .medicines | .rent | .financial | .insurance | .transport => .exempt
      | _ => .standard }

/-- OfficialKenyaLaw2025consolidation: VAT5/34/36 andFirstSchedulePartII.
Qualifiedordinarydomesticregisteredprovider16%orlistedexemptservice. Both
actualandexpected12monthtaxablesuppliesstrictlybelow5m,nopriorliability/no
voluntaryregistrationforunregisteredstatus. Effectivecrossings,inputcredits,
imports/exports/digitalnonresidentsandotherleviesremainoutside this path. -/
def keDate (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2025" && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

def keLineDate (raw : Lean.Json) (g : CanonGlobal) : String :=
  let date := strField raw "date"
  if date == "" then strField g.raw "date" else date

def keRate (good : Good) (sub : String) : Option Int :=
  match good, sub with
  | .other, "keOrdinaryDomestic" => some 1600
  | .health, "keMedicalServices" => some 0
  | .health, "keDentalServices" => some 0
  | .health, "keVeterinaryServices" => some 0
  | .education, "keSchoolEducation" => some 0
  | .education, "keTechnicalCollegeUniversity" => some 0
  | .education, "keBusinessTrainingConsultancy" => some 1600
  | .rent, "keResidentialPremises" => some 0
  | .rent, "keCommercialPremises" => some 1600
  | .rent, "kePrivateCarPark" => some 1600
  | .transport, "keDomesticPassengerNotChartered" => some 0
  | .transport, "keDomesticRoadCharter" => some 1600
  | .financial, "keCreditAdvance" => some 0
  | .financial, "keCashCarriageCountingService" => some 1600
  | .insurance, "keInsuranceReinsurance" => some 0
  | .insurance, "keActuarialService" => some 1600
  | .insurance, "keInsuranceAssessment" => some 1600
  | .restaurants, "keApprovedInstitutionCanteen" => some 0
  | .restaurants, "keEmployerStaffCanteen" => some 0
  | .restaurants, "keOrdinaryRestaurant" => some 1600
  | .hotels, "keOrdinaryHotel" => some 1600
  | .recreation, "keApprovedSchoolLearningPerformance" => some 0
  | .recreation, "keOrdinaryCommercialPerformance" => some 1600
  | _, _ => none

def keDue (good : Good) (raw : Lean.Json) (date : String) (value : Int) (inclusive : Bool) : Option Int :=
  if !keDate date || value < 0 then none else
  do
    let bp ← keRate good (strField raw "sub")
    some (divR .down (value*bp) (if inclusive then BP+bp else BP))

def keScopedStatute : String := "KenyaVATAct35/2013ss5/34/36,FirstSchedulePartII1/2/3/4/7/8/12/13;qualifieddomestic16percent/exemptservicesandregistration; https://new.kenyalaw.org/akn/ke/act/2013/35/eng@2025-07-01"

def keBasketActive (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (_,x) => x.sub.startsWith "ke"

def keBasketAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := arrField g.raw "consumption"
  g.consumption.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    keDue s.good line (keLineDate line g) s.amount true

def keBasketReady (g : CanonGlobal) : Bool :=
  g.year == 2025 && keDate (strField g.raw "date")
  && (consumptionX g).all (fun (s,x) => s.amount >= 0 && !x.imported)
  && (keBasketAmounts g).all (·.isSome)

def keBasket (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty then [] else
  if !keBasketActive g then
    [vatK.basketCharge g.consumption "VAT Act 2013 s. 5 (2) (16 %); First Schedule (exempt), Second Schedule para 27 (LPG zero-rated)"]
  else if !keBasketReady g then [] else
    [charge .vat vatK.name (isum (g.consumption.map (·.amount))) id
      (fun _ => isum ((keBasketAmounts g).map (·.getD 0)))
      (event := "basket") (bearer := .consumer) (statute := keScopedStatute)]

def keRegime (g : CanonGlobal) : String := strField (g.raw.getObjValD "company") "vatRegime"
def keBusinessActive (g : CanonGlobal) : Bool := (keRegime g).startsWith "ke"

def keBusinessAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := arrField (g.raw.getObjValD "company") "sales"
  g.company.sales.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    keDue s.good line (keLineDate line g) s.net false

def keSmallReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD "company"
  let net := isum (g.company.sales.map (·.net))
  let total := intField co "vatPrevious12MonthTaxableSupplies" (-1)
  let expected := intField co "vatNext12MonthTaxableSupplies" (-1)
  keRegime g == "keUnregistered2025" && total >= net && total >= 0 && total < 5000000
  && expected >= net && expected >= 0 && expected < 5000000
  && boolField co "vatOrdinaryCorporation" false
  && boolField co "vatNoPriorRegistrationLiability" false
  && boolField co "vatNoVoluntaryRegistration" false
  && (arrField co "sales").all (fun line => strField line "good" == "other" && strField line "sub" == "keOrdinaryDomestic")

def keBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD "company"
  g.year == 2025 && keDate (strField g.raw "date")
  && (keRegime g == "keRegistered2025" || keSmallReady g)
  && boolField co "vatDomesticResident" false
  && g.company.inputs.isEmpty && intField co "inputVat" 0 == 0
  && g.company.sales.all (fun s => s.net >= 0 && !s.exported)
  && (keBusinessAmounts g).all (·.isSome)

def keBusiness (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty then [] else
  if !keBusinessActive g then [] else
  if !keBusinessReady g then [] else
  [charge .vat vatK.name (isum (g.company.sales.map (·.net))) id
    (fun _ => if keSmallReady g then 0 else isum ((keBusinessAmounts g).map (·.getD 0)))
    (event := "supplies") (bearer := .consumer) (statute := keScopedStatute)]

def vat : Family :=
  { (R4.vatFamily vatK "VAT Act 2013 s. 5 (2) (16 %); First Schedule (exempt), Second Schedule para 27 (LPG zero-rated)") with
    run := fun _ g _ => keBasket g ++ keBusiness g }

def excises : List R4.Exc :=
  [ { good := .beer, name := "Excise duty (beer)", perUnitNum := 2250, onPureAlcohol := true, maxAbvBp := 600,
      statute := "Excise Duty Act First Schedule (KSh 22.50 per cl of pure alcohol)" },
    { good := .wine, name := "Excise duty (wines)", perUnitNum := 2250, onPureAlcohol := true,
      statute := "Excise Duty Act First Schedule (KSh 22.50 per cl of pure alcohol)" },
    { good := .spirits, name := "Excise duty (spirits)", perUnitNum := 1000, onPureAlcohol := true, minAbvBp := 600,
      statute := "Excise Duty Act First Schedule (KSh 10 per cl of pure alcohol, as printed)" },
    { good := .nonAlcoholic, name := "Excise duty (waters and non-alcoholic beverages)", perUnitNum := 641, perUnitDen := 100,
      statute := "Excise Duty Act First Schedule (Shs 6.41 per litre)" },
    { good := .cigarettes, name := "Excise duty (cigarettes)", perUnitNum := 4100, perUnitDen := 1000,
      statute := "Excise Duty Act First Schedule (KSh 4,100 per mille)" },
    { good := .petrol, name := "Excise duty (motor spirit)", perUnitNum := 2195302, perUnitDen := 100000,
      statute := "Excise Duty Act First Schedule 2710.12.20 (21,953.02 per 1000 l, premium)" },
    { good := .diesel, name := "Excise duty (gas oil)", perUnitNum := 1137099, perUnitDen := 100000,
      statute := "Excise Duty Act First Schedule 2710.19.31 (11,370.99 per 1000 l)" } ]

def excise : Family := R4.exciseFamily "excise duty (Excise Duty Act 2015, First Schedule)" excises

def consumptionNotes (g : CanonGlobal) : List String :=
  (if g.entity == .company && !g.company.sales.isEmpty && !keBusinessActive g then
    ["5111 incomplete: Kenya2025 business VAT registration status is absent or unknown; effective registration under VAT Act34/36 must be established before calculating a domestic supply. An unpriced component does not establish exemption."] else []) ++
  (if (keBasketActive g && !keBasketReady g) || (keBusinessActive g && g.entity == .company && !g.company.sales.isEmpty && !keBusinessReady g) then
    ["5111 incomplete: qualified2025domesticregisteredstatus or actual/expected12monthturnoverbelow5m required; inputcredits,exports,unknownqualificationsandcrossingdates unpriced"] else []) ++
  (if g.consumption.any (·.good == .food) then
     ["VAT Act First and Second Schedules: unprocessed milk, eggs, vegetables and other listed foods are exempt or zero-rated; the food line is taxed at 16 %"] else [])
  ++ (if !keBasketActive g && g.consumption.any (fun s => s.good == .education || s.good == .health) then
     ["VAT Act First Schedule Part II: educational and medical services not located in the archived text: taxed at 16 %"] else [])
  ++ (if g.consumption.any (fun s => s.good == .beer && s.abvBp > 600) then ["beer above 6 % vol: excise line not mapped"] else [])
  ++ (if !g.consumption.isEmpty then ["Railway Development Levy, Import Declaration Fee, Road Maintenance Levy: not modelled"] else [])

-- 1 litre of 5 % beer = 5 cl of pure alcohol: KSh 112.50
#guard (R4.exciseCharges excises [{ good := .beer, amount := 300, quantity := 1000, abvBp := 500 }]).map (·.due) == [112]
-- 20 cigarettes: KSh 82
#guard (R4.exciseCharges excises [{ good := .cigarettes, amount := 350, quantity := 20000 }]).map (·.due) == [82]
-- 1 000 litres of premium petrol: KSh 21 953
#guard (R4.exciseCharges excises [{ good := .petrol, amount := 0, quantity := 1000000 }]).map (·.due) == [21953]
#guard vatK.embedded { good := .other, amount := 11600 } == 1600
#guard vatK.embedded { good := .rent, amount := 11600 } == 0

end KeGlobal
