import OmGlobal.Sub
import TaxKernel.Global2
import R5Common
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Oman 2025: VAT (5111); excise not computed (5121)

Source: VAT Law, Royal Decree 121/2020 (qanoon.om/p/2020/rd2020121/, as published; `law/om_vat.html`):
* art. 36: "تفرض الضريبة على استيراد وتوريد السلع أو الخدمات الخاضعة للضريبة بواقع (٥%) خمسة بالمائة".
* art. 47 exempt: 1 financial services; 2 health care and related goods and services; 3 education; 4 bare land;
  5 resale of residential property; 6 local passenger transport; 7 residential leases.
* art. 51 zero rate: 1 foodstuffs "التي يصدر بتحديدها قرار من الرئيس" (the decision was not read: all food zero-rated
  and flagged); 2 medicines and medical equipment; 7 crude oil, oil derivatives and natural gas.
* the mandatory registration threshold is defined (art. 1) but its amount is set by the Executive Regulation (not read).
The qanoon.om page is the act as published (Official Gazette); amendments after 2020, if any, are not shown: grade B.
Excise: Excise Tax Law (RD 23/2019; art. on rates: "يكون تحديد أو تعديل قيمة وأنواع السلع الانتقائية … وفئة الضريبة" by
decision; Qanoon.om archived 2025-06-20, `law/qanoon_rd2019023_20250620.html`); Ministerial Decision 112/2019 art. 2
table (archived 2025-03-27): tobacco 100, pork 100, alcoholic drinks 100, energy drinks 100, carbonated drinks 50;
Tax Authority Decision 34/2020 art. 3 (from 1 Oct 2020, archived 2025-07-20): sweetened drinks 50. MD 112/2019 art. 5:
value = retail price (or the standard list price, if higher) excluding the excise and VAT (beforeTax; list floor not
applied). The 2026 amendment (TA 192/2026, smoking-cessation products) is after 2025.
-/

namespace OmGlobal
open TaxKernel TaxKernel.Global R5Common

def vat : Vat :=
  { name := "ضريبة القيمة المضافة", standard := 500,
    classOf := fun g => match g with
      | .food | .medicines | .petrol | .diesel | .gas => .zero
      | .financial | .health | .education | .transport | .rent => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def exciseOf (good : Good) (sub : String) (bp : Int) (what : String) : ExciseRule :=
  { good, sub, name := "الضريبة الانتقائية", adValoremBp := bp, valueBase := .beforeTax, vatBp := 500,
    statute := s!"MD 112/2019 art. 2 (TA 34/2020 art. 3): {what}" }

def excise : List ExciseRule :=
  [exciseOf .nonAlcoholic "softDrinks" 5000 "carbonated drinks 50 %", exciseOf .nonAlcoholic "sweetenedDrinks" 5000 "sweetened drinks 50 %",
   exciseOf .nonAlcoholic "energyDrinks" 10000 "energy drinks 100 %",
   exciseOf .cigarettes "" 10000 "tobacco 100 %", exciseOf .tobaccoOther "" 10000 "tobacco 100 %",
   exciseOf .beer "" 10000 "alcoholic drinks 100 %", exciseOf .wine "" 10000 "alcoholic drinks 100 %",
   exciseOf .spirits "" 10000 "alcoholic drinks 100 %"]

/-- Official Tax Authority PDF of MD112/2019, arts2,5,7 (OG1295pp8-9),
https://tms.taxoman.gov.om/portal/web/taxportal/excise-tax-law-regulations
Original Arabic page images read; 2025 authority law listing and public FAQ corroborate.
statutoryExciseValue is the established higher declared/standard taxable value,
excluding excise/VAT/hospitality markup and respecting the market-average constraint.
No statutory price list or documentary eligibility is inferred from a consumer payment. -/
def exciseCharges2025 (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s,x) =>
    if g.year == 2025 && OmGlobal.OmSub.ofText x.sub == OmGlobal.OmSub.«statutoryExciseValue» && s.amount >= 0 &&
       (s.good == .cigarettes || s.good == .tobaccoOther ||
        ((s.good == .beer || s.good == .wine || s.good == .spirits) && s.abvBp > 0 && s.abvBp <= 10000)) then
      [charge .excise "Excise: statutory value" s.amount id id
        (event := "release for consumption") (bearer := .consumer)
        (statute := "MD112/2019arts2/5:100percent tobacco/alcohol of establishedhigherstatutorybase; art7 effective15June2019; publicTaxAuthority2025lawlist")]
    else (excise.filter (fun e => e.appliesTo g.year s x)).map (fun e => e.toCharge g.year s x)

/-- OfficialOmanTaxAuthoritylaw36/47/55/56/61/66,Reg79-85and456/2022.
Explicitregisteredresidentdomesticsupplies,5%orqualifiedexempt. Unregistered
requiresbothcompleteactual/expected12monthaggregatesatmost38500OMR,
nopriorliability/noelection. Arabicart55strictlyexceeds38500; equalityiswithinlimit.
Voluntary19250doesnotitselfcreateregistration. Inputcredits,nonresident/group
orzone rules,refunds,undatedcrossings andbaisaprecisionremainoutside this path. -/
def omDateInYear (year : Nat) (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == toString year && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

def omDate (date : String) : Bool := omDateInYear 2025 date

def omLineDate (raw : Lean.Json) (g : CanonGlobal) : String :=
  let date := TaxKernel.K.«date».str raw
  if date == "" then TaxKernel.K.«date».str g.raw else date

def omRate (good : Good) (sub : String) : Option Int :=
  match good, sub with
  | .other, "omOrdinaryDomestic" => some 500
  | .food, "omFoodOutsideAllZeroLists" => some 500
  | .health, "omLicensedMedicalCare" => some 0
  | .health, "omLicensedCosmeticSurgery" => some 0
  | .health, "omOrdinaryWellnessOutsideHealthcare" => some 500
  | .education, "omLicensedCurriculumEducation" => some 0
  | .education, "omCourseOutsideApprovedCurriculum" => some 500
  | .financial, "omCreditMarginNoFeeCommissionDiscount" => some 0
  | .financial, "omFinancialFeeCommission" => some 500
  | .insurance, "omLifeInsurance" => some 0
  | .insurance, "omOrdinaryNonLifeInsurance" => some 500
  | .transport, "omRegularPublicPassenger" => some 0
  | .transport, "omOrdinaryPublicTaxi" => some 0
  | .transport, "omSpecialisedCompanyTaxi" => some 500
  | .rent, "omResidentialLeaseAtLeastThreeMonths" => some 0
  | .rent, "omResidentialLeaseUnderThreeMonths" => some 500
  | .rent, "omCommercialPropertyLease" => some 500
  | .rent, "omServicedApartmentLease" => some 500
  | .restaurants, "omLicensedEducationStudentOnlyMeals" => some 0
  | .restaurants, "omOrdinaryRestaurant" => some 500
  | .hotels, "omOrdinaryHotel" => some 500
  | _, _ => none

def omDue (good : Good) (raw : Lean.Json) (date : String) (value : Int) (inclusive : Bool) (year : Nat := 2025) : Option Int :=
  if !omDateInYear year date || value < 0 then none else
  do
    let bp ← omRate good (TaxKernel.K.«sub».str raw)
    some (divR .down (value*bp) (if inclusive then BP+bp else BP))

def omScopedStatute : String := "OmanRD121/2020arts1/36/47/55/56/61/66Arabic55read;Reg53/2021arts79-85as456/2022and110;Decision1/2021threshold38500/19250;officialTaxAuthority2025lawlist https://tms.taxoman.gov.om/portal/web/taxportal/vat-law-regulations"

def omBasketActive (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (_,x) => OmGlobal.OmScope.ofText x.sub == .scoped

def omBasketAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.consumption.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    omDue s.good line (omLineDate line g) s.amount true

def omBasketReady (g : CanonGlobal) : Bool :=
  g.year == 2025 && omDate (TaxKernel.K.«date».str g.raw)
  && (consumptionX g).all (fun (s,x) => s.amount >= 0 && !x.imported)
  && (omBasketAmounts g).all (·.isSome)

def omBasket (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty then [] else
  if !omBasketActive g then
    [vat.basketCharge g.consumption "RD 121/2020 art. 36 (5 %), art. 47 (exempt), art. 51 (zero)"]
  else if !omBasketReady g then [] else
    [charge .vat vat.name (isum (g.consumption.map (·.amount))) id
      (fun _ => isum ((omBasketAmounts g).map (·.getD 0)))
      (eventTag := some .basket) (bearer := .consumer) (statute := omScopedStatute)]

/-- The2026 ordinary domestic profile accepts its own year labels and existing input labels.
RD121/2020art36: «بواقع (٥٪) خمسة بالمائة»; art55: «يجاوز حد التسجيل الإلزامي».
Decision1/2021art1: «(٣٨,٥٠٠) ثمانية وثلاثين ألفا وخمسمائة ريال عماني».
Current official TaxAuthority law list read26November2026; no annual indexing.
Only ordinary domestic business supplies are extended;2026zero-list categories are outside this profile. -/
def omVatRegime (g : CanonGlobal) : String :=
  let value := TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name)
  if g.year != 2026 then value else
  match value with
  | "omRegistered2026" => "omRegistered2025"
  | "omUnregistered2026" => "omUnregistered2025"
  | "omRequired2026" => "omRequired2025"
  | _ => value
def omBusinessActive (g : CanonGlobal) : Bool := (omVatRegime g).startsWith "om"

def omBusinessAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  g.company.sales.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    omDue s.good line (omLineDate line g) s.net false g.year

def omSmallReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let net := isum (g.company.sales.map (·.net))
  let total := TaxKernel.K.«vatPrevious12MonthTaxableSupplies».int co (-1)
  let expected := TaxKernel.K.«vatNext12MonthTaxableSupplies».int co (-1)
  omVatRegime g == "omUnregistered2025" && TaxKernel.K.«vatMandatoryRegistrationEffectiveDate».str co == "" && total >= net && total >= 0 && total <= 38500
  && expected >= net && expected >= 0 && expected <= 38500
  && TaxKernel.K.«vatOrdinaryCorporation».bool co false
  && TaxKernel.K.«vatNoPriorRegistrationLiability».bool co false
  && TaxKernel.K.«vatNoVoluntaryRegistration».bool co false
  && (TaxKernel.K.«sales».arr co).all (fun line => TaxKernel.K.«good».str line == "other" && TaxKernel.K.«sub».str line == "omOrdinaryDomestic")

/-- RD121/2020 arts1/55 and Reg53/2021 art110: the compulsory date is
the first day following the assessment month, unless the authority specifies
another date. Assessment totals alone do not date earlier individual supplies.
An explicitly established mandatory date also covers continuing liability. -/
def omAssessmentStartMonth (date : String) : Option Nat :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let year := ys.toNat?.getD 0
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31, if year == 2024 then 29 else 28,31,30,31,30,31,31,30,31,30,31]
    if (ys == "2024" || ys == "2025" || ys == "2026") && ms.length == 2 && ds.length == 2
      && month >= 1 && month <= 12 && day == (days[month-1]?).getD 0 then
      some (year*12+month+1)
    else none
  | _ => none

def omSupplyMonth (date : String) : Nat :=
  match date.splitOn "-" with
  | [ys, ms, _] => (ys.toNat?.getD 0)*12 + ms.toNat?.getD 0
  | _ => 0

def omRequiredReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let effective := TaxKernel.K.«vatMandatoryRegistrationEffectiveDate».str co
  let actual := TaxKernel.K.«vatPrevious12MonthTaxableSupplies».int co (-1)
  let expected := TaxKernel.K.«vatNext12MonthTaxableSupplies».int co (-1)
  (omVatRegime g == "omUnregistered2025" || omVatRegime g == "omRequired2025")
  && TaxKernel.K.«vatOrdinaryCorporation».bool co false
  && (if effective != "" then
    (omDate effective || omDateInYear g.year effective) && (TaxKernel.K.«sales».arr co).all (fun line =>
      omDateInYear g.year (omLineDate line g) && effective <= omLineDate line g)
  else match omAssessmentStartMonth (TaxKernel.K.«vatRegistrationAssessmentDate».str co) with
    | none => false
    | some firstMonth =>
      actual >= 0 && expected >= 0 && (actual > 38500 || expected > 38500)
      && TaxKernel.K.«vatNoRegistrationDateOverride».bool co false
      && (TaxKernel.K.«sales».arr co).all (fun line =>
        omDateInYear g.year (omLineDate line g) && omSupplyMonth (omLineDate line g) >= firstMonth))

def omBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  (g.year == 2025 || g.year == 2026) && omDateInYear g.year (TaxKernel.K.«date».str g.raw)
  && (g.year == 2025 || (TaxKernel.K.«sales».arr co).all (fun line =>
    TaxKernel.K.«good».str line == "other" && TaxKernel.K.«sub».str line == "omOrdinaryDomestic"))
  && (omVatRegime g == "omRegistered2025" || omRequiredReady g || omSmallReady g)
  && TaxKernel.K.«vatDomesticResident».bool co false
  && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
  && g.company.sales.all (fun s => s.net >= 0 && !s.exported)
  && (omBusinessAmounts g).all (·.isSome)

def omBusiness (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty then [] else
  if !omBusinessActive g then [vat.businessCharge g.company "RD 121/2020 art. 36, 47, 51"] else
  if !omBusinessReady g then [] else
  [charge .vat vat.name (isum (g.company.sales.map (·.net))) id
    (fun _ => if omSmallReady g && !omRequiredReady g then 0 else isum ((omBusinessAmounts g).map (·.getD 0)))
    (eventTag := some .supplies) (bearer := .consumer)
    (statute := omScopedStatute ++ (if g.year == 2026 then
      ";2026 ordinary domestic supplies:current official TaxAuthority law list read 26 November 2026; RD121/2020arts36/55/56,Decision1/2021arts1-3; registered or dated mandatory liability retains5percent; no annual indexing; other2026supply categories not covered" else ""))]

def consumption : Family :=
  { name := "5111 ضريبة القيمة المضافة, 5121 الضريبة الانتقائية", covers := [.vat, .excise],
    run := fun _ g _ =>
      omBasket g
      ++ omBusiness g
      ++ exciseCharges2025 g }

def consumptionUnsupported (g : CanonGlobal) : List String :=
  (if (omBasketActive g && !omBasketReady g) || (omBusinessActive g && g.entity == .company && !g.company.sales.isEmpty && !omBusinessReady g) then
    ["5111 grade C: qualified2025residentdomesticsupplies andestablishedregistrationstatus required; inputcredits,nonresidents,groups,zones,undatedmandatoryliabilityandbaisaprecisionrequireadditionalfacts; missingVATchargeisnotanexemptiondetermination"] else []) ++
  (if !omBasketActive g && g.consumption.any (·.good == .food) then ["VAT: zero rate only for the foods named by decision (art. 51(1)), not read: all food zero-rated"] else [])
  ++ (if !omBusinessActive g && g.entity == .company then ["VAT registration threshold (Executive Regulation) not applied"] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes || s.good == .tobaccoOther) then
    ["tobacco excise: the standard price list floor (MD 112/2019 art. 5) not applied"] else [])
  ++ (if (consumptionX g).any (fun (s, x) => s.good == .nonAlcoholic && OmGlobal.OmSub.ofText x.sub == OmGlobal.OmSub.unstated) then
    ["nonAlcoholic lines without sub (softDrinks/sweetenedDrinks/energyDrinks): no excise applied"] else [])

/-- Decision53/2021 art.110: "ويكون تاريخ التسجيل الإلزامي هو اليوم الأول
من الشهر التالي للشهر الذي أصبح فيه الشخص ملزما بالتسجيل، أو في أي تاريخ
آخر يحدده الجهاز في شهادة التسجيل". Existing incomplete registration/supply
inputs stay uncomputed. The full 2026 amendment chain remains unverified;
no monetary rule changes here. Prior primary reading and conditions:
Y26D/sources/om_registration110_read.json and om_status2026_20261127.json. -/
def businessVat2026Notes (g : CanonGlobal) : List String :=
  if g.year == 2026 && omBusinessActive g && g.entity == .company &&
      !g.company.sales.isEmpty && !omBusinessReady g then
    ["5111 Oman 2026 domestic supplies uncomputed: the present route requires applicable registration status and effective date, resident ordinary-supply facts and supported inputs. Undated mandatory liability, unsupported supply classes, input credits or other missing facts require separate treatment. A missing VAT charge is not an exemption or a zero liability. Decision53/2021 article110 distinguishes the effective registration date from the application deadline and retains the authority certificate override; the complete 2026 amendment chain remains unverified."]
  else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 10500 } == 500
#guard vat.embedded { good := .rent, amount := 10500 } == 0

-- 100 % on the price before excise and VAT: 210 = 100 + 100 + 5 % VAT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (excise.getD 2 default).dutyOn { good := .nonAlcoholic, amount := 210 } { sub := "energyDrinks" } == 100
#guard (excise.getD 1 default).dutyOn { good := .nonAlcoholic, amount := 1575 } { sub := "sweetenedDrinks" } == 500

-- provenance: statute (RD 121/2020 art. 36: "بواقع (٥%) خمسة بالمائة" = 500 bp; om_vat.html.txt; in force 2025 and 2026)
#guard omRate .other "omOrdinaryDomestic" == some 500
#guard omRate .food "omFoodOutsideAllZeroLists" == some 500
#guard omRate .health "omOrdinaryWellnessOutsideHealthcare" == some 500
#guard omRate .education "omCourseOutsideApprovedCurriculum" == some 500
#guard omRate .financial "omFinancialFeeCommission" == some 500
#guard omRate .insurance "omOrdinaryNonLifeInsurance" == some 500
#guard omRate .transport "omSpecialisedCompanyTaxi" == some 500
#guard omRate .rent "omResidentialLeaseUnderThreeMonths" == some 500
#guard omRate .rent "omCommercialPropertyLease" == some 500
#guard omRate .rent "omServicedApartmentLease" == some 500
#guard omRate .restaurants "omOrdinaryRestaurant" == some 500
#guard omRate .hotels "omOrdinaryHotel" == some 500
-- provenance: statute (RD 121/2020 art. 55: "يجاوز حد التسجيل الإلزامي" (strictly exceeds); Tax Authority Decision 1/2021 art. 1: "بواقع (٣٨,٥٠٠) ثمانية وثلاثين ألفا وخمسمائة ريال عماني", qanoon.om/p/2021/ta20210001/ read 2026-12-13; no later amendment found. Supplies of 38500 stay below registration, 38501 cross it)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2025,\"entity\":\"company\",\"date\":\"2025-06-15\",\"company\":{\"vatRegime\":\"omUnregistered2025\",\"vatPrevious12MonthTaxableSupplies\":38500,\"vatNext12MonthTaxableSupplies\":38500,\"vatOrdinaryCorporation\":true,\"vatNoPriorRegistrationLiability\":true,\"vatNoVoluntaryRegistration\":true,\"sales\":[{\"good\":\"other\",\"sub\":\"omOrdinaryDomestic\",\"net\":10000}]}}" with | .ok j => (match parseGlobal j with | .ok g => omSmallReady g == true | .error _ => false) | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2025,\"entity\":\"company\",\"date\":\"2025-06-15\",\"company\":{\"vatRegime\":\"omUnregistered2025\",\"vatPrevious12MonthTaxableSupplies\":38501,\"vatNext12MonthTaxableSupplies\":38500,\"vatOrdinaryCorporation\":true,\"vatNoPriorRegistrationLiability\":true,\"vatNoVoluntaryRegistration\":true,\"sales\":[{\"good\":\"other\",\"sub\":\"omOrdinaryDomestic\",\"net\":10000}]}}" with | .ok j => (match parseGlobal j with | .ok g => omSmallReady g == false | .error _ => false) | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2025,\"entity\":\"company\",\"date\":\"2025-06-15\",\"company\":{\"vatRegime\":\"omUnregistered2025\",\"vatPrevious12MonthTaxableSupplies\":38500,\"vatNext12MonthTaxableSupplies\":38501,\"vatOrdinaryCorporation\":true,\"vatNoPriorRegistrationLiability\":true,\"vatNoVoluntaryRegistration\":true,\"sales\":[{\"good\":\"other\",\"sub\":\"omOrdinaryDomestic\",\"net\":10000}]}}" with | .ok j => (match parseGlobal j with | .ok g => omSmallReady g == false | .error _ => false) | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2025,\"entity\":\"company\",\"date\":\"2025-06-15\",\"company\":{\"vatRegime\":\"omUnregistered2025\",\"vatPrevious12MonthTaxableSupplies\":38501,\"vatNext12MonthTaxableSupplies\":0,\"vatOrdinaryCorporation\":true,\"vatNoRegistrationDateOverride\":true,\"vatRegistrationAssessmentDate\":\"2025-03-31\",\"sales\":[{\"good\":\"other\",\"sub\":\"omOrdinaryDomestic\",\"net\":10000,\"date\":\"2025-06-15\"}]}}" with | .ok j => (match parseGlobal j with | .ok g => omRequiredReady g == true | .error _ => false) | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2025,\"entity\":\"company\",\"date\":\"2025-06-15\",\"company\":{\"vatRegime\":\"omUnregistered2025\",\"vatPrevious12MonthTaxableSupplies\":0,\"vatNext12MonthTaxableSupplies\":38501,\"vatOrdinaryCorporation\":true,\"vatNoRegistrationDateOverride\":true,\"vatRegistrationAssessmentDate\":\"2025-03-31\",\"sales\":[{\"good\":\"other\",\"sub\":\"omOrdinaryDomestic\",\"net\":10000,\"date\":\"2025-06-15\"}]}}" with | .ok j => (match parseGlobal j with | .ok g => omRequiredReady g == true | .error _ => false) | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2025,\"entity\":\"company\",\"date\":\"2025-06-15\",\"company\":{\"vatRegime\":\"omUnregistered2025\",\"vatPrevious12MonthTaxableSupplies\":38500,\"vatNext12MonthTaxableSupplies\":38500,\"vatOrdinaryCorporation\":true,\"vatNoRegistrationDateOverride\":true,\"vatRegistrationAssessmentDate\":\"2025-03-31\",\"sales\":[{\"good\":\"other\",\"sub\":\"omOrdinaryDomestic\",\"net\":10000,\"date\":\"2025-06-15\"}]}}" with | .ok j => (match parseGlobal j with | .ok g => omRequiredReady g == false | .error _ => false) | .error _ => false)

end OmGlobal
