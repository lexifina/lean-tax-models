import BsGlobal.Sub
import BsGlobal.Pit
import TaxKernel.Global2
import TaxKernel.WellFormed

/-!
# The Bahamas 2025: Value Added Tax (5111); excise grade C

Sources (Department of Inland Revenue, "Legal - VAT" page, fetched 2026-11-21; `bs/law/`, ARCHIVE_INDEX.tsv): Value Added
Tax Act (Reprint), Extraordinary Official Gazette 4 November 2024, "Reprinted as at 1st July, 2024"
(`vat_act_reprint_2024-11.pdf`; raw text `vat_act_reprint_2024-11.raw.txt`); Value Added Tax (Amendment) Act, 2025
(`vat_amend_act_2025.pdf`, "This Act shall come into operation on the 1st day of April, 2025"); Value Added Tax
(Amendment) (No. 2) Act, 2025 (ss. 1(3), 2, 22(f): listed medical supplies reduced from 1 September 2025). Grade A
for the rates, B overall (the food rate starts on 1 April 2025).
* **s. 6 (1)** as substituted by the 2025 Act s. 3: VAT "is chargeable at - (a) a zero percent rate on ... the First
  Schedule ...; (b) a reduced rate of five percent on ... the Fourth Schedule if sold unprepared in a food store ...; and
  (c) a standard rate of ten per cent on the value of any taxable supply ... that is not zero rated or reduced rated".
  Before 1 April 2025, s. 6 (1) (b) of the reprint: "a standard rate of ten per cent".
* **Fourth Schedule** (2025 Act s. 8): meat, fish, dairy, vegetables, fruit, cereals and other foods by tariff line, "if
  sold unprepared by a food store".
* **First Schedule Part I para 14**: "A supply of utility goods that comprises - (a) electricity that is equivalent to
  $400.00 or below per billing cycle; (b) water, including sewerage services, that is equivalent to $50.00 or below".
* **Second Schedule Part I (exempt)**: (1) life insurance and insurance on owner-occupied dwellings; (2) financial services
  (other than for an explicit fee); (3) "Medical services where supplied by a public health care facility to a public
  patient"; (4) tuition-funded education; (5) "The rental of a dwelling"; (9) daycare.
* Selected medical supplies in the Fourth Schedule Part II are reduced from 1 September 2025 when the section 6 conditions hold; other medicines, fuel, books and domestic transport remain standard-rated.
-/

namespace BsGlobal.Consumption
open TaxKernel TaxKernel.Global AmerCommon BsGlobal

def vat : Vat :=
  { name := "Value Added Tax", standard := 1000, reduced := 500,
    classOf := fun gd => match gd with
      | .food => .reduced
      | .electricity | .water => .zero
      | .insurance | .financial | .health | .education | .rent => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "VAT Act (Reprint as at 1 July 2024) s. 6 (1) as substituted by the VAT (Amendment) Act, 2025 s. 3 (10 %; 5 % Fourth Schedule unprepared food from 1 April 2025); First Schedule Part I para 14 (utilities, zero); Second Schedule Part I items (1)-(5) (exempt)"

/-! 2025 Act No. 3, s. 1(2), s. 3 and Fourth Schedule (held PDF SHA256
dc4f3eb50ea3d368e806fa64adc419ece03bb07b46d6f441e79612e89d2f00fa):
"five percent ... if sold unprepared by a food store" from 1 April 2025;
"a standard rate of ten per cent" otherwise. The explicit sub facts state
the listed tariff heading and the food-store and unprepared conditions. -/
def vatOrdinary : Vat :=
  { vat with classOf := fun gd =>
      if gd == .food || gd == .insurance || gd == .education then .standard
      else vat.classOf gd }

-- provenance: property (well-formedness of the parameter record)
theorem vatOrdinary_valid : TaxKernel.Global.Vat.wf vatOrdinary = true := by decide

/-! VAT Act First Schedule Part I item 14 (2024 reprint): electricity up to
$400 and water up to $50 per billing cycle are zero rated. The 10% ordinary
rate makes inclusive amounts over $440/$55 certainly above those value caps.
The sub fact asserts that this line is one billing cycle. -/
def utilityAboveCap (s : Spend) (x : SpendX) : Bool :=
  BsGlobal.BsSub.ofText x.sub == BsGlobal.BsSub.«singleBillingCycle» &&
  ((s.good == .electricity && s.amount > 440) ||
   (s.good == .water && s.amount > 55))

def vatUtilityOrdinary : Vat :=
  { vatOrdinary with classOf := fun gd =>
      if gd == .electricity || gd == .water then .standard else vatOrdinary.classOf gd }

-- provenance: property (well-formedness of the parameter record)
theorem vatUtilityOrdinary_valid : TaxKernel.Global.Vat.wf vatUtilityOrdinary = true := by decide

def utilityStatute : String :=
  "VAT Act (Reprint as at 1 July 2024) First Schedule Part I item 14: utility zero rate only at or below $400 electricity/$50 water per billing cycle; ordinary 10% under s. 6(1)(c) of the 2025 Act when over the cap"

/-! The 2024 reprint s. 7 and Second Schedule Part I item (3) exempt medical
services only when a public health care facility supplies a public patient in
accordance with the regulations. The explicit sub fact asserts those conditions;
other taxable medical services retain the ordinary rate under s. 6(1)(c). -/
def publicMedicalService (s : Spend) (x : SpendX) : Bool :=
  s.good == .health && BsGlobal.BsSub.ofText x.sub == BsGlobal.BsSub.«publicFacilityPublicPatient»

def vatHealthOrdinary : Vat :=
  { vatOrdinary with classOf := fun gd =>
      if gd == .health then .standard else vatOrdinary.classOf gd }

-- provenance: property (well-formedness of the parameter record)
theorem vatHealthOrdinary_valid : TaxKernel.Global.Vat.wf vatHealthOrdinary = true := by decide

def healthStatute : String :=
  "VAT Act (Reprint as at 1 July 2024) s. 7, Second Schedule Part I item (3): medical services supplied by a public health care facility to a public patient in accordance with regulations are exempt; other taxable medical services ordinary 10% under s. 6(1)(c) as substituted by 2025 Act s. 3"

/-! VAT Act s. 7/Second Schedule Part I item (10) exempts direct
facility services to people in need of care who are aged, indigent, infirm,
disabled or handicapped. The explicit sub fact asserts all of those conditions. -/
def careFacilityExempt (s : Spend) (x : SpendX) : Bool :=
  s.good == .health && BsGlobal.BsSub.ofText x.sub == BsGlobal.BsSub.«directCareFacilityEligiblePerson»

def careStatute : String :=
  "VAT Act (Reprint as at 1 July 2024) s. 7, Second Schedule Part I item (10): direct services by a facility to a person in need of care who is aged, indigent, infirm, disabled or handicapped are exempt"

/-! VAT Act s. 7/Second Schedule Part I items (11)-(13) exempt
specific direct nonresident aircraft/vessel services, religious-institution
services and recognized-charity services directly related to their function.
The explicit sub facts assert the complete service, provider and recipient terms. -/
def aircraftServiceExempt (s : Spend) (x : SpendX) : Bool :=
  s.good == .transport &&
    [BsGlobal.BsSub.«directNonTaxableNonresidentAircraftHandling», BsGlobal.BsSub.«directNonTaxableNonresidentAircraftVesselOperation»].contains (BsGlobal.BsSub.ofText x.sub)

def religiousServiceExempt (s : Spend) (x : SpendX) : Bool :=
  s.good == .other && BsGlobal.BsSub.ofText x.sub == BsGlobal.BsSub.«religiousInstitutionService»

def charityServiceExempt (s : Spend) (x : SpendX) : Bool :=
  s.good == .other && BsGlobal.BsSub.ofText x.sub == BsGlobal.BsSub.«recognizedCharityFunctionService»

def vatSpecialServiceExempt : Vat :=
  { vatOrdinary with classOf := fun gd =>
      if gd == .transport || gd == .other then .exempt else vatOrdinary.classOf gd }

-- provenance: property (well-formedness of the parameter record)
theorem vatSpecialServiceExempt_valid : TaxKernel.Global.Vat.wf vatSpecialServiceExempt = true := by decide

def aircraftServiceStatute : String :=
  "VAT Act (Reprint as at 1 July 2024) s. 7, Second Schedule Part I item (11): direct services without agent to a nonresident non-taxable person for specified foreign-going aircraft handling or aircraft/vessel operation are exempt"

def religiousServiceStatute : String :=
  "VAT Act (Reprint as at 1 July 2024) s. 7, Second Schedule Part I item (12): religious services by an institution of religious worship are exempt"

def charityServiceStatute : String :=
  "VAT Act (Reprint as at 1 July 2024) s. 7, Second Schedule Part I item (13): services by a recognized charity directly related to its charitable function are exempt"

/-! VAT Act s. 2 and First Schedule Part II item 12 zero-rate international
passenger transport; VAT Regulations 2014 reg. 15(4) confirms the treatment.
VAT Rules 2015 rule 17 permits a domestic connection only when its international
journey is booked and paid on one itinerary and completed within 48 hours.
Each explicit sub fact asserts its route, mode and applicable connection terms. -/
def internationalPassengerSegment (s : Spend) (x : SpendX) : Bool :=
  s.good == .transport && BsGlobal.BsSub.ofText x.sub == BsGlobal.BsSub.«internationalPassengerSegment»

def continuousInternationalDomesticPassengerSegment (s : Spend) (x : SpendX) : Bool :=
  s.good == .transport && BsGlobal.BsSub.ofText x.sub == BsGlobal.BsSub.«continuousInternationalDomesticPassengerSegment»

def vatInternationalTransport : Vat :=
  { vatOrdinary with classOf := fun gd =>
      if gd == .transport then .zero else vatOrdinary.classOf gd }

-- provenance: property (well-formedness of the parameter record)
theorem vatInternationalTransport_valid : TaxKernel.Global.Vat.wf vatInternationalTransport = true := by decide

def internationalPassengerStatute : String :=
  "VAT Act (Reprint as at 1 July 2024) s. 2, First Schedule Part II item 12; VAT Regulations 2014 reg. 15(4): international passenger transport zero-rated under VAT (Amendment) Act 2025 s. 3/s. 6(1)(a)"

def continuousPassengerStatute : String :=
  "VAT Act (Reprint as at 1 July 2024) s. 2, First Schedule Part II item 12; VAT Regulations 2014 reg. 15(4); VAT Rules 2015 rule 17(2)-(3): domestic connection on one booked-and-paid itinerary completed within forty-eight hours is zero-rated"

/-! VAT Act s. 7 and Second Schedule Part I item (1) exempt only the
listed insurance services supplied by a permitted person carrying on an insurance
business in or from The Bahamas. The sub fact asserts the class, provider and
absence of a s. 14(11) legacy-contract exception. Other insurance is ordinary. -/
def insuranceExempt (s : Spend) (x : SpendX) : Bool :=
  s.good == .insurance &&
    [BsGlobal.BsSub.«qualifiedLifeInsurance», BsGlobal.BsSub.«qualifiedAnnuity», BsGlobal.BsSub.«qualifiedSavingsProduct», BsGlobal.BsSub.«qualifiedOwnerOccupiedDwellingInsurance»].contains (BsGlobal.BsSub.ofText x.sub)

def insuranceStatute : String :=
  "VAT Act (Reprint as at 1 July 2024) s. 7, Second Schedule Part I item (1): qualifying life insurance, annuities, savings products and owner-occupied-dwelling contracts by permitted insurers in or from The Bahamas are exempt; other taxable insurance ordinary 10% under s. 6(1)(c) as substituted by 2025 Act s. 3"

/-! VAT Act s. 7/Second Schedule Part I item (2)(b) excludes domestic
financial services supplied for an explicit fee from the exemption. The sub fact
asserts both domestic character and explicit fee; other financial classifications
and the First Schedule Part II item (9) zero rate are not calculated. -/
def financialExplicitFee (s : Spend) (x : SpendX) : Bool :=
  s.good == .financial && BsGlobal.BsSub.ofText x.sub == BsGlobal.BsSub.«domesticExplicitFee»

def vatFinancialOrdinary : Vat :=
  { vatOrdinary with classOf := fun gd =>
      if gd == .financial then .standard else vatOrdinary.classOf gd }

-- provenance: property (well-formedness of the parameter record)
theorem vatFinancialOrdinary_valid : TaxKernel.Global.Vat.wf vatFinancialOrdinary = true := by decide

def financialStatute : String :=
  "VAT Act (Reprint as at 1 July 2024) s. 7, Second Schedule Part I item (2)(b): domestic financial services for an explicit fee are outside the exemption; ordinary 10% under s. 6(1)(c) as substituted by 2025 Act s. 3"

/-! VAT Act s. 7/Second Schedule Part I item (4) exempts education
services funded by tuition costs in a course of study prescribed by regulations.
The sub fact asserts both eligibility conditions; other education is ordinary. -/
def educationExempt (s : Spend) (x : SpendX) : Bool :=
  s.good == .education && BsGlobal.BsSub.ofText x.sub == BsGlobal.BsSub.«prescribedTuitionCourse»

def educationStatute : String :=
  "VAT Act (Reprint as at 1 July 2024) s. 7, Second Schedule Part I item (4): education services funded by tuition costs in a course of study prescribed by regulations are exempt; other taxable education ordinary 10% under s. 6(1)(c) as substituted by 2025 Act s. 3"

/-! VAT Act s. 7/Second Schedule Part I item (9) exempts services
rendered by a daycare business, including afterschool care. The explicit sub fact
asserts that provider/service class. -/
def daycareExempt (s : Spend) (x : SpendX) : Bool :=
  s.good == .education && BsGlobal.BsSub.ofText x.sub == BsGlobal.BsSub.«daycareBusinessService»

def daycareStatute : String :=
  "VAT Act (Reprint as at 1 July 2024) s. 7, Second Schedule Part I item (9): services rendered by a daycare business, including afterschool care, are exempt"

/-! VAT Act s. 7/Second Schedule Part I item (5) exempts rental of a
dwelling. Section 2 requires residential use/intention and excludes a commercial
rental establishment or enterprise. The sub facts assert those premises classes;
without premises facts, a generic rent basket has no computed VAT charge. -/
def rentDwelling (s : Spend) (x : SpendX) : Bool :=
  s.good == .rent && BsGlobal.BsSub.ofText x.sub == BsGlobal.BsSub.«dwellingRental»

def rentCommercial (s : Spend) (x : SpendX) : Bool :=
  s.good == .rent && BsGlobal.BsSub.ofText x.sub == BsGlobal.BsSub.«commercialPremisesRental»

def vatRentOrdinary : Vat :=
  { vatOrdinary with classOf := fun gd =>
      if gd == .rent then .standard else vatOrdinary.classOf gd }

-- provenance: property (well-formedness of the parameter record)
theorem vatRentOrdinary_valid : TaxKernel.Global.Vat.wf vatRentOrdinary = true := by decide

def rentStatute : String :=
  "VAT Act (Reprint as at 1 July 2024) s. 2, s. 7, Second Schedule Part I item (5): only rental of a dwelling used or intended for a natural person's residence, excluding commercial rental establishments/enterprises, is exempt; ordinary 10% on taxable commercial-premises rent under s. 6(1)(c) as substituted by 2025 Act s. 3"

/-! Acts No. 3/2025 s. 3/Fourth Schedule and No. 4/2026 s. 3/Part III
list heading 03.02: "Fish, fresh or chilled, excluding fish fillets and other
fish meat of Heading 03.04." The input sub fact asserts this heading and
qualifying unprepared food-store supply. Acts No. 3/2025 and No. 4/2026
also list heading 02.07 "Meat and edible offal, of the poultry of
Heading 01.05, fresh, chilled or frozen" and heading 04.01 "Milk
and cream, not concentrated nor containing added sugar or other
sweetening matter." Their sub facts assert those product limits. Acts No. 3/2025 and
No. 4/2026 also list heading 07.01 "Potatoes, fresh or chilled"
and 07.02 "Tomatoes, fresh or chilled"; their sub facts assert
the product and fresh/chilled conditions. Acts No. 3/2025 and
No. 4/2026 also list heading 07.03 fresh/chilled alliums and heading
07.04 fresh/chilled edible brassicas; their sub facts assert these
product conditions. -/
def reducedFood25 (s : Spend) (x : SpendX) (year : Nat) : Bool :=
  s.good == .food &&
  [BsGlobal.BsSub.«foodStoreUnpreparedWheat», BsGlobal.BsSub.«foodStoreUnpreparedRice», BsGlobal.BsSub.«foodStoreUnpreparedBovine0201», BsGlobal.BsSub.«foodStoreUnpreparedFish0302», BsGlobal.BsSub.«foodStoreUnpreparedPoultry0207», BsGlobal.BsSub.«foodStoreUnpreparedMilk0401», BsGlobal.BsSub.«foodStoreUnpreparedPotatoes0701», BsGlobal.BsSub.«foodStoreUnpreparedTomatoes0702», BsGlobal.BsSub.«foodStoreUnpreparedAlliums0703», BsGlobal.BsSub.«foodStoreUnpreparedBrassicas0704»].contains (BsGlobal.BsSub.ofText x.sub) &&
  decide ((dayOfYear? year x.date.text).getD (startDay year "2025-07-01") ≥
    startDay year "2025-04-01")

/-! Act No. 45 of 2025 ss. 1(3), 22(f), held PDF SHA256
ddc95efcd6c08d1415a00abd8c2544e391239064b06b6cbbda97259863900d34:
the new Fourth Schedule Part II lists selected medical supplies from 1 September 2025.
The input sub fact asserts Part II membership and sale unprepared by a food store. -/
def vatMedical : Vat :=
  { vatOrdinary with classOf := fun gd =>
      if gd == .medicines then .reduced else vatOrdinary.classOf gd }

-- provenance: property (well-formedness of the parameter record)
theorem vatMedical_valid : TaxKernel.Global.Vat.wf vatMedical = true := by decide

def reducedMedical25 (s : Spend) (x : SpendX) (year : Nat) : Bool :=
  s.good == .medicines && BsGlobal.BsSub.ofText x.sub == BsGlobal.BsSub.«foodStoreUnpreparedMedicalPartII» &&
  decide ((dayOfYear? year x.date.text).getD (startDay year "2025-07-01") ≥
    startDay year "2025-09-01")

def vatMedicalStatute : String :=
  "VAT (Amendment) (No. 2) Act 2025 ss. 1(3), 22(f): Fourth Schedule Part II selected medical supplies at 5 % from 1 September 2025, subject to VAT Act s. 6(1)(b) food-store and unprepared conditions"

/-! The canonical undated basket is spread over the year. Qualified food changed
rate on 1 April 2025 and listed medical supplies on 1 September 2025. -/
def foodPeriods25 : DatedVat :=
  { periods := [{ vat := vatOrdinary, statute := vatStatute ++ "; before 1 April 2025" },
                { start := some (TaxKernel.Global.CalDay.ymd 2025 4 1), vat := vat, statute := vatStatute }] }

def medicalPeriods25 : DatedVat :=
  { periods := [{ vat := vatOrdinary, statute := vatStatute ++ "; before 1 September 2025" },
                { start := some (TaxKernel.Global.CalDay.ymd 2025 9 1), vat := vatMedical, statute := vatMedicalStatute }] }

def vatF : Family :=
  { name := "Value Added Tax", covers := [.vat],
    run := fun _ g _ =>
      let items := consumptionX g
      let undatedFood := items.filter fun sx =>
        sx.1.good == .food &&
        [BsGlobal.BsSub.«foodStoreUnpreparedWheat», BsGlobal.BsSub.«foodStoreUnpreparedRice», BsGlobal.BsSub.«foodStoreUnpreparedBovine0201», BsGlobal.BsSub.«foodStoreUnpreparedFish0302», BsGlobal.BsSub.«foodStoreUnpreparedPoultry0207», BsGlobal.BsSub.«foodStoreUnpreparedMilk0401», BsGlobal.BsSub.«foodStoreUnpreparedPotatoes0701», BsGlobal.BsSub.«foodStoreUnpreparedTomatoes0702», BsGlobal.BsSub.«foodStoreUnpreparedAlliums0703», BsGlobal.BsSub.«foodStoreUnpreparedBrassicas0704»].contains (BsGlobal.BsSub.ofText sx.2.sub) &&
        (dayOfYear? g.year sx.2.date.text).isNone
      let undatedMedical := items.filter fun sx =>
        sx.1.good == .medicines && BsGlobal.BsSub.ofText sx.2.sub == BsGlobal.BsSub.«foodStoreUnpreparedMedicalPartII» &&
        (dayOfYear? g.year sx.2.date.text).isNone
      let datedItems := items.filter fun sx =>
        !((sx.1.good == .food &&
           [BsGlobal.BsSub.«foodStoreUnpreparedWheat», BsGlobal.BsSub.«foodStoreUnpreparedRice», BsGlobal.BsSub.«foodStoreUnpreparedBovine0201», BsGlobal.BsSub.«foodStoreUnpreparedFish0302», BsGlobal.BsSub.«foodStoreUnpreparedPoultry0207», BsGlobal.BsSub.«foodStoreUnpreparedMilk0401», BsGlobal.BsSub.«foodStoreUnpreparedPotatoes0701», BsGlobal.BsSub.«foodStoreUnpreparedTomatoes0702», BsGlobal.BsSub.«foodStoreUnpreparedAlliums0703», BsGlobal.BsSub.«foodStoreUnpreparedBrassicas0704»].contains (BsGlobal.BsSub.ofText sx.2.sub)) ||
          (sx.1.good == .medicines && BsGlobal.BsSub.ofText sx.2.sub == BsGlobal.BsSub.«foodStoreUnpreparedMedicalPartII»)) ||
          (dayOfYear? g.year sx.2.date.text).isSome
      let reducedFoodItems := (datedItems.filter fun sx => reducedFood25 sx.1 sx.2 g.year).map Prod.fst
      let reducedMedicalItems := (datedItems.filter fun sx => reducedMedical25 sx.1 sx.2 g.year).map Prod.fst
      let utilityStandardItems := (datedItems.filter fun sx => utilityAboveCap sx.1 sx.2).map Prod.fst
      let publicHealthItems := (datedItems.filter fun sx => publicMedicalService sx.1 sx.2).map Prod.fst
      let careItems := (datedItems.filter fun sx => careFacilityExempt sx.1 sx.2).map Prod.fst
      let aircraftItems := (datedItems.filter fun sx => aircraftServiceExempt sx.1 sx.2).map Prod.fst
      let religiousItems := (datedItems.filter fun sx => religiousServiceExempt sx.1 sx.2).map Prod.fst
      let charityItems := (datedItems.filter fun sx => charityServiceExempt sx.1 sx.2).map Prod.fst
      let internationalPassengerItems := (datedItems.filter fun sx => internationalPassengerSegment sx.1 sx.2).map Prod.fst
      let continuousPassengerItems := (datedItems.filter fun sx => continuousInternationalDomesticPassengerSegment sx.1 sx.2).map Prod.fst
      let exemptInsuranceItems := (datedItems.filter fun sx => insuranceExempt sx.1 sx.2).map Prod.fst
      let feeFinancialItems := (datedItems.filter fun sx => financialExplicitFee sx.1 sx.2).map Prod.fst
      let exemptEducationItems := (datedItems.filter fun sx => educationExempt sx.1 sx.2).map Prod.fst
      let daycareItems := (datedItems.filter fun sx => daycareExempt sx.1 sx.2).map Prod.fst
      let dwellingRentItems := (datedItems.filter fun sx => rentDwelling sx.1 sx.2).map Prod.fst
      let commercialRentItems := (datedItems.filter fun sx => rentCommercial sx.1 sx.2).map Prod.fst
      let ordinaryHealthItems := (datedItems.filter fun sx =>
        sx.1.good == .health && !publicMedicalService sx.1 sx.2 &&
        !careFacilityExempt sx.1 sx.2).map Prod.fst
      let ordinaryItems := (datedItems.filter fun sx =>
        !reducedFood25 sx.1 sx.2 g.year && !reducedMedical25 sx.1 sx.2 g.year &&
        !utilityAboveCap sx.1 sx.2 && !insuranceExempt sx.1 sx.2 &&
        !financialExplicitFee sx.1 sx.2 && !educationExempt sx.1 sx.2 &&
        !daycareExempt sx.1 sx.2 && !aircraftServiceExempt sx.1 sx.2 &&
        !religiousServiceExempt sx.1 sx.2 && !charityServiceExempt sx.1 sx.2 &&
        !internationalPassengerSegment sx.1 sx.2 &&
        !continuousInternationalDomesticPassengerSegment sx.1 sx.2 &&
        sx.1.good != .health && sx.1.good != .rent).map Prod.fst
      (if ordinaryItems.isEmpty then [] else [vatOrdinary.basketCharge ordinaryItems vatStatute]) ++
      (if exemptInsuranceItems.isEmpty then [] else
        [vat.basketCharge exemptInsuranceItems insuranceStatute]) ++
      (if feeFinancialItems.isEmpty then [] else
        [vatFinancialOrdinary.basketCharge feeFinancialItems financialStatute]) ++
      (if exemptEducationItems.isEmpty then [] else
        [vat.basketCharge exemptEducationItems educationStatute]) ++
      (if daycareItems.isEmpty then [] else
        [vat.basketCharge daycareItems daycareStatute]) ++
      (if dwellingRentItems.isEmpty then [] else
        [vat.basketCharge dwellingRentItems rentStatute]) ++
      (if commercialRentItems.isEmpty then [] else
        [vatRentOrdinary.basketCharge commercialRentItems rentStatute]) ++
      (if ordinaryHealthItems.isEmpty then [] else
        [vatHealthOrdinary.basketCharge ordinaryHealthItems healthStatute]) ++
      (if publicHealthItems.isEmpty then [] else
        [vatOrdinary.basketCharge publicHealthItems healthStatute]) ++
      (if careItems.isEmpty then [] else
        [vatOrdinary.basketCharge careItems careStatute]) ++
      (if aircraftItems.isEmpty then [] else
        [vatSpecialServiceExempt.basketCharge aircraftItems aircraftServiceStatute]) ++
      (if religiousItems.isEmpty then [] else
        [vatSpecialServiceExempt.basketCharge religiousItems religiousServiceStatute]) ++
      (if charityItems.isEmpty then [] else
        [vatSpecialServiceExempt.basketCharge charityItems charityServiceStatute]) ++
      (if internationalPassengerItems.isEmpty then [] else
        [vatInternationalTransport.basketCharge internationalPassengerItems internationalPassengerStatute]) ++
      (if continuousPassengerItems.isEmpty then [] else
        [vatInternationalTransport.basketCharge continuousPassengerItems continuousPassengerStatute]) ++
      (if utilityStandardItems.isEmpty then [] else
        [vatUtilityOrdinary.basketCharge utilityStandardItems utilityStatute]) ++
      (if reducedFoodItems.isEmpty then [] else [vat.basketCharge reducedFoodItems vatStatute]) ++
      (if reducedMedicalItems.isEmpty then [] else
        [vatMedical.basketCharge reducedMedicalItems vatMedicalStatute]) ++
      foodPeriods25.basketChargesOf g.year undatedFood ++
      medicalPeriods25.basketChargesOf g.year undatedMedical ++
      (if g.entity == .company && !g.company.sales.isEmpty then
        [vatOrdinary.businessCharge g.company vatStatute] else []) }

def families : List Family := [vatF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when ((g.consumption.any fun s => s.good == .food) ||
        (g.company.sales.any fun s => s.good == .food) ||
        (g.company.inputs.any fun s => s.good == .food))
    "food: the 2025 Act s. 3/Fourth Schedule gives 5 % from 1 April only to listed unprepared food sold by a food store; explicit wheat/rice/bovine 02.01/fish 03.02/poultry 02.07/milk 04.01/potatoes 07.01/tomatoes 07.02/alliums 07.03/brassicas 07.04 sub facts assert eligibility. Other food is charged at 10 % pending eligibility facts; other listed foods and qualified company supplies are not computed. Undated qualified basket lines are spread over the rate boundary."
  ++ when ((g.consumption.any fun s => s.good == .medicines) ||
        (g.company.sales.any fun s => s.good == .medicines) ||
        (g.company.inputs.any fun s => s.good == .medicines))
    "medical: Act No. 45 of 2025 ss. 1(3), 22(f) reduces listed Part II supplies to 5 % from 1 September 2025 when sold unprepared by a food store. The explicit sub fact asserts these conditions; unclassified supplies use 10 % and eligible company supplies are not computed."
  ++ when (g.consumption.any fun s => s.good == .electricity || s.good == .water) "utility supplies: First Schedule Part I item 14 zero rates electricity up to $400 and water up to $50 per billing cycle. sub=singleBillingCycle confirms the line is one bill; inclusive amounts over $440/$55 are certainly above the caps and use ordinary 10%. Other basket lines retain a zero lower bound because their billing cycles or value basis are not known; company utility eligibility is not computed."
  ++ when ((g.consumption.any fun s => s.good == .health) ||
        (g.company.sales.any fun s => s.good == .health) ||
        (g.company.inputs.any fun s => s.good == .health))
    "medical services: VAT Act s. 7/Second Schedule Part I item (3) exempts public-facility care to a public patient under regulations; item (10) exempts direct facility services to specified persons in need of care. Explicit sub facts assert those conditions. Other household medical services use ordinary 10% pending exemption facts; company service classification is not computed."
  ++ when ((g.consumption.any fun s => s.good == .insurance) ||
        (g.company.sales.any fun s => s.good == .insurance) ||
        (g.company.inputs.any fun s => s.good == .insurance))
    "insurance: VAT Act s. 7/Second Schedule Part I item (1) exempts only qualifying life insurance, annuities, savings products and owner-occupied-dwelling contracts by permitted insurers in or from The Bahamas, subject to s. 14(11). Explicit qualified sub facts assert the conditions. Other insurance uses ordinary 10%; company exemption classification is not computed."
  ++ when ((g.consumption.any fun s => s.good == .financial) ||
        (g.company.sales.any fun s => s.good == .financial) ||
        (g.company.inputs.any fun s => s.good == .financial))
    "financial services: VAT Act s. 7/Second Schedule Part I item (2)(b) excludes domestic services for an explicit fee; sub=domesticExplicitFee asserts those facts and uses ordinary 10%. Other financial services retain a zero lower bound; regulatory exemption, First Schedule Part II item (9) and company classifications are not computed."
  ++ when ((g.consumption.any fun s => s.good == .education) ||
        (g.company.sales.any fun s => s.good == .education) ||
        (g.company.inputs.any fun s => s.good == .education))
    "education: VAT Act s. 7/Second Schedule Part I item (4) exempts tuition-funded education in a prescribed course; item (9) exempts daycare-business services including afterschool care. Explicit sub facts assert these conditions. Other education uses ordinary 10%; company eligibility is not independently computed."
  ++ when ((g.consumption.any fun s => s.good == .rent) ||
        (g.company.sales.any fun s => s.good == .rent) ||
        (g.company.inputs.any fun s => s.good == .rent))
    "rent: VAT Act s. 2/s. 7/Second Schedule Part I item (5) exempts a residential dwelling rental, excluding commercial rental establishments/enterprises. sub=dwellingRental asserts that class; sub=commercialPremisesRental asserts taxable non-dwelling premises. Generic household rent has no computed charge without premises facts; company rental classification is not computed."
  ++ when (g.consumption.any fun s => s.good == .cigarettes || s.good == .tobaccoOther || s.good == .beer || s.good == .wine || s.good == .spirits || s.good == .petrol || s.good == .diesel) "excise tax on alcohol, tobacco and fuel not modelled"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 1100 } == 100
#guard vat.embedded { good := .food, amount := 1050 } == 50
#guard vatOrdinary.embedded { good := .food, amount := 1100 } == 100
#guard reducedFood25 { good := .food, amount := 1100 } { sub := "foodStoreUnpreparedWheat", date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 4 1)) } 2025
#guard !reducedFood25 { good := .food, amount := 1100 } { sub := "foodStoreUnpreparedWheat", date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 3 31)) } 2025
#guard vat.embedded { good := .electricity, amount := 1100 } == 0
#guard vat.embedded { good := .medicines, amount := 1100 } == 100
#guard vatMedical.embedded { good := .medicines, amount := 1100 } == 52
#guard reducedMedical25 { good := .medicines, amount := 1100 }
  { sub := BsGlobal.BsSub.«foodStoreUnpreparedMedicalPartII».text, date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 9 1)) } 2025
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard !reducedMedical25 { good := .medicines, amount := 1100 }
  { sub := BsGlobal.BsSub.«foodStoreUnpreparedMedicalPartII».text, date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 8 31)) } 2025

-- provenance: statute (VAT Act First Schedule Part I item 14: electricity «$400.00 or below per billing cycle», water «$50.00 or below»; inclusive of 10 %: 440 / 55)
#guard utilityAboveCap { good := .electricity, amount := 441 } { sub := "singleBillingCycle" }
#guard !utilityAboveCap { good := .electricity, amount := 440 } { sub := "singleBillingCycle" }
#guard utilityAboveCap { good := .water, amount := 56 } { sub := "singleBillingCycle" }
#guard !utilityAboveCap { good := .water, amount := 55 } { sub := "singleBillingCycle" }

end BsGlobal.Consumption
