import TaxKernel.Global2.InputVocab

/-!
# BsGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`BsSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace BsGlobal

inductive BsSub where
  | unstated
  | «commercialPremisesRental»
  | «continuousInternationalDomesticPassengerSegment»
  | «daycareBusinessService»
  | «directCareFacilityEligiblePerson»
  | «directNonTaxableNonresidentAircraftHandling»
  | «directNonTaxableNonresidentAircraftVesselOperation»
  | «domesticExplicitFee»
  | «domesticRawAgriculturalFood»
  | «dwellingRental»
  | «foodStoreUnpreparedAlliums0703»
  | «foodStoreUnpreparedBovine0201»
  | «foodStoreUnpreparedBrassicas0704»
  | «foodStoreUnpreparedFish0302»
  | «foodStoreUnpreparedMedicalPartII»
  | «foodStoreUnpreparedMilk0401»
  | «foodStoreUnpreparedPotatoes0701»
  | «foodStoreUnpreparedPoultry0207»
  | «foodStoreUnpreparedRice»
  | «foodStoreUnpreparedTomatoes0702»
  | «foodStoreUnpreparedWheat»
  | «internationalPassengerSegment»
  | «medicalPartII»
  | «prescribedTuitionCourse»
  | «publicFacilityPublicPatient»
  | «qualifiedAnnuity»
  | «qualifiedLifeInsurance»
  | «qualifiedOwnerOccupiedDwellingInsurance»
  | «qualifiedSavingsProduct»
  | «recognizedCharityFunctionService»
  | «religiousInstitutionService»
  | «singleBillingCycle»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def BsSub.ofText : String → BsSub
  | "" => .unstated
  | "commercialPremisesRental" => .«commercialPremisesRental»
  | "continuousInternationalDomesticPassengerSegment" => .«continuousInternationalDomesticPassengerSegment»
  | "daycareBusinessService" => .«daycareBusinessService»
  | "directCareFacilityEligiblePerson" => .«directCareFacilityEligiblePerson»
  | "directNonTaxableNonresidentAircraftHandling" => .«directNonTaxableNonresidentAircraftHandling»
  | "directNonTaxableNonresidentAircraftVesselOperation" => .«directNonTaxableNonresidentAircraftVesselOperation»
  | "domesticExplicitFee" => .«domesticExplicitFee»
  | "domesticRawAgriculturalFood" => .«domesticRawAgriculturalFood»
  | "dwellingRental" => .«dwellingRental»
  | "foodStoreUnpreparedAlliums0703" => .«foodStoreUnpreparedAlliums0703»
  | "foodStoreUnpreparedBovine0201" => .«foodStoreUnpreparedBovine0201»
  | "foodStoreUnpreparedBrassicas0704" => .«foodStoreUnpreparedBrassicas0704»
  | "foodStoreUnpreparedFish0302" => .«foodStoreUnpreparedFish0302»
  | "foodStoreUnpreparedMedicalPartII" => .«foodStoreUnpreparedMedicalPartII»
  | "foodStoreUnpreparedMilk0401" => .«foodStoreUnpreparedMilk0401»
  | "foodStoreUnpreparedPotatoes0701" => .«foodStoreUnpreparedPotatoes0701»
  | "foodStoreUnpreparedPoultry0207" => .«foodStoreUnpreparedPoultry0207»
  | "foodStoreUnpreparedRice" => .«foodStoreUnpreparedRice»
  | "foodStoreUnpreparedTomatoes0702" => .«foodStoreUnpreparedTomatoes0702»
  | "foodStoreUnpreparedWheat" => .«foodStoreUnpreparedWheat»
  | "internationalPassengerSegment" => .«internationalPassengerSegment»
  | "medicalPartII" => .«medicalPartII»
  | "prescribedTuitionCourse" => .«prescribedTuitionCourse»
  | "publicFacilityPublicPatient" => .«publicFacilityPublicPatient»
  | "qualifiedAnnuity" => .«qualifiedAnnuity»
  | "qualifiedLifeInsurance" => .«qualifiedLifeInsurance»
  | "qualifiedOwnerOccupiedDwellingInsurance" => .«qualifiedOwnerOccupiedDwellingInsurance»
  | "qualifiedSavingsProduct" => .«qualifiedSavingsProduct»
  | "recognizedCharityFunctionService" => .«recognizedCharityFunctionService»
  | "religiousInstitutionService" => .«religiousInstitutionService»
  | "singleBillingCycle" => .«singleBillingCycle»
  | t => .other t

def BsSub.text : BsSub → String
  | .unstated => ""
  | .«commercialPremisesRental» => "commercialPremisesRental"
  | .«continuousInternationalDomesticPassengerSegment» => "continuousInternationalDomesticPassengerSegment"
  | .«daycareBusinessService» => "daycareBusinessService"
  | .«directCareFacilityEligiblePerson» => "directCareFacilityEligiblePerson"
  | .«directNonTaxableNonresidentAircraftHandling» => "directNonTaxableNonresidentAircraftHandling"
  | .«directNonTaxableNonresidentAircraftVesselOperation» => "directNonTaxableNonresidentAircraftVesselOperation"
  | .«domesticExplicitFee» => "domesticExplicitFee"
  | .«domesticRawAgriculturalFood» => "domesticRawAgriculturalFood"
  | .«dwellingRental» => "dwellingRental"
  | .«foodStoreUnpreparedAlliums0703» => "foodStoreUnpreparedAlliums0703"
  | .«foodStoreUnpreparedBovine0201» => "foodStoreUnpreparedBovine0201"
  | .«foodStoreUnpreparedBrassicas0704» => "foodStoreUnpreparedBrassicas0704"
  | .«foodStoreUnpreparedFish0302» => "foodStoreUnpreparedFish0302"
  | .«foodStoreUnpreparedMedicalPartII» => "foodStoreUnpreparedMedicalPartII"
  | .«foodStoreUnpreparedMilk0401» => "foodStoreUnpreparedMilk0401"
  | .«foodStoreUnpreparedPotatoes0701» => "foodStoreUnpreparedPotatoes0701"
  | .«foodStoreUnpreparedPoultry0207» => "foodStoreUnpreparedPoultry0207"
  | .«foodStoreUnpreparedRice» => "foodStoreUnpreparedRice"
  | .«foodStoreUnpreparedTomatoes0702» => "foodStoreUnpreparedTomatoes0702"
  | .«foodStoreUnpreparedWheat» => "foodStoreUnpreparedWheat"
  | .«internationalPassengerSegment» => "internationalPassengerSegment"
  | .«medicalPartII» => "medicalPartII"
  | .«prescribedTuitionCourse» => "prescribedTuitionCourse"
  | .«publicFacilityPublicPatient» => "publicFacilityPublicPatient"
  | .«qualifiedAnnuity» => "qualifiedAnnuity"
  | .«qualifiedLifeInsurance» => "qualifiedLifeInsurance"
  | .«qualifiedOwnerOccupiedDwellingInsurance» => "qualifiedOwnerOccupiedDwellingInsurance"
  | .«qualifiedSavingsProduct» => "qualifiedSavingsProduct"
  | .«recognizedCharityFunctionService» => "recognizedCharityFunctionService"
  | .«religiousInstitutionService» => "religiousInstitutionService"
  | .«singleBillingCycle» => "singleBillingCycle"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def BsSub.declared : BsSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def BsSub.vocab : List String := ["commercialPremisesRental", "continuousInternationalDomesticPassengerSegment", "daycareBusinessService", "directCareFacilityEligiblePerson", "directNonTaxableNonresidentAircraftHandling", "directNonTaxableNonresidentAircraftVesselOperation", "domesticExplicitFee", "domesticRawAgriculturalFood", "dwellingRental", "foodStoreUnpreparedAlliums0703", "foodStoreUnpreparedBovine0201", "foodStoreUnpreparedBrassicas0704", "foodStoreUnpreparedFish0302", "foodStoreUnpreparedMedicalPartII", "foodStoreUnpreparedMilk0401", "foodStoreUnpreparedPotatoes0701", "foodStoreUnpreparedPoultry0207", "foodStoreUnpreparedRice", "foodStoreUnpreparedTomatoes0702", "foodStoreUnpreparedWheat", "internationalPassengerSegment", "medicalPartII", "prescribedTuitionCourse", "publicFacilityPublicPatient", "qualifiedAnnuity", "qualifiedLifeInsurance", "qualifiedOwnerOccupiedDwellingInsurance", "qualifiedSavingsProduct", "recognizedCharityFunctionService", "religiousInstitutionService", "singleBillingCycle"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def BsSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "BsSub (the sub-categories this model's rules and tables name)"
    (fun t => (BsSub.ofText t).declared || BsSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard BsSub.vocab.all (fun t => (BsSub.ofText t).text == t && (BsSub.ofText t).declared)
  && (BsSub.vocab.map BsSub.ofText).eraseDups.length == BsSub.vocab.length
  && BsSub.ofText "" == .unstated && BsSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(BsSub.ofText "zz-not-a-sub-D10").declared

end BsGlobal
