import TaxKernel.Global2.InputVocab

/-!
# LcGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`LcSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace LcGlobal

inductive LcSub where
  | unstated
  | «afterSchoolCare»
  | «daycareService»
  | «documentedFuelSupply»
  | «documentedPhotovoltaicInstallationService»
  | «educationalPrinting»
  | «electiveCosmeticService»
  | «electricityReconnectionService»
  | «nonbankDebtCollectionService»
  | «nonbankFactoringService»
  | «nonbankSecuritiesCustodyService»
  | «officePremisesLease»
  | «onSiteNursingHomeCare»
  | «onSiteResidentialFacilityCare»
  | «retailPremisesLease»
  | «standaloneDomesticFreightService»
  | «standaloneNoninstitutionalTuition»
  | «veterinaryService»
  | «waterReconnectionService»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def LcSub.ofText : String → LcSub
  | "" => .unstated
  | "afterSchoolCare" => .«afterSchoolCare»
  | "daycareService" => .«daycareService»
  | "documentedFuelSupply" => .«documentedFuelSupply»
  | "documentedPhotovoltaicInstallationService" => .«documentedPhotovoltaicInstallationService»
  | "educationalPrinting" => .«educationalPrinting»
  | "electiveCosmeticService" => .«electiveCosmeticService»
  | "electricityReconnectionService" => .«electricityReconnectionService»
  | "nonbankDebtCollectionService" => .«nonbankDebtCollectionService»
  | "nonbankFactoringService" => .«nonbankFactoringService»
  | "nonbankSecuritiesCustodyService" => .«nonbankSecuritiesCustodyService»
  | "officePremisesLease" => .«officePremisesLease»
  | "onSiteNursingHomeCare" => .«onSiteNursingHomeCare»
  | "onSiteResidentialFacilityCare" => .«onSiteResidentialFacilityCare»
  | "retailPremisesLease" => .«retailPremisesLease»
  | "standaloneDomesticFreightService" => .«standaloneDomesticFreightService»
  | "standaloneNoninstitutionalTuition" => .«standaloneNoninstitutionalTuition»
  | "veterinaryService" => .«veterinaryService»
  | "waterReconnectionService" => .«waterReconnectionService»
  | t => .other t

def LcSub.text : LcSub → String
  | .unstated => ""
  | .«afterSchoolCare» => "afterSchoolCare"
  | .«daycareService» => "daycareService"
  | .«documentedFuelSupply» => "documentedFuelSupply"
  | .«documentedPhotovoltaicInstallationService» => "documentedPhotovoltaicInstallationService"
  | .«educationalPrinting» => "educationalPrinting"
  | .«electiveCosmeticService» => "electiveCosmeticService"
  | .«electricityReconnectionService» => "electricityReconnectionService"
  | .«nonbankDebtCollectionService» => "nonbankDebtCollectionService"
  | .«nonbankFactoringService» => "nonbankFactoringService"
  | .«nonbankSecuritiesCustodyService» => "nonbankSecuritiesCustodyService"
  | .«officePremisesLease» => "officePremisesLease"
  | .«onSiteNursingHomeCare» => "onSiteNursingHomeCare"
  | .«onSiteResidentialFacilityCare» => "onSiteResidentialFacilityCare"
  | .«retailPremisesLease» => "retailPremisesLease"
  | .«standaloneDomesticFreightService» => "standaloneDomesticFreightService"
  | .«standaloneNoninstitutionalTuition» => "standaloneNoninstitutionalTuition"
  | .«veterinaryService» => "veterinaryService"
  | .«waterReconnectionService» => "waterReconnectionService"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def LcSub.declared : LcSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def LcSub.vocab : List String := ["afterSchoolCare", "daycareService", "documentedFuelSupply", "documentedPhotovoltaicInstallationService", "educationalPrinting", "electiveCosmeticService", "electricityReconnectionService", "nonbankDebtCollectionService", "nonbankFactoringService", "nonbankSecuritiesCustodyService", "officePremisesLease", "onSiteNursingHomeCare", "onSiteResidentialFacilityCare", "retailPremisesLease", "standaloneDomesticFreightService", "standaloneNoninstitutionalTuition", "veterinaryService", "waterReconnectionService"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def LcSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "LcSub (the sub-categories this model's rules and tables name)"
    (fun t => (LcSub.ofText t).declared || LcSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard LcSub.vocab.all (fun t => (LcSub.ofText t).text == t && (LcSub.ofText t).declared)
  && (LcSub.vocab.map LcSub.ofText).eraseDups.length == LcSub.vocab.length
  && LcSub.ofText "" == .unstated && LcSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(LcSub.ofText "zz-not-a-sub-D10").declared

end LcGlobal
