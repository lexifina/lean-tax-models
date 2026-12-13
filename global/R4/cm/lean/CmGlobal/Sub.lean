import TaxKernel.Global2.InputVocab

/-!
# CmGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`CmSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace CmGlobal

inductive CmSub where
  | unstated
  | «diplomaticReciprocityQuota»
  | «domesticBeer65clNonReturnableValue»
  | «domesticBeer65clReturnableValue»
  | «domesticTobaccoValue»
  | «domesticWhiskyReturnableValue»
  | «domesticWineReturnableValue»
  | «localCassavaFlour»
  | «localMaizeBran»
  | «localMaizeFlour»
  | «localPatateFlour»
  | «super»
  | «superDiplomaticReciprocityQuota»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def CmSub.ofText : String → CmSub
  | "" => .unstated
  | "diplomaticReciprocityQuota" => .«diplomaticReciprocityQuota»
  | "domesticBeer65clNonReturnableValue" => .«domesticBeer65clNonReturnableValue»
  | "domesticBeer65clReturnableValue" => .«domesticBeer65clReturnableValue»
  | "domesticTobaccoValue" => .«domesticTobaccoValue»
  | "domesticWhiskyReturnableValue" => .«domesticWhiskyReturnableValue»
  | "domesticWineReturnableValue" => .«domesticWineReturnableValue»
  | "localCassavaFlour" => .«localCassavaFlour»
  | "localMaizeBran" => .«localMaizeBran»
  | "localMaizeFlour" => .«localMaizeFlour»
  | "localPatateFlour" => .«localPatateFlour»
  | "super" => .«super»
  | "superDiplomaticReciprocityQuota" => .«superDiplomaticReciprocityQuota»
  | t => .other t

def CmSub.text : CmSub → String
  | .unstated => ""
  | .«diplomaticReciprocityQuota» => "diplomaticReciprocityQuota"
  | .«domesticBeer65clNonReturnableValue» => "domesticBeer65clNonReturnableValue"
  | .«domesticBeer65clReturnableValue» => "domesticBeer65clReturnableValue"
  | .«domesticTobaccoValue» => "domesticTobaccoValue"
  | .«domesticWhiskyReturnableValue» => "domesticWhiskyReturnableValue"
  | .«domesticWineReturnableValue» => "domesticWineReturnableValue"
  | .«localCassavaFlour» => "localCassavaFlour"
  | .«localMaizeBran» => "localMaizeBran"
  | .«localMaizeFlour» => "localMaizeFlour"
  | .«localPatateFlour» => "localPatateFlour"
  | .«super» => "super"
  | .«superDiplomaticReciprocityQuota» => "superDiplomaticReciprocityQuota"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def CmSub.declared : CmSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def CmSub.vocab : List String := ["diplomaticReciprocityQuota", "domesticBeer65clNonReturnableValue", "domesticBeer65clReturnableValue", "domesticTobaccoValue", "domesticWhiskyReturnableValue", "domesticWineReturnableValue", "localCassavaFlour", "localMaizeBran", "localMaizeFlour", "localPatateFlour", "super", "superDiplomaticReciprocityQuota"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def CmSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "CmSub (the sub-categories this model's rules and tables name)"
    (fun t => (CmSub.ofText t).declared || CmSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard CmSub.vocab.all (fun t => (CmSub.ofText t).text == t && (CmSub.ofText t).declared)
  && (CmSub.vocab.map CmSub.ofText).eraseDups.length == CmSub.vocab.length
  && CmSub.ofText "" == .unstated && CmSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(CmSub.ofText "zz-not-a-sub-D10").declared

end CmGlobal
