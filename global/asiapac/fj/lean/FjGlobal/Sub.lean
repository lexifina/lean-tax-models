import TaxKernel.Global2.InputVocab

/-!
# FjGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`FjSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace FjGlobal

inductive FjSub where
  | unstated
  | «ale»
  | «denatured»
  | «ethylAlcohol»
  | «fijiTobaccoOnly»
  | «foreignTobaccoOnly»
  | «liqueur»
  | «neutralSpirits»
  | «otherSpirits»
  | «porter»
  | «readyToDrink»
  | «sparkling»
  | «standardMalt»
  | «standardWhisky»
  | «still»
  | «stout»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def FjSub.ofText : String → FjSub
  | "" => .unstated
  | "ale" => .«ale»
  | "denatured" => .«denatured»
  | "ethylAlcohol" => .«ethylAlcohol»
  | "fijiTobaccoOnly" => .«fijiTobaccoOnly»
  | "foreignTobaccoOnly" => .«foreignTobaccoOnly»
  | "liqueur" => .«liqueur»
  | "neutralSpirits" => .«neutralSpirits»
  | "otherSpirits" => .«otherSpirits»
  | "porter" => .«porter»
  | "readyToDrink" => .«readyToDrink»
  | "sparkling" => .«sparkling»
  | "standardMalt" => .«standardMalt»
  | "standardWhisky" => .«standardWhisky»
  | "still" => .«still»
  | "stout" => .«stout»
  | t => .other t

def FjSub.text : FjSub → String
  | .unstated => ""
  | .«ale» => "ale"
  | .«denatured» => "denatured"
  | .«ethylAlcohol» => "ethylAlcohol"
  | .«fijiTobaccoOnly» => "fijiTobaccoOnly"
  | .«foreignTobaccoOnly» => "foreignTobaccoOnly"
  | .«liqueur» => "liqueur"
  | .«neutralSpirits» => "neutralSpirits"
  | .«otherSpirits» => "otherSpirits"
  | .«porter» => "porter"
  | .«readyToDrink» => "readyToDrink"
  | .«sparkling» => "sparkling"
  | .«standardMalt» => "standardMalt"
  | .«standardWhisky» => "standardWhisky"
  | .«still» => "still"
  | .«stout» => "stout"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def FjSub.declared : FjSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def FjSub.vocab : List String := ["ale", "denatured", "ethylAlcohol", "fijiTobaccoOnly", "foreignTobaccoOnly", "liqueur", "neutralSpirits", "otherSpirits", "porter", "readyToDrink", "sparkling", "standardMalt", "standardWhisky", "still", "stout"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def FjSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "FjSub (the sub-categories this model's rules and tables name)"
    (fun t => (FjSub.ofText t).declared || FjSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard FjSub.vocab.all (fun t => (FjSub.ofText t).text == t && (FjSub.ofText t).declared)
  && (FjSub.vocab.map FjSub.ofText).eraseDups.length == FjSub.vocab.length
  && FjSub.ofText "" == .unstated && FjSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(FjSub.ofText "zz-not-a-sub-D10").declared

end FjGlobal
