import TaxKernel.Global2.InputVocab

/-!
# MkGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`MkSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace MkGlobal

inductive MkSub where
  | unstated
  | «chewingTobacco»
  | «eLiquid»
  | «fineCutTobacco»
  | «heatedTobacco»
  | «intermediateAlcohol»
  | «otherSmokingTobacco»
  | «snuffTobacco»
  | «waterpipeTobacco»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def MkSub.ofText : String → MkSub
  | "" => .unstated
  | "chewingTobacco" => .«chewingTobacco»
  | "eLiquid" => .«eLiquid»
  | "fineCutTobacco" => .«fineCutTobacco»
  | "heatedTobacco" => .«heatedTobacco»
  | "intermediateAlcohol" => .«intermediateAlcohol»
  | "otherSmokingTobacco" => .«otherSmokingTobacco»
  | "snuffTobacco" => .«snuffTobacco»
  | "waterpipeTobacco" => .«waterpipeTobacco»
  | t => .other t

def MkSub.text : MkSub → String
  | .unstated => ""
  | .«chewingTobacco» => "chewingTobacco"
  | .«eLiquid» => "eLiquid"
  | .«fineCutTobacco» => "fineCutTobacco"
  | .«heatedTobacco» => "heatedTobacco"
  | .«intermediateAlcohol» => "intermediateAlcohol"
  | .«otherSmokingTobacco» => "otherSmokingTobacco"
  | .«snuffTobacco» => "snuffTobacco"
  | .«waterpipeTobacco» => "waterpipeTobacco"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def MkSub.declared : MkSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def MkSub.vocab : List String := ["chewingTobacco", "eLiquid", "fineCutTobacco", "heatedTobacco", "intermediateAlcohol", "otherSmokingTobacco", "snuffTobacco", "waterpipeTobacco"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def MkSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "MkSub (the sub-categories this model's rules and tables name)"
    (fun t => (MkSub.ofText t).declared || MkSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard MkSub.vocab.all (fun t => (MkSub.ofText t).text == t && (MkSub.ofText t).declared)
  && (MkSub.vocab.map MkSub.ofText).eraseDups.length == MkSub.vocab.length
  && MkSub.ofText "" == .unstated && MkSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(MkSub.ofText "zz-not-a-sub-D10").declared

end MkGlobal
