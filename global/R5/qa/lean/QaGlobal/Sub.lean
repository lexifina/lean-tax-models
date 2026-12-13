import TaxKernel.Global2.InputVocab

/-!
# QaGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`QaSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace QaGlobal

inductive QaSub where
  | unstated
  | «article4TaxableValue»
  | «energyDrinks»
  | «softDrinks»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def QaSub.ofText : String → QaSub
  | "" => .unstated
  | "article4TaxableValue" => .«article4TaxableValue»
  | "energyDrinks" => .«energyDrinks»
  | "softDrinks" => .«softDrinks»
  | t => .other t

def QaSub.text : QaSub → String
  | .unstated => ""
  | .«article4TaxableValue» => "article4TaxableValue"
  | .«energyDrinks» => "energyDrinks"
  | .«softDrinks» => "softDrinks"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def QaSub.declared : QaSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def QaSub.vocab : List String := ["article4TaxableValue", "energyDrinks", "softDrinks"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def QaSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "QaSub (the sub-categories this model's rules and tables name)"
    (fun t => (QaSub.ofText t).declared || QaSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard QaSub.vocab.all (fun t => (QaSub.ofText t).text == t && (QaSub.ofText t).declared)
  && (QaSub.vocab.map QaSub.ofText).eraseDups.length == QaSub.vocab.length
  && QaSub.ofText "" == .unstated && QaSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(QaSub.ofText "zz-not-a-sub-D10").declared

end QaGlobal
