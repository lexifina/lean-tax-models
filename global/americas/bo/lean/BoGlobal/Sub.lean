import TaxKernel.Global2.InputVocab

/-!
# BoGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`BoSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace BoGlobal

inductive BoSub where
  | unstated
  | «blackTobacco»
  | «blondTobacco»
  | «crudePetroleum»
  | «maltBeerStatutoryValue»
  | «singaniStatutoryValue»
  | «sparklingStatutoryValue»
  | «stillGrapeWine»
  | «vodkaStatutoryValue»
  | «whiskyStatutoryValue»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def BoSub.ofText : String → BoSub
  | "" => .unstated
  | "blackTobacco" => .«blackTobacco»
  | "blondTobacco" => .«blondTobacco»
  | "crudePetroleum" => .«crudePetroleum»
  | "maltBeerStatutoryValue" => .«maltBeerStatutoryValue»
  | "singaniStatutoryValue" => .«singaniStatutoryValue»
  | "sparklingStatutoryValue" => .«sparklingStatutoryValue»
  | "stillGrapeWine" => .«stillGrapeWine»
  | "vodkaStatutoryValue" => .«vodkaStatutoryValue»
  | "whiskyStatutoryValue" => .«whiskyStatutoryValue»
  | t => .other t

def BoSub.text : BoSub → String
  | .unstated => ""
  | .«blackTobacco» => "blackTobacco"
  | .«blondTobacco» => "blondTobacco"
  | .«crudePetroleum» => "crudePetroleum"
  | .«maltBeerStatutoryValue» => "maltBeerStatutoryValue"
  | .«singaniStatutoryValue» => "singaniStatutoryValue"
  | .«sparklingStatutoryValue» => "sparklingStatutoryValue"
  | .«stillGrapeWine» => "stillGrapeWine"
  | .«vodkaStatutoryValue» => "vodkaStatutoryValue"
  | .«whiskyStatutoryValue» => "whiskyStatutoryValue"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def BoSub.declared : BoSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def BoSub.vocab : List String := ["blackTobacco", "blondTobacco", "crudePetroleum", "maltBeerStatutoryValue", "singaniStatutoryValue", "sparklingStatutoryValue", "stillGrapeWine", "vodkaStatutoryValue", "whiskyStatutoryValue"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def BoSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "BoSub (the sub-categories this model's rules and tables name)"
    (fun t => (BoSub.ofText t).declared || BoSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard BoSub.vocab.all (fun t => (BoSub.ofText t).text == t && (BoSub.ofText t).declared)
  && (BoSub.vocab.map BoSub.ofText).eraseDups.length == BoSub.vocab.length
  && BoSub.ofText "" == .unstated && BoSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(BoSub.ofText "zz-not-a-sub-D10").declared

end BoGlobal
