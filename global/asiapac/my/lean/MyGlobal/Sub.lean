import TaxKernel.Global2.InputVocab

/-!
# MyGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`MySub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace MyGlobal

inductive MySub where
  | unstated
  | «cigars»
  | «heatedTobacco»
  | «sweetenedDrinks»
  | «sweetenedMixes»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def MySub.ofText : String → MySub
  | "" => .unstated
  | "cigars" => .«cigars»
  | "heatedTobacco" => .«heatedTobacco»
  | "sweetenedDrinks" => .«sweetenedDrinks»
  | "sweetenedMixes" => .«sweetenedMixes»
  | t => .other t

def MySub.text : MySub → String
  | .unstated => ""
  | .«cigars» => "cigars"
  | .«heatedTobacco» => "heatedTobacco"
  | .«sweetenedDrinks» => "sweetenedDrinks"
  | .«sweetenedMixes» => "sweetenedMixes"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def MySub.declared : MySub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def MySub.vocab : List String := ["cigars", "heatedTobacco", "sweetenedDrinks", "sweetenedMixes"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def MySub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "MySub (the sub-categories this model's rules and tables name)"
    (fun t => (MySub.ofText t).declared || MySub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard MySub.vocab.all (fun t => (MySub.ofText t).text == t && (MySub.ofText t).declared)
  && (MySub.vocab.map MySub.ofText).eraseDups.length == MySub.vocab.length
  && MySub.ofText "" == .unstated && MySub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(MySub.ofText "zz-not-a-sub-D10").declared

end MyGlobal
