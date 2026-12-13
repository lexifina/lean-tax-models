import TaxKernel.Global2.InputVocab

/-!
# HnGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`HnSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace HnGlobal

inductive HnSub where
  | unstated
  | «aguardiente»
  | «rum»
  | «sweetenedDrinks»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def HnSub.ofText : String → HnSub
  | "" => .unstated
  | "aguardiente" => .«aguardiente»
  | "rum" => .«rum»
  | "sweetenedDrinks" => .«sweetenedDrinks»
  | t => .other t

def HnSub.text : HnSub → String
  | .unstated => ""
  | .«aguardiente» => "aguardiente"
  | .«rum» => "rum"
  | .«sweetenedDrinks» => "sweetenedDrinks"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def HnSub.declared : HnSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def HnSub.vocab : List String := ["aguardiente", "rum", "sweetenedDrinks"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def HnSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "HnSub (the sub-categories this model's rules and tables name)"
    (fun t => (HnSub.ofText t).declared || HnSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard HnSub.vocab.all (fun t => (HnSub.ofText t).text == t && (HnSub.ofText t).declared)
  && (HnSub.vocab.map HnSub.ofText).eraseDups.length == HnSub.vocab.length
  && HnSub.ofText "" == .unstated && HnSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(HnSub.ofText "zz-not-a-sub-D10").declared

end HnGlobal
