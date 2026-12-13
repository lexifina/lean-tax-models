import TaxKernel.Global2.InputVocab

/-!
# CrGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`CrSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace CrGlobal

inductive CrSub where
  | unstated
  | «carbonated»
  | «softDrinks»
  | «sweetenedDrinks»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def CrSub.ofText : String → CrSub
  | "" => .unstated
  | "carbonated" => .«carbonated»
  | "softDrinks" => .«softDrinks»
  | "sweetenedDrinks" => .«sweetenedDrinks»
  | t => .other t

def CrSub.text : CrSub → String
  | .unstated => ""
  | .«carbonated» => "carbonated"
  | .«softDrinks» => "softDrinks"
  | .«sweetenedDrinks» => "sweetenedDrinks"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def CrSub.declared : CrSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def CrSub.vocab : List String := ["carbonated", "softDrinks", "sweetenedDrinks"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def CrSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "CrSub (the sub-categories this model's rules and tables name)"
    (fun t => (CrSub.ofText t).declared || CrSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard CrSub.vocab.all (fun t => (CrSub.ofText t).text == t && (CrSub.ofText t).declared)
  && (CrSub.vocab.map CrSub.ofText).eraseDups.length == CrSub.vocab.length
  && CrSub.ofText "" == .unstated && CrSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(CrSub.ofText "zz-not-a-sub-D10").declared

end CrGlobal
