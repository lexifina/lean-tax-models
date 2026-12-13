import TaxKernel.Global2.InputVocab

/-!
# UyGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`UySub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace UyGlobal

inductive UySub where
  | unstated
  | «statutoryExciseValue»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def UySub.ofText : String → UySub
  | "" => .unstated
  | "statutoryExciseValue" => .«statutoryExciseValue»
  | t => .other t

def UySub.text : UySub → String
  | .unstated => ""
  | .«statutoryExciseValue» => "statutoryExciseValue"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def UySub.declared : UySub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def UySub.vocab : List String := ["statutoryExciseValue"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def UySub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "UySub (the sub-categories this model's rules and tables name)"
    (fun t => (UySub.ofText t).declared || UySub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard UySub.vocab.all (fun t => (UySub.ofText t).text == t && (UySub.ofText t).declared)
  && (UySub.vocab.map UySub.ofText).eraseDups.length == UySub.vocab.length
  && UySub.ofText "" == .unstated && UySub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(UySub.ofText "zz-not-a-sub-D10").declared

end UyGlobal
