import TaxKernel.Global2.InputVocab

/-!
# GaGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`GaSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace GaGlobal

inductive GaSub where
  | unstated
  | «statutoryExciseValue»
  | «statutoryValue20Pack»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def GaSub.ofText : String → GaSub
  | "" => .unstated
  | "statutoryExciseValue" => .«statutoryExciseValue»
  | "statutoryValue20Pack" => .«statutoryValue20Pack»
  | t => .other t

def GaSub.text : GaSub → String
  | .unstated => ""
  | .«statutoryExciseValue» => "statutoryExciseValue"
  | .«statutoryValue20Pack» => "statutoryValue20Pack"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def GaSub.declared : GaSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def GaSub.vocab : List String := ["statutoryExciseValue", "statutoryValue20Pack"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def GaSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "GaSub (the sub-categories this model's rules and tables name)"
    (fun t => (GaSub.ofText t).declared || GaSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard GaSub.vocab.all (fun t => (GaSub.ofText t).text == t && (GaSub.ofText t).declared)
  && (GaSub.vocab.map GaSub.ofText).eraseDups.length == GaSub.vocab.length
  && GaSub.ofText "" == .unstated && GaSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(GaSub.ofText "zz-not-a-sub-D10").declared

end GaGlobal
