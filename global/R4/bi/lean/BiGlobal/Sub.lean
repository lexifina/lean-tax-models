import TaxKernel.Global2.InputVocab

/-!
# BiGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`BiSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace BiGlobal

inductive BiSub where
  | unstated
  | «kingSizeStatutoryValue»
  | «statutoryExciseValue»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def BiSub.ofText : String → BiSub
  | "" => .unstated
  | "kingSizeStatutoryValue" => .«kingSizeStatutoryValue»
  | "statutoryExciseValue" => .«statutoryExciseValue»
  | t => .other t

def BiSub.text : BiSub → String
  | .unstated => ""
  | .«kingSizeStatutoryValue» => "kingSizeStatutoryValue"
  | .«statutoryExciseValue» => "statutoryExciseValue"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def BiSub.declared : BiSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def BiSub.vocab : List String := ["kingSizeStatutoryValue", "statutoryExciseValue"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def BiSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "BiSub (the sub-categories this model's rules and tables name)"
    (fun t => (BiSub.ofText t).declared || BiSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard BiSub.vocab.all (fun t => (BiSub.ofText t).text == t && (BiSub.ofText t).declared)
  && (BiSub.vocab.map BiSub.ofText).eraseDups.length == BiSub.vocab.length
  && BiSub.ofText "" == .unstated && BiSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(BiSub.ofText "zz-not-a-sub-D10").declared

end BiGlobal
