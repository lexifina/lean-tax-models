import TaxKernel.Global2.InputVocab

/-!
# CnhkGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`CnhkSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace CnhkGlobal

inductive CnhkSub where
  | unstated
  | «dutiableSingleBottleValue»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def CnhkSub.ofText : String → CnhkSub
  | "" => .unstated
  | "dutiableSingleBottleValue" => .«dutiableSingleBottleValue»
  | t => .other t

def CnhkSub.text : CnhkSub → String
  | .unstated => ""
  | .«dutiableSingleBottleValue» => "dutiableSingleBottleValue"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def CnhkSub.declared : CnhkSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def CnhkSub.vocab : List String := ["dutiableSingleBottleValue"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def CnhkSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "CnhkSub (the sub-categories this model's rules and tables name)"
    (fun t => (CnhkSub.ofText t).declared || CnhkSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard CnhkSub.vocab.all (fun t => (CnhkSub.ofText t).text == t && (CnhkSub.ofText t).declared)
  && (CnhkSub.vocab.map CnhkSub.ofText).eraseDups.length == CnhkSub.vocab.length
  && CnhkSub.ofText "" == .unstated && CnhkSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(CnhkSub.ofText "zz-not-a-sub-D10").declared

end CnhkGlobal
