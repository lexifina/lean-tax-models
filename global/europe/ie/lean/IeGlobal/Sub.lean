import TaxKernel.Global2.InputVocab

/-!
# IeGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`IeSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace IeGlobal

inductive IeSub where
  | unstated
  | «bakery»
  | «childrens»
  | «confectionery»
  | «hotTakeaway»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def IeSub.ofText : String → IeSub
  | "" => .unstated
  | "bakery" => .«bakery»
  | "childrens" => .«childrens»
  | "confectionery" => .«confectionery»
  | "hotTakeaway" => .«hotTakeaway»
  | t => .other t

def IeSub.text : IeSub → String
  | .unstated => ""
  | .«bakery» => "bakery"
  | .«childrens» => "childrens"
  | .«confectionery» => "confectionery"
  | .«hotTakeaway» => "hotTakeaway"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def IeSub.declared : IeSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def IeSub.vocab : List String := ["bakery", "childrens", "confectionery", "hotTakeaway"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def IeSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "IeSub (the sub-categories this model's rules and tables name)"
    (fun t => (IeSub.ofText t).declared || IeSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard IeSub.vocab.all (fun t => (IeSub.ofText t).text == t && (IeSub.ofText t).declared)
  && (IeSub.vocab.map IeSub.ofText).eraseDups.length == IeSub.vocab.length
  && IeSub.ofText "" == .unstated && IeSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(IeSub.ofText "zz-not-a-sub-D10").declared

end IeGlobal
