import TaxKernel.Global2.InputVocab

/-!
# VuGlobal.Sub (L057, reviewer D20 2026-12-13)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The tables declare their `sub` with a
constructor of `VuSub` (`.text`); the rules read the text once into `VuSub` with `ofText` and compare constructors:
`unstated` is the empty text, any other text not listed is `other`, kept as given, and meets no constructor, exactly as it
met no literal before. A consumption line whose `sub` is not declared is named in `"assumedInputs"` (`subNotes`,
`GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace VuGlobal

inductive VuSub where
  | unstated
  | «preparedCerealOther»
  | «preparedCerealSnack»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def VuSub.ofText : String → VuSub
  | "" => .unstated
  | "preparedCerealOther" => .«preparedCerealOther»
  | "preparedCerealSnack" => .«preparedCerealSnack»
  | t => .other t

def VuSub.text : VuSub → String
  | .unstated => ""
  | .«preparedCerealOther» => "preparedCerealOther"
  | .«preparedCerealSnack» => "preparedCerealSnack"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def VuSub.declared : VuSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def VuSub.vocab : List String := ["preparedCerealOther", "preparedCerealSnack"]

/-- L057 (reviewer D20): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "VuSub (the sub-categories this model's rules and tables name)"
    (fun t => (VuSub.ofText t).declared) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard VuSub.vocab.all (fun t => (VuSub.ofText t).text == t && (VuSub.ofText t).declared)
  && (VuSub.vocab.map VuSub.ofText).eraseDups.length == VuSub.vocab.length
  && VuSub.ofText "" == .unstated && VuSub.ofText "zz-not-a-sub-D20" == .other "zz-not-a-sub-D20"
  && !(VuSub.ofText "zz-not-a-sub-D20").declared

end VuGlobal
