import TaxKernel.Global2.InputVocab

/-!
# CvGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`CvSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace CvGlobal

inductive CvSub where
  | unstated
  | «cvLocalProduction2025»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def CvSub.ofText : String → CvSub
  | "" => .unstated
  | "cvLocalProduction2025" => .«cvLocalProduction2025»
  | t => .other t

def CvSub.text : CvSub → String
  | .unstated => ""
  | .«cvLocalProduction2025» => "cvLocalProduction2025"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def CvSub.declared : CvSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def CvSub.vocab : List String := ["cvLocalProduction2025"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def CvSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "CvSub (the sub-categories this model's rules and tables name)"
    (fun t => (CvSub.ofText t).declared || CvSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard CvSub.vocab.all (fun t => (CvSub.ofText t).text == t && (CvSub.ofText t).declared)
  && (CvSub.vocab.map CvSub.ofText).eraseDups.length == CvSub.vocab.length
  && CvSub.ofText "" == .unstated && CvSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(CvSub.ofText "zz-not-a-sub-D10").declared

end CvGlobal
