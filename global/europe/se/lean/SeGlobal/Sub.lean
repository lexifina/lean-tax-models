import TaxKernel.Global2.InputVocab

/-!
# SeGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`SeSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace SeGlobal

inductive SeSub where
  | unstated
  | «environmentalClass1»
  | «environmentalClass2»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def SeSub.ofText : String → SeSub
  | "" => .unstated
  | "environmentalClass1" => .«environmentalClass1»
  | "environmentalClass2" => .«environmentalClass2»
  | t => .other t

def SeSub.text : SeSub → String
  | .unstated => ""
  | .«environmentalClass1» => "environmentalClass1"
  | .«environmentalClass2» => "environmentalClass2"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def SeSub.declared : SeSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def SeSub.vocab : List String := ["environmentalClass1", "environmentalClass2"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def SeSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "SeSub (the sub-categories this model's rules and tables name)"
    (fun t => (SeSub.ofText t).declared || SeSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard SeSub.vocab.all (fun t => (SeSub.ofText t).text == t && (SeSub.ofText t).declared)
  && (SeSub.vocab.map SeSub.ofText).eraseDups.length == SeSub.vocab.length
  && SeSub.ofText "" == .unstated && SeSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(SeSub.ofText "zz-not-a-sub-D10").declared

end SeGlobal
