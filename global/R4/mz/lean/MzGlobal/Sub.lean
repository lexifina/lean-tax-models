import TaxKernel.Global2.InputVocab

/-!
# MzGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`MzSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace MzGlobal

inductive MzSub where
  | unstated
  | «mzArticle26CustomsDestruction»
  | «mzArticle27Year1»
  | «mzArticle27Year2»
  | «mzArticle27Year3»
  | «mzArticle28CertifiedLocal»
  | «mzArticle33ControlledDestruction»
  | «mzArticle39VerifiedAgriculture»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def MzSub.ofText : String → MzSub
  | "" => .unstated
  | "mzArticle26CustomsDestruction" => .«mzArticle26CustomsDestruction»
  | "mzArticle27Year1" => .«mzArticle27Year1»
  | "mzArticle27Year2" => .«mzArticle27Year2»
  | "mzArticle27Year3" => .«mzArticle27Year3»
  | "mzArticle28CertifiedLocal" => .«mzArticle28CertifiedLocal»
  | "mzArticle33ControlledDestruction" => .«mzArticle33ControlledDestruction»
  | "mzArticle39VerifiedAgriculture" => .«mzArticle39VerifiedAgriculture»
  | t => .other t

def MzSub.text : MzSub → String
  | .unstated => ""
  | .«mzArticle26CustomsDestruction» => "mzArticle26CustomsDestruction"
  | .«mzArticle27Year1» => "mzArticle27Year1"
  | .«mzArticle27Year2» => "mzArticle27Year2"
  | .«mzArticle27Year3» => "mzArticle27Year3"
  | .«mzArticle28CertifiedLocal» => "mzArticle28CertifiedLocal"
  | .«mzArticle33ControlledDestruction» => "mzArticle33ControlledDestruction"
  | .«mzArticle39VerifiedAgriculture» => "mzArticle39VerifiedAgriculture"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def MzSub.declared : MzSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def MzSub.vocab : List String := ["mzArticle26CustomsDestruction", "mzArticle27Year1", "mzArticle27Year2", "mzArticle27Year3", "mzArticle28CertifiedLocal", "mzArticle33ControlledDestruction", "mzArticle39VerifiedAgriculture"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def MzSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "MzSub (the sub-categories this model's rules and tables name)"
    (fun t => (MzSub.ofText t).declared || MzSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard MzSub.vocab.all (fun t => (MzSub.ofText t).text == t && (MzSub.ofText t).declared)
  && (MzSub.vocab.map MzSub.ofText).eraseDups.length == MzSub.vocab.length
  && MzSub.ofText "" == .unstated && MzSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(MzSub.ofText "zz-not-a-sub-D10").declared

end MzGlobal
