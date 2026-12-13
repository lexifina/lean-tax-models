import TaxKernel.Global2.InputVocab

/-!
# IsGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`IsSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace IsGlobal

inductive IsSub where
  | unstated
  | «certifiedDiplomaticExemption»
  | «distilledWine»
  | «fortified»
  | «isArticle12ProductionCertificate»
  | «isArticle8DiplomaticCertified»
  | «isArticle8DutyFree»
  | «isArticle8Export»
  | «isArticle8MedicinalLicensed»
  | «unfortified»
  | «unfortifiedGrape»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def IsSub.ofText : String → IsSub
  | "" => .unstated
  | "certifiedDiplomaticExemption" => .«certifiedDiplomaticExemption»
  | "distilledWine" => .«distilledWine»
  | "fortified" => .«fortified»
  | "isArticle12ProductionCertificate" => .«isArticle12ProductionCertificate»
  | "isArticle8DiplomaticCertified" => .«isArticle8DiplomaticCertified»
  | "isArticle8DutyFree" => .«isArticle8DutyFree»
  | "isArticle8Export" => .«isArticle8Export»
  | "isArticle8MedicinalLicensed" => .«isArticle8MedicinalLicensed»
  | "unfortified" => .«unfortified»
  | "unfortifiedGrape" => .«unfortifiedGrape»
  | t => .other t

def IsSub.text : IsSub → String
  | .unstated => ""
  | .«certifiedDiplomaticExemption» => "certifiedDiplomaticExemption"
  | .«distilledWine» => "distilledWine"
  | .«fortified» => "fortified"
  | .«isArticle12ProductionCertificate» => "isArticle12ProductionCertificate"
  | .«isArticle8DiplomaticCertified» => "isArticle8DiplomaticCertified"
  | .«isArticle8DutyFree» => "isArticle8DutyFree"
  | .«isArticle8Export» => "isArticle8Export"
  | .«isArticle8MedicinalLicensed» => "isArticle8MedicinalLicensed"
  | .«unfortified» => "unfortified"
  | .«unfortifiedGrape» => "unfortifiedGrape"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def IsSub.declared : IsSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def IsSub.vocab : List String := ["certifiedDiplomaticExemption", "distilledWine", "fortified", "isArticle12ProductionCertificate", "isArticle8DiplomaticCertified", "isArticle8DutyFree", "isArticle8Export", "isArticle8MedicinalLicensed", "unfortified", "unfortifiedGrape"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def IsSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "IsSub (the sub-categories this model's rules and tables name)"
    (fun t => (IsSub.ofText t).declared || IsSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard IsSub.vocab.all (fun t => (IsSub.ofText t).text == t && (IsSub.ofText t).declared)
  && (IsSub.vocab.map IsSub.ofText).eraseDups.length == IsSub.vocab.length
  && IsSub.ofText "" == .unstated && IsSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(IsSub.ofText "zz-not-a-sub-D10").declared

end IsGlobal
