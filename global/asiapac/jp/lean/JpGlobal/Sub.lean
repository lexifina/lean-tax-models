import TaxKernel.Global2.InputVocab

/-!
# JpGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`JpSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace JpGlobal

inductive JpSub where
  | unstated
  | «other_sparkling»
  | «shochu_continuous»
  | «shochu_pot»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def JpSub.ofText : String → JpSub
  | "" => .unstated
  | "other_sparkling" => .«other_sparkling»
  | "shochu_continuous" => .«shochu_continuous»
  | "shochu_pot" => .«shochu_pot»
  | t => .other t

def JpSub.text : JpSub → String
  | .unstated => ""
  | .«other_sparkling» => "other_sparkling"
  | .«shochu_continuous» => "shochu_continuous"
  | .«shochu_pot» => "shochu_pot"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def JpSub.declared : JpSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def JpSub.vocab : List String := ["other_sparkling", "shochu_continuous", "shochu_pot"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def JpSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "JpSub (the sub-categories this model's rules and tables name)"
    (fun t => (JpSub.ofText t).declared || JpSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard JpSub.vocab.all (fun t => (JpSub.ofText t).text == t && (JpSub.ofText t).declared)
  && (JpSub.vocab.map JpSub.ofText).eraseDups.length == JpSub.vocab.length
  && JpSub.ofText "" == .unstated && JpSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(JpSub.ofText "zz-not-a-sub-D10").declared

end JpGlobal
