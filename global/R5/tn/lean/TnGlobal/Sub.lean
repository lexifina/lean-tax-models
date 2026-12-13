import TaxKernel.Global2.InputVocab

/-!
# TnGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`TnSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace TnGlobal

inductive TnSub where
  | unstated
  | «classifiedBeer»
  | «classifiedBottledWine»
  | «lowSulfur»
  | «premiumUnleaded»
  | «regular»
  | «standard»
  | «statutoryExciseValue»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def TnSub.ofText : String → TnSub
  | "" => .unstated
  | "classifiedBeer" => .«classifiedBeer»
  | "classifiedBottledWine" => .«classifiedBottledWine»
  | "lowSulfur" => .«lowSulfur»
  | "premiumUnleaded" => .«premiumUnleaded»
  | "regular" => .«regular»
  | "standard" => .«standard»
  | "statutoryExciseValue" => .«statutoryExciseValue»
  | t => .other t

def TnSub.text : TnSub → String
  | .unstated => ""
  | .«classifiedBeer» => "classifiedBeer"
  | .«classifiedBottledWine» => "classifiedBottledWine"
  | .«lowSulfur» => "lowSulfur"
  | .«premiumUnleaded» => "premiumUnleaded"
  | .«regular» => "regular"
  | .«standard» => "standard"
  | .«statutoryExciseValue» => "statutoryExciseValue"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def TnSub.declared : TnSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def TnSub.vocab : List String := ["classifiedBeer", "classifiedBottledWine", "lowSulfur", "premiumUnleaded", "regular", "standard", "statutoryExciseValue"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def TnSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "TnSub (the sub-categories this model's rules and tables name)"
    (fun t => (TnSub.ofText t).declared || TnSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard TnSub.vocab.all (fun t => (TnSub.ofText t).text == t && (TnSub.ofText t).declared)
  && (TnSub.vocab.map TnSub.ofText).eraseDups.length == TnSub.vocab.length
  && TnSub.ofText "" == .unstated && TnSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(TnSub.ofText "zz-not-a-sub-D10").declared

end TnGlobal
