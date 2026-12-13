import TaxKernel.Global2.InputVocab

/-!
# ArGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`ArSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: "ar") is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace ArGlobal

inductive ArSub where
  | unstated
  | «cigar»
  | «workAccident»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def ArSub.ofText : String → ArSub
  | "" => .unstated
  | "cigar" => .«cigar»
  | "workAccident" => .«workAccident»
  | t => .other t

def ArSub.text : ArSub → String
  | .unstated => ""
  | .«cigar» => "cigar"
  | .«workAccident» => "workAccident"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def ArSub.declared : ArSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def ArSub.vocab : List String := ["cigar", "workAccident"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def ArSub.prefixes : List String := ["ar"]

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "ArSub (the sub-categories this model's rules and tables name)"
    (fun t => (ArSub.ofText t).declared || ArSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard ArSub.vocab.all (fun t => (ArSub.ofText t).text == t && (ArSub.ofText t).declared)
  && (ArSub.vocab.map ArSub.ofText).eraseDups.length == ArSub.vocab.length
  && ArSub.ofText "" == .unstated && ArSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(ArSub.ofText "zz-not-a-sub-D10").declared

/-- L057 (reviewer D18): the scope a consumption line's `sub` declares. A text that begins with a prefix code this model
declares (`ArSub.prefixes`) is `scoped`: it names an entry of this model's basket rate table. Any other text is
`unscoped`. The text is read once here; the basket rule compares the constructor (it tested the text before). -/
inductive ArScope where
  | scoped
  | unscoped
  deriving Repr, DecidableEq, Inhabited, BEq

def ArScope.ofText (t : String) : ArScope :=
  if ArSub.prefixes.any (fun p => t.startsWith p) then .scoped else .unscoped

-- provenance: regression (the scope reader on a declared prefix and on other text)
#guard ArSub.prefixes.all (fun p => ArScope.ofText (p ++ "x") == .scoped)
  && ArScope.ofText "" == .unscoped && ArScope.ofText "zz-not-a-sub-D18" == .unscoped

end ArGlobal
