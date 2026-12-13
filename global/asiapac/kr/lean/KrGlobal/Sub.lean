import TaxKernel.Global2.InputVocab

/-!
# KrGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`KrSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: "kr") is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace KrGlobal

inductive KrSub where
  | unstated
  | «draught»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def KrSub.ofText : String → KrSub
  | "" => .unstated
  | "draught" => .«draught»
  | t => .other t

def KrSub.text : KrSub → String
  | .unstated => ""
  | .«draught» => "draught"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def KrSub.declared : KrSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def KrSub.vocab : List String := ["draught"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def KrSub.prefixes : List String := ["kr"]

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "KrSub (the sub-categories this model's rules and tables name)"
    (fun t => (KrSub.ofText t).declared || KrSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard KrSub.vocab.all (fun t => (KrSub.ofText t).text == t && (KrSub.ofText t).declared)
  && (KrSub.vocab.map KrSub.ofText).eraseDups.length == KrSub.vocab.length
  && KrSub.ofText "" == .unstated && KrSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(KrSub.ofText "zz-not-a-sub-D10").declared

/-- L057 (reviewer D18): the scope a consumption line's `sub` declares. A text that begins with a prefix code this model
declares (`KrSub.prefixes`) is `scoped`: it names an entry of this model's basket rate table. Any other text is
`unscoped`. The text is read once here; the basket rule compares the constructor (it tested the text before). -/
inductive KrScope where
  | scoped
  | unscoped
  deriving Repr, DecidableEq, Inhabited, BEq

def KrScope.ofText (t : String) : KrScope :=
  if KrSub.prefixes.any (fun p => t.startsWith p) then .scoped else .unscoped

-- provenance: regression (the scope reader on a declared prefix and on other text)
#guard KrSub.prefixes.all (fun p => KrScope.ofText (p ++ "x") == .scoped)
  && KrScope.ofText "" == .unscoped && KrScope.ofText "zz-not-a-sub-D18" == .unscoped

end KrGlobal
