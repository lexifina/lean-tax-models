import TaxKernel.Global2.InputVocab

/-!
# ThGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`ThSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: "th") is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace ThGlobal

inductive ThSub where
  | unstated
  | «13.02(2)(b)2»
  | «benzine»
  | «e10»
  | «e20»
  | «white»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def ThSub.ofText : String → ThSub
  | "" => .unstated
  | "13.02(2)(b)2" => .«13.02(2)(b)2»
  | "benzine" => .«benzine»
  | "e10" => .«e10»
  | "e20" => .«e20»
  | "white" => .«white»
  | t => .other t

def ThSub.text : ThSub → String
  | .unstated => ""
  | .«13.02(2)(b)2» => "13.02(2)(b)2"
  | .«benzine» => "benzine"
  | .«e10» => "e10"
  | .«e20» => "e20"
  | .«white» => "white"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def ThSub.declared : ThSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def ThSub.vocab : List String := ["13.02(2)(b)2", "benzine", "e10", "e20", "white"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def ThSub.prefixes : List String := ["th"]

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "ThSub (the sub-categories this model's rules and tables name)"
    (fun t => (ThSub.ofText t).declared || ThSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard ThSub.vocab.all (fun t => (ThSub.ofText t).text == t && (ThSub.ofText t).declared)
  && (ThSub.vocab.map ThSub.ofText).eraseDups.length == ThSub.vocab.length
  && ThSub.ofText "" == .unstated && ThSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(ThSub.ofText "zz-not-a-sub-D10").declared

/-- L057 (reviewer D18): the scope a consumption line's `sub` declares. A text that begins with a prefix code this model
declares (`ThSub.prefixes`) is `scoped`: it names an entry of this model's basket rate table. Any other text is
`unscoped`. The text is read once here; the basket rule compares the constructor (it tested the text before). -/
inductive ThScope where
  | scoped
  | unscoped
  deriving Repr, DecidableEq, Inhabited, BEq

def ThScope.ofText (t : String) : ThScope :=
  if ThSub.prefixes.any (fun p => t.startsWith p) then .scoped else .unscoped

-- provenance: regression (the scope reader on a declared prefix and on other text)
#guard ThSub.prefixes.all (fun p => ThScope.ofText (p ++ "x") == .scoped)
  && ThScope.ofText "" == .unscoped && ThScope.ofText "zz-not-a-sub-D18" == .unscoped

end ThGlobal
