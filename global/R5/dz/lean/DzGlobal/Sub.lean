import TaxKernel.Global2.InputVocab

/-!
# DzGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`DzSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: "dz") is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace DzGlobal

inductive DzSub where
  | unstated
  | «exportFuel»
  | «premium»
  | «regular»
  | «standard»
  | «unleaded»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def DzSub.ofText : String → DzSub
  | "" => .unstated
  | "exportFuel" => .«exportFuel»
  | "premium" => .«premium»
  | "regular" => .«regular»
  | "standard" => .«standard»
  | "unleaded" => .«unleaded»
  | t => .other t

def DzSub.text : DzSub → String
  | .unstated => ""
  | .«exportFuel» => "exportFuel"
  | .«premium» => "premium"
  | .«regular» => "regular"
  | .«standard» => "standard"
  | .«unleaded» => "unleaded"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def DzSub.declared : DzSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def DzSub.vocab : List String := ["exportFuel", "premium", "regular", "standard", "unleaded"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def DzSub.prefixes : List String := ["dz"]

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "DzSub (the sub-categories this model's rules and tables name)"
    (fun t => (DzSub.ofText t).declared || DzSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard DzSub.vocab.all (fun t => (DzSub.ofText t).text == t && (DzSub.ofText t).declared)
  && (DzSub.vocab.map DzSub.ofText).eraseDups.length == DzSub.vocab.length
  && DzSub.ofText "" == .unstated && DzSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(DzSub.ofText "zz-not-a-sub-D10").declared

/-- L057 (reviewer D18): the scope a consumption line's `sub` declares. A text that begins with a prefix code this model
declares (`DzSub.prefixes`) is `scoped`: it names an entry of this model's basket rate table. Any other text is
`unscoped`. The text is read once here; the basket rule compares the constructor (it tested the text before). -/
inductive DzScope where
  | scoped
  | unscoped
  deriving Repr, DecidableEq, Inhabited, BEq

def DzScope.ofText (t : String) : DzScope :=
  if DzSub.prefixes.any (fun p => t.startsWith p) then .scoped else .unscoped

-- provenance: regression (the scope reader on a declared prefix and on other text)
#guard DzSub.prefixes.all (fun p => DzScope.ofText (p ++ "x") == .scoped)
  && DzScope.ofText "" == .unscoped && DzScope.ofText "zz-not-a-sub-D18" == .unscoped

end DzGlobal
