import TaxKernel.Global2.InputVocab

/-!
# UzGlobal.Sub (L057, reviewer D18 2026-12-13, after the D10 template of ArGlobal.Sub)
The sub-categories (`sub`: a consumption line's `"sub"`) this model names: every literal its excise rules compare the
text with (none), and the prefix code ("uz") that every key of its basket rate table
begins with. `unstated` is the empty text; any other text not listed is `other`, kept as given. A consumption line
whose `sub` is neither declared nor begins with the prefix code is named in `"assumedInputs"` (`subNotes`,
`GlobalModel.inputNotes`). `UzScope` reads the prefix code once into a typed value for the basket rule.
-/
namespace UzGlobal

inductive UzSub where
  | unstated
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def UzSub.ofText : String → UzSub
  | "" => .unstated
  | t => .other t

def UzSub.text : UzSub → String
  | .unstated => ""
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def UzSub.declared : UzSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def UzSub.vocab : List String := []

/-- The prefixes a rule of the model tests the text with: such a text is read by the basket rate table. -/
def UzSub.prefixes : List String := ["uz"]

/-- L057 (reviewer D18): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "UzSub (the sub-categories this model's rules and tables name)"
    (fun t => (UzSub.ofText t).declared || UzSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard UzSub.vocab.all (fun t => (UzSub.ofText t).text == t && (UzSub.ofText t).declared)
  && (UzSub.vocab.map UzSub.ofText).eraseDups.length == UzSub.vocab.length
  && UzSub.ofText "" == .unstated && UzSub.ofText "zz-not-a-sub-D18" == .other "zz-not-a-sub-D18"
  && !(UzSub.ofText "zz-not-a-sub-D18").declared

/-- L057 (reviewer D18): the scope a consumption line's `sub` declares. A text that begins with a prefix code this model
declares (`UzSub.prefixes`) is `scoped`: it names an entry of this model's basket rate table. Any other text is
`unscoped`. The text is read once here; the basket rule compares the constructor (it tested the text before). -/
inductive UzScope where
  | scoped
  | unscoped
  deriving Repr, DecidableEq, Inhabited, BEq

def UzScope.ofText (t : String) : UzScope :=
  if UzSub.prefixes.any (fun p => t.startsWith p) then .scoped else .unscoped

-- provenance: regression (the scope reader on a declared prefix and on other text)
#guard UzSub.prefixes.all (fun p => UzScope.ofText (p ++ "x") == .scoped)
  && UzScope.ofText "" == .unscoped && UzScope.ofText "zz-not-a-sub-D18" == .unscoped

end UzGlobal
