import TaxKernel.Global2.InputVocab

/-!
# CoGlobal.Sub (L057, reviewer D18 2026-12-13, after the D10 template of ArGlobal.Sub)
The sub-categories (`sub`: a consumption line's `"sub"`) this model names: every literal its excise rules compare the
text with (none), and the prefix code ("co") that every key of its basket rate table
begins with. `unstated` is the empty text; any other text not listed is `other`, kept as given. A consumption line
whose `sub` is neither declared nor begins with the prefix code is named in `"assumedInputs"` (`subNotes`,
`GlobalModel.inputNotes`). `CoScope` reads the prefix code once into a typed value for the basket rule.
-/
namespace CoGlobal

inductive CoSub where
  | unstated
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def CoSub.ofText : String → CoSub
  | "" => .unstated
  | t => .other t

def CoSub.text : CoSub → String
  | .unstated => ""
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def CoSub.declared : CoSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def CoSub.vocab : List String := []

/-- The prefixes a rule of the model tests the text with: such a text is read by the basket rate table. -/
def CoSub.prefixes : List String := ["co"]

/-- L057 (reviewer D18): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "CoSub (the sub-categories this model's rules and tables name)"
    (fun t => (CoSub.ofText t).declared || CoSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard CoSub.vocab.all (fun t => (CoSub.ofText t).text == t && (CoSub.ofText t).declared)
  && (CoSub.vocab.map CoSub.ofText).eraseDups.length == CoSub.vocab.length
  && CoSub.ofText "" == .unstated && CoSub.ofText "zz-not-a-sub-D18" == .other "zz-not-a-sub-D18"
  && !(CoSub.ofText "zz-not-a-sub-D18").declared

/-- L057 (reviewer D18): the scope a consumption line's `sub` declares. A text that begins with a prefix code this model
declares (`CoSub.prefixes`) is `scoped`: it names an entry of this model's basket rate table. Any other text is
`unscoped`. The text is read once here; the basket rule compares the constructor (it tested the text before). -/
inductive CoScope where
  | scoped
  | unscoped
  deriving Repr, DecidableEq, Inhabited, BEq

def CoScope.ofText (t : String) : CoScope :=
  if CoSub.prefixes.any (fun p => t.startsWith p) then .scoped else .unscoped

-- provenance: regression (the scope reader on a declared prefix and on other text)
#guard CoSub.prefixes.all (fun p => CoScope.ofText (p ++ "x") == .scoped)
  && CoScope.ofText "" == .unscoped && CoScope.ofText "zz-not-a-sub-D18" == .unscoped

end CoGlobal
