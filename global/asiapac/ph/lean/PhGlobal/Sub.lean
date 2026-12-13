import TaxKernel.Global2.InputVocab

/-!
# PhGlobal.Sub (L057, reviewer D18 2026-12-13, after the D10 template of ArGlobal.Sub)
The sub-categories (`sub`: a consumption line's `"sub"`) this model names: every literal its excise rules compare the
text with (none), and the prefix code ("ph") that every key of its basket rate table
begins with. `unstated` is the empty text; any other text not listed is `other`, kept as given. A consumption line
whose `sub` is neither declared nor begins with the prefix code is named in `"assumedInputs"` (`subNotes`,
`GlobalModel.inputNotes`). `PhScope` reads the prefix code once into a typed value for the basket rule.
-/
namespace PhGlobal

inductive PhSub where
  | unstated
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def PhSub.ofText : String → PhSub
  | "" => .unstated
  | t => .other t

def PhSub.text : PhSub → String
  | .unstated => ""
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def PhSub.declared : PhSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def PhSub.vocab : List String := []

/-- The prefixes a rule of the model tests the text with: such a text is read by the basket rate table. -/
def PhSub.prefixes : List String := ["ph"]

/-- L057 (reviewer D18): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "PhSub (the sub-categories this model's rules and tables name)"
    (fun t => (PhSub.ofText t).declared || PhSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard PhSub.vocab.all (fun t => (PhSub.ofText t).text == t && (PhSub.ofText t).declared)
  && (PhSub.vocab.map PhSub.ofText).eraseDups.length == PhSub.vocab.length
  && PhSub.ofText "" == .unstated && PhSub.ofText "zz-not-a-sub-D18" == .other "zz-not-a-sub-D18"
  && !(PhSub.ofText "zz-not-a-sub-D18").declared

/-- L057 (reviewer D18): the scope a consumption line's `sub` declares. A text that begins with a prefix code this model
declares (`PhSub.prefixes`) is `scoped`: it names an entry of this model's basket rate table. Any other text is
`unscoped`. The text is read once here; the basket rule compares the constructor (it tested the text before). -/
inductive PhScope where
  | scoped
  | unscoped
  deriving Repr, DecidableEq, Inhabited, BEq

def PhScope.ofText (t : String) : PhScope :=
  if PhSub.prefixes.any (fun p => t.startsWith p) then .scoped else .unscoped

-- provenance: regression (the scope reader on a declared prefix and on other text)
#guard PhSub.prefixes.all (fun p => PhScope.ofText (p ++ "x") == .scoped)
  && PhScope.ofText "" == .unscoped && PhScope.ofText "zz-not-a-sub-D18" == .unscoped

end PhGlobal
