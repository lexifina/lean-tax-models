import TaxKernel.Global2.InputVocab

/-!
# UaGlobal.Sub (L057, reviewer D18 2026-12-13, after the D10 template of ArGlobal.Sub)
The sub-categories (`sub`: a consumption line's `"sub"`) this model names: every literal its excise rules compare the
text with (still), and the prefix code ("ua") that every key of its basket rate table
begins with. `unstated` is the empty text; any other text not listed is `other`, kept as given. A consumption line
whose `sub` is neither declared nor begins with the prefix code is named in `"assumedInputs"` (`subNotes`,
`GlobalModel.inputNotes`). `UaScope` reads the prefix code once into a typed value for the basket rule.
-/
namespace UaGlobal

inductive UaSub where
  | unstated
  | «still»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def UaSub.ofText : String → UaSub
  | "" => .unstated
  | "still" => .«still»
  | t => .other t

def UaSub.text : UaSub → String
  | .unstated => ""
  | .«still» => "still"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def UaSub.declared : UaSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def UaSub.vocab : List String := ["still"]

/-- The prefixes a rule of the model tests the text with: such a text is read by the basket rate table. -/
def UaSub.prefixes : List String := ["ua"]

/-- L057 (reviewer D18): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "UaSub (the sub-categories this model's rules and tables name)"
    (fun t => (UaSub.ofText t).declared || UaSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard UaSub.vocab.all (fun t => (UaSub.ofText t).text == t && (UaSub.ofText t).declared)
  && (UaSub.vocab.map UaSub.ofText).eraseDups.length == UaSub.vocab.length
  && UaSub.ofText "" == .unstated && UaSub.ofText "zz-not-a-sub-D18" == .other "zz-not-a-sub-D18"
  && !(UaSub.ofText "zz-not-a-sub-D18").declared

/-- L057 (reviewer D18): the scope a consumption line's `sub` declares. A text that begins with a prefix code this model
declares (`UaSub.prefixes`) is `scoped`: it names an entry of this model's basket rate table. Any other text is
`unscoped`. The text is read once here; the basket rule compares the constructor (it tested the text before). -/
inductive UaScope where
  | scoped
  | unscoped
  deriving Repr, DecidableEq, Inhabited, BEq

def UaScope.ofText (t : String) : UaScope :=
  if UaSub.prefixes.any (fun p => t.startsWith p) then .scoped else .unscoped

-- provenance: regression (the scope reader on a declared prefix and on other text)
#guard UaSub.prefixes.all (fun p => UaScope.ofText (p ++ "x") == .scoped)
  && UaScope.ofText "" == .unscoped && UaScope.ofText "zz-not-a-sub-D18" == .unscoped

end UaGlobal
