import TaxKernel.Global2.InputVocab

/-!
# PeGlobal.Sub (L057, reviewer D18 2026-12-13, after the D10 template of ArGlobal.Sub)
The sub-categories (`sub`: a consumption line's `"sub"`) this model names: every literal its excise rules compare the
text with (softDrinks, sweetenedDrinks, energyDrinks, cola), and the prefix code ("pe") that every key of its basket rate table
begins with. `unstated` is the empty text; any other text not listed is `other`, kept as given. A consumption line
whose `sub` is neither declared nor begins with the prefix code is named in `"assumedInputs"` (`subNotes`,
`GlobalModel.inputNotes`). `PeScope` reads the prefix code once into a typed value for the basket rule.
-/
namespace PeGlobal

inductive PeSub where
  | unstated
  | «softDrinks»
  | «sweetenedDrinks»
  | «energyDrinks»
  | «cola»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def PeSub.ofText : String → PeSub
  | "" => .unstated
  | "softDrinks" => .«softDrinks»
  | "sweetenedDrinks" => .«sweetenedDrinks»
  | "energyDrinks" => .«energyDrinks»
  | "cola" => .«cola»
  | t => .other t

def PeSub.text : PeSub → String
  | .unstated => ""
  | .«softDrinks» => "softDrinks"
  | .«sweetenedDrinks» => "sweetenedDrinks"
  | .«energyDrinks» => "energyDrinks"
  | .«cola» => "cola"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def PeSub.declared : PeSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def PeSub.vocab : List String := ["softDrinks", "sweetenedDrinks", "energyDrinks", "cola"]

/-- The prefixes a rule of the model tests the text with: such a text is read by the basket rate table. -/
def PeSub.prefixes : List String := ["pe"]

/-- L057 (reviewer D18): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "PeSub (the sub-categories this model's rules and tables name)"
    (fun t => (PeSub.ofText t).declared || PeSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard PeSub.vocab.all (fun t => (PeSub.ofText t).text == t && (PeSub.ofText t).declared)
  && (PeSub.vocab.map PeSub.ofText).eraseDups.length == PeSub.vocab.length
  && PeSub.ofText "" == .unstated && PeSub.ofText "zz-not-a-sub-D18" == .other "zz-not-a-sub-D18"
  && !(PeSub.ofText "zz-not-a-sub-D18").declared

/-- L057 (reviewer D18): the scope a consumption line's `sub` declares. A text that begins with a prefix code this model
declares (`PeSub.prefixes`) is `scoped`: it names an entry of this model's basket rate table. Any other text is
`unscoped`. The text is read once here; the basket rule compares the constructor (it tested the text before). -/
inductive PeScope where
  | scoped
  | unscoped
  deriving Repr, DecidableEq, Inhabited, BEq

def PeScope.ofText (t : String) : PeScope :=
  if PeSub.prefixes.any (fun p => t.startsWith p) then .scoped else .unscoped

-- provenance: regression (the scope reader on a declared prefix and on other text)
#guard PeSub.prefixes.all (fun p => PeScope.ofText (p ++ "x") == .scoped)
  && PeScope.ofText "" == .unscoped && PeScope.ofText "zz-not-a-sub-D18" == .unscoped

end PeGlobal
