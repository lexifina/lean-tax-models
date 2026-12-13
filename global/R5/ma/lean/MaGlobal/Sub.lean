import TaxKernel.Global2.InputVocab

/-!
# MaGlobal.Sub (L057, reviewer D18 2026-12-13, after the D10 template of ArGlobal.Sub)
The sub-categories (`sub`: a consumption line's `"sub"`) this model names: every literal its excise rules compare the
text with (juiceDrinks, milkDrinks, flavouredMilk, syrups), and the prefix code ("ma") that every key of its basket rate table
begins with. `unstated` is the empty text; any other text not listed is `other`, kept as given. A consumption line
whose `sub` is neither declared nor begins with the prefix code is named in `"assumedInputs"` (`subNotes`,
`GlobalModel.inputNotes`). `MaScope` reads the prefix code once into a typed value for the basket rule.
-/
namespace MaGlobal

inductive MaSub where
  | unstated
  | «juiceDrinks»
  | «milkDrinks»
  | «flavouredMilk»
  | «syrups»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def MaSub.ofText : String → MaSub
  | "" => .unstated
  | "juiceDrinks" => .«juiceDrinks»
  | "milkDrinks" => .«milkDrinks»
  | "flavouredMilk" => .«flavouredMilk»
  | "syrups" => .«syrups»
  | t => .other t

def MaSub.text : MaSub → String
  | .unstated => ""
  | .«juiceDrinks» => "juiceDrinks"
  | .«milkDrinks» => "milkDrinks"
  | .«flavouredMilk» => "flavouredMilk"
  | .«syrups» => "syrups"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def MaSub.declared : MaSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def MaSub.vocab : List String := ["juiceDrinks", "milkDrinks", "flavouredMilk", "syrups"]

/-- The prefixes a rule of the model tests the text with: such a text is read by the basket rate table. -/
def MaSub.prefixes : List String := ["ma"]

/-- L057 (reviewer D18): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "MaSub (the sub-categories this model's rules and tables name)"
    (fun t => (MaSub.ofText t).declared || MaSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard MaSub.vocab.all (fun t => (MaSub.ofText t).text == t && (MaSub.ofText t).declared)
  && (MaSub.vocab.map MaSub.ofText).eraseDups.length == MaSub.vocab.length
  && MaSub.ofText "" == .unstated && MaSub.ofText "zz-not-a-sub-D18" == .other "zz-not-a-sub-D18"
  && !(MaSub.ofText "zz-not-a-sub-D18").declared

/-- L057 (reviewer D18): the scope a consumption line's `sub` declares. A text that begins with a prefix code this model
declares (`MaSub.prefixes`) is `scoped`: it names an entry of this model's basket rate table. Any other text is
`unscoped`. The text is read once here; the basket rule compares the constructor (it tested the text before). -/
inductive MaScope where
  | scoped
  | unscoped
  deriving Repr, DecidableEq, Inhabited, BEq

def MaScope.ofText (t : String) : MaScope :=
  if MaSub.prefixes.any (fun p => t.startsWith p) then .scoped else .unscoped

-- provenance: regression (the scope reader on a declared prefix and on other text)
#guard MaSub.prefixes.all (fun p => MaScope.ofText (p ++ "x") == .scoped)
  && MaScope.ofText "" == .unscoped && MaScope.ofText "zz-not-a-sub-D18" == .unscoped

end MaGlobal
