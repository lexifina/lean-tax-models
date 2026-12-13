import TaxKernel.Global2.InputVocab

/-!
# IdGlobal.Sub (L057, reviewer D18 2026-12-13, after the D10 template of ArGlobal.Sub)
The sub-categories (`sub`: a consumption line's `"sub"`) this model names: every literal its excise rules compare the
text with (SKM-II, SPM-I, SPM-II, SKT, SKT-II, SKT-III), and the prefix code ("id") that every key of its basket rate table
begins with. `unstated` is the empty text; any other text not listed is `other`, kept as given. A consumption line
whose `sub` is neither declared nor begins with the prefix code is named in `"assumedInputs"` (`subNotes`,
`GlobalModel.inputNotes`). `IdScope` reads the prefix code once into a typed value for the basket rule.
-/
namespace IdGlobal

inductive IdSub where
  | unstated
  | «SKM-II»
  | «SPM-I»
  | «SPM-II»
  | «SKT»
  | «SKT-II»
  | «SKT-III»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def IdSub.ofText : String → IdSub
  | "" => .unstated
  | "SKM-II" => .«SKM-II»
  | "SPM-I" => .«SPM-I»
  | "SPM-II" => .«SPM-II»
  | "SKT" => .«SKT»
  | "SKT-II" => .«SKT-II»
  | "SKT-III" => .«SKT-III»
  | t => .other t

def IdSub.text : IdSub → String
  | .unstated => ""
  | .«SKM-II» => "SKM-II"
  | .«SPM-I» => "SPM-I"
  | .«SPM-II» => "SPM-II"
  | .«SKT» => "SKT"
  | .«SKT-II» => "SKT-II"
  | .«SKT-III» => "SKT-III"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def IdSub.declared : IdSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def IdSub.vocab : List String := ["SKM-II", "SPM-I", "SPM-II", "SKT", "SKT-II", "SKT-III"]

/-- The prefixes a rule of the model tests the text with: such a text is read by the basket rate table. -/
def IdSub.prefixes : List String := ["id"]

/-- L057 (reviewer D18): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "IdSub (the sub-categories this model's rules and tables name)"
    (fun t => (IdSub.ofText t).declared || IdSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard IdSub.vocab.all (fun t => (IdSub.ofText t).text == t && (IdSub.ofText t).declared)
  && (IdSub.vocab.map IdSub.ofText).eraseDups.length == IdSub.vocab.length
  && IdSub.ofText "" == .unstated && IdSub.ofText "zz-not-a-sub-D18" == .other "zz-not-a-sub-D18"
  && !(IdSub.ofText "zz-not-a-sub-D18").declared

/-- L057 (reviewer D18): the scope a consumption line's `sub` declares. A text that begins with a prefix code this model
declares (`IdSub.prefixes`) is `scoped`: it names an entry of this model's basket rate table. Any other text is
`unscoped`. The text is read once here; the basket rule compares the constructor (it tested the text before). -/
inductive IdScope where
  | scoped
  | unscoped
  deriving Repr, DecidableEq, Inhabited, BEq

def IdScope.ofText (t : String) : IdScope :=
  if IdSub.prefixes.any (fun p => t.startsWith p) then .scoped else .unscoped

-- provenance: regression (the scope reader on a declared prefix and on other text)
#guard IdSub.prefixes.all (fun p => IdScope.ofText (p ++ "x") == .scoped)
  && IdScope.ofText "" == .unscoped && IdScope.ofText "zz-not-a-sub-D18" == .unscoped

end IdGlobal
