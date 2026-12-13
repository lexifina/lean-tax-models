import TaxKernel.Global2.InputVocab

/-!
# AeGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`AeSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: "ae") is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace AeGlobal

inductive AeSub where
  | unstated
  | «energyDrinks»
  | «softDrinks»
  | «sweetenedDrinks»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def AeSub.ofText : String → AeSub
  | "" => .unstated
  | "energyDrinks" => .«energyDrinks»
  | "softDrinks" => .«softDrinks»
  | "sweetenedDrinks" => .«sweetenedDrinks»
  | t => .other t

def AeSub.text : AeSub → String
  | .unstated => ""
  | .«energyDrinks» => "energyDrinks"
  | .«softDrinks» => "softDrinks"
  | .«sweetenedDrinks» => "sweetenedDrinks"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def AeSub.declared : AeSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def AeSub.vocab : List String := ["energyDrinks", "softDrinks", "sweetenedDrinks"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def AeSub.prefixes : List String := ["ae"]

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "AeSub (the sub-categories this model's rules and tables name)"
    (fun t => (AeSub.ofText t).declared || AeSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard AeSub.vocab.all (fun t => (AeSub.ofText t).text == t && (AeSub.ofText t).declared)
  && (AeSub.vocab.map AeSub.ofText).eraseDups.length == AeSub.vocab.length
  && AeSub.ofText "" == .unstated && AeSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(AeSub.ofText "zz-not-a-sub-D10").declared

/-- L057 (reviewer D18): the scope a consumption line's `sub` declares. A text that begins with a prefix code this model
declares (`AeSub.prefixes`) is `scoped`: it names an entry of this model's basket rate table. Any other text is
`unscoped`. The text is read once here; the basket rule compares the constructor (it tested the text before). -/
inductive AeScope where
  | scoped
  | unscoped
  deriving Repr, DecidableEq, Inhabited, BEq

def AeScope.ofText (t : String) : AeScope :=
  if AeSub.prefixes.any (fun p => t.startsWith p) then .scoped else .unscoped

-- provenance: regression (the scope reader on a declared prefix and on other text)
#guard AeSub.prefixes.all (fun p => AeScope.ofText (p ++ "x") == .scoped)
  && AeScope.ofText "" == .unscoped && AeScope.ofText "zz-not-a-sub-D18" == .unscoped

end AeGlobal
