import TaxKernel.Global2.InputVocab

/-!
# OmGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`OmSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: "om") is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace OmGlobal

inductive OmSub where
  | unstated
  | «energyDrinks»
  | «statutoryExciseValue»
  | «sweetenedDrinks»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def OmSub.ofText : String → OmSub
  | "" => .unstated
  | "energyDrinks" => .«energyDrinks»
  | "statutoryExciseValue" => .«statutoryExciseValue»
  | "sweetenedDrinks" => .«sweetenedDrinks»
  | t => .other t

def OmSub.text : OmSub → String
  | .unstated => ""
  | .«energyDrinks» => "energyDrinks"
  | .«statutoryExciseValue» => "statutoryExciseValue"
  | .«sweetenedDrinks» => "sweetenedDrinks"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def OmSub.declared : OmSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def OmSub.vocab : List String := ["energyDrinks", "statutoryExciseValue", "sweetenedDrinks"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def OmSub.prefixes : List String := ["om"]

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "OmSub (the sub-categories this model's rules and tables name)"
    (fun t => (OmSub.ofText t).declared || OmSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard OmSub.vocab.all (fun t => (OmSub.ofText t).text == t && (OmSub.ofText t).declared)
  && (OmSub.vocab.map OmSub.ofText).eraseDups.length == OmSub.vocab.length
  && OmSub.ofText "" == .unstated && OmSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(OmSub.ofText "zz-not-a-sub-D10").declared

/-- L057 (reviewer D18): the scope a consumption line's `sub` declares. A text that begins with a prefix code this model
declares (`OmSub.prefixes`) is `scoped`: it names an entry of this model's basket rate table. Any other text is
`unscoped`. The text is read once here; the basket rule compares the constructor (it tested the text before). -/
inductive OmScope where
  | scoped
  | unscoped
  deriving Repr, DecidableEq, Inhabited, BEq

def OmScope.ofText (t : String) : OmScope :=
  if OmSub.prefixes.any (fun p => t.startsWith p) then .scoped else .unscoped

-- provenance: regression (the scope reader on a declared prefix and on other text)
#guard OmSub.prefixes.all (fun p => OmScope.ofText (p ++ "x") == .scoped)
  && OmScope.ofText "" == .unscoped && OmScope.ofText "zz-not-a-sub-D18" == .unscoped

end OmGlobal
