import TaxKernel.Global2.InputVocab

/-!
# EcGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`EcSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: "ec") is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace EcGlobal

inductive EcSub where
  | unstated
  | «craft»
  | «ecAlcoholicBeverageExCustoms»
  | «ecIndustrialBeerExCustoms»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def EcSub.ofText : String → EcSub
  | "" => .unstated
  | "craft" => .«craft»
  | "ecAlcoholicBeverageExCustoms" => .«ecAlcoholicBeverageExCustoms»
  | "ecIndustrialBeerExCustoms" => .«ecIndustrialBeerExCustoms»
  | t => .other t

def EcSub.text : EcSub → String
  | .unstated => ""
  | .«craft» => "craft"
  | .«ecAlcoholicBeverageExCustoms» => "ecAlcoholicBeverageExCustoms"
  | .«ecIndustrialBeerExCustoms» => "ecIndustrialBeerExCustoms"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def EcSub.declared : EcSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def EcSub.vocab : List String := ["craft", "ecAlcoholicBeverageExCustoms", "ecIndustrialBeerExCustoms"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def EcSub.prefixes : List String := ["ec"]

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "EcSub (the sub-categories this model's rules and tables name)"
    (fun t => (EcSub.ofText t).declared || EcSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard EcSub.vocab.all (fun t => (EcSub.ofText t).text == t && (EcSub.ofText t).declared)
  && (EcSub.vocab.map EcSub.ofText).eraseDups.length == EcSub.vocab.length
  && EcSub.ofText "" == .unstated && EcSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(EcSub.ofText "zz-not-a-sub-D10").declared

/-- L057 (reviewer D18): the scope a consumption line's `sub` declares. A text that begins with a prefix code this model
declares (`EcSub.prefixes`) is `scoped`: it names an entry of this model's basket rate table. Any other text is
`unscoped`. The text is read once here; the basket rule compares the constructor (it tested the text before). -/
inductive EcScope where
  | scoped
  | unscoped
  deriving Repr, DecidableEq, Inhabited, BEq

def EcScope.ofText (t : String) : EcScope :=
  if EcSub.prefixes.any (fun p => t.startsWith p) then .scoped else .unscoped

-- provenance: regression (the scope reader on a declared prefix and on other text)
#guard EcSub.prefixes.all (fun p => EcScope.ofText (p ++ "x") == .scoped)
  && EcScope.ofText "" == .unscoped && EcScope.ofText "zz-not-a-sub-D18" == .unscoped

end EcGlobal
