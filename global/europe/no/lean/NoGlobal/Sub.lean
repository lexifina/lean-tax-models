import TaxKernel.Global2.InputVocab

/-!
# NoGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`NoSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: "no") is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace NoGlobal

inductive NoSub where
  | unstated
  | «fossilRoadFuel»
  | «noTaxableChewingTobacco»
  | «noTaxableCigar»
  | «noTaxableHeatedTobacco»
  | «noTaxableSmokingTobacco»
  | «noTaxableSnus»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def NoSub.ofText : String → NoSub
  | "" => .unstated
  | "fossilRoadFuel" => .«fossilRoadFuel»
  | "noTaxableChewingTobacco" => .«noTaxableChewingTobacco»
  | "noTaxableCigar" => .«noTaxableCigar»
  | "noTaxableHeatedTobacco" => .«noTaxableHeatedTobacco»
  | "noTaxableSmokingTobacco" => .«noTaxableSmokingTobacco»
  | "noTaxableSnus" => .«noTaxableSnus»
  | t => .other t

def NoSub.text : NoSub → String
  | .unstated => ""
  | .«fossilRoadFuel» => "fossilRoadFuel"
  | .«noTaxableChewingTobacco» => "noTaxableChewingTobacco"
  | .«noTaxableCigar» => "noTaxableCigar"
  | .«noTaxableHeatedTobacco» => "noTaxableHeatedTobacco"
  | .«noTaxableSmokingTobacco» => "noTaxableSmokingTobacco"
  | .«noTaxableSnus» => "noTaxableSnus"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def NoSub.declared : NoSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def NoSub.vocab : List String := ["fossilRoadFuel", "noTaxableChewingTobacco", "noTaxableCigar", "noTaxableHeatedTobacco", "noTaxableSmokingTobacco", "noTaxableSnus"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def NoSub.prefixes : List String := ["no"]

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "NoSub (the sub-categories this model's rules and tables name)"
    (fun t => (NoSub.ofText t).declared || NoSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard NoSub.vocab.all (fun t => (NoSub.ofText t).text == t && (NoSub.ofText t).declared)
  && (NoSub.vocab.map NoSub.ofText).eraseDups.length == NoSub.vocab.length
  && NoSub.ofText "" == .unstated && NoSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(NoSub.ofText "zz-not-a-sub-D10").declared

/-- L057 (reviewer D18): the scope a consumption line's `sub` declares. A text that begins with a prefix code this model
declares (`NoSub.prefixes`) is `scoped`: it names an entry of this model's basket rate table. Any other text is
`unscoped`. The text is read once here; the basket rule compares the constructor (it tested the text before). -/
inductive NoScope where
  | scoped
  | unscoped
  deriving Repr, DecidableEq, Inhabited, BEq

def NoScope.ofText (t : String) : NoScope :=
  if NoSub.prefixes.any (fun p => t.startsWith p) then .scoped else .unscoped

-- provenance: regression (the scope reader on a declared prefix and on other text)
#guard NoSub.prefixes.all (fun p => NoScope.ofText (p ++ "x") == .scoped)
  && NoScope.ofText "" == .unscoped && NoScope.ofText "zz-not-a-sub-D18" == .unscoped

end NoGlobal
