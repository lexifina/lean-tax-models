import TaxKernel.Global2.InputVocab

/-!
# AdGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`AdSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace AdGlobal

inductive AdSub where
  | unstated
  | «markedFossilHeatingDiesel»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def AdSub.ofText : String → AdSub
  | "" => .unstated
  | "markedFossilHeatingDiesel" => .«markedFossilHeatingDiesel»
  | t => .other t

def AdSub.text : AdSub → String
  | .unstated => ""
  | .«markedFossilHeatingDiesel» => "markedFossilHeatingDiesel"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def AdSub.declared : AdSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def AdSub.vocab : List String := ["markedFossilHeatingDiesel"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def AdSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "AdSub (the sub-categories this model's rules and tables name)"
    (fun t => (AdSub.ofText t).declared || AdSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard AdSub.vocab.all (fun t => (AdSub.ofText t).text == t && (AdSub.ofText t).declared)
  && (AdSub.vocab.map AdSub.ofText).eraseDups.length == AdSub.vocab.length
  && AdSub.ofText "" == .unstated && AdSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(AdSub.ofText "zz-not-a-sub-D10").declared

end AdGlobal
