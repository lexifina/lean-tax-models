import TaxKernel.Global2.InputVocab

/-!
# GqGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`GqSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace GqGlobal

inductive GqSub where
  | unstated
  | «advertising»
  | «energyDrink»
  | «pipedWater»
  | «schoolTextbook»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def GqSub.ofText : String → GqSub
  | "" => .unstated
  | "advertising" => .«advertising»
  | "energyDrink" => .«energyDrink»
  | "pipedWater" => .«pipedWater»
  | "schoolTextbook" => .«schoolTextbook»
  | t => .other t

def GqSub.text : GqSub → String
  | .unstated => ""
  | .«advertising» => "advertising"
  | .«energyDrink» => "energyDrink"
  | .«pipedWater» => "pipedWater"
  | .«schoolTextbook» => "schoolTextbook"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def GqSub.declared : GqSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def GqSub.vocab : List String := ["advertising", "energyDrink", "pipedWater", "schoolTextbook"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def GqSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "GqSub (the sub-categories this model's rules and tables name)"
    (fun t => (GqSub.ofText t).declared || GqSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard GqSub.vocab.all (fun t => (GqSub.ofText t).text == t && (GqSub.ofText t).declared)
  && (GqSub.vocab.map GqSub.ofText).eraseDups.length == GqSub.vocab.length
  && GqSub.ofText "" == .unstated && GqSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(GqSub.ofText "zz-not-a-sub-D10").declared

end GqGlobal
