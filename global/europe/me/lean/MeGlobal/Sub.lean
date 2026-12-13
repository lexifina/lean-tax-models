import TaxKernel.Global2.InputVocab

/-!
# MeGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`MeSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace MeGlobal

inductive MeSub where
  | unstated
  | «coffeeBeverage2202»
  | «coffeeExtract»
  | «coffeeGreen»
  | «coffeeHusks»
  | «coffeePreparation210112»
  | «coffeeProducts»
  | «coffeeRoasted»
  | «coffeeSubstitute09019090»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def MeSub.ofText : String → MeSub
  | "" => .unstated
  | "coffeeBeverage2202" => .«coffeeBeverage2202»
  | "coffeeExtract" => .«coffeeExtract»
  | "coffeeGreen" => .«coffeeGreen»
  | "coffeeHusks" => .«coffeeHusks»
  | "coffeePreparation210112" => .«coffeePreparation210112»
  | "coffeeProducts" => .«coffeeProducts»
  | "coffeeRoasted" => .«coffeeRoasted»
  | "coffeeSubstitute09019090" => .«coffeeSubstitute09019090»
  | t => .other t

def MeSub.text : MeSub → String
  | .unstated => ""
  | .«coffeeBeverage2202» => "coffeeBeverage2202"
  | .«coffeeExtract» => "coffeeExtract"
  | .«coffeeGreen» => "coffeeGreen"
  | .«coffeeHusks» => "coffeeHusks"
  | .«coffeePreparation210112» => "coffeePreparation210112"
  | .«coffeeProducts» => "coffeeProducts"
  | .«coffeeRoasted» => "coffeeRoasted"
  | .«coffeeSubstitute09019090» => "coffeeSubstitute09019090"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def MeSub.declared : MeSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def MeSub.vocab : List String := ["coffeeBeverage2202", "coffeeExtract", "coffeeGreen", "coffeeHusks", "coffeePreparation210112", "coffeeProducts", "coffeeRoasted", "coffeeSubstitute09019090"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def MeSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "MeSub (the sub-categories this model's rules and tables name)"
    (fun t => (MeSub.ofText t).declared || MeSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard MeSub.vocab.all (fun t => (MeSub.ofText t).text == t && (MeSub.ofText t).declared)
  && (MeSub.vocab.map MeSub.ofText).eraseDups.length == MeSub.vocab.length
  && MeSub.ofText "" == .unstated && MeSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(MeSub.ofText "zz-not-a-sub-D10").declared

end MeGlobal
