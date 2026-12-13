import TaxKernel.Global2.InputVocab

/-!
# ByGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`BySub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace ByGlobal

inductive BySub where
  | unstated
  | «beerCocktail»
  | «cider»
  | «cigar»
  | «cigarillo»
  | «class5»
  | «documentedExport»
  | «eDevice»
  | «eLiquid»
  | «energyDrinks»
  | «filterPriceGroupI»
  | «filterPriceGroupII»
  | «fortifiedFruitWine»
  | «fruitWine»
  | «heated»
  | «hookah»
  | «lowAlcoholNatural»
  | «nicotineHookah»
  | «nicotineProduct»
  | «spiritContaining»
  | «tobaccoSystem»
  | «unfiltered»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def BySub.ofText : String → BySub
  | "" => .unstated
  | "beerCocktail" => .«beerCocktail»
  | "cider" => .«cider»
  | "cigar" => .«cigar»
  | "cigarillo" => .«cigarillo»
  | "class5" => .«class5»
  | "documentedExport" => .«documentedExport»
  | "eDevice" => .«eDevice»
  | "eLiquid" => .«eLiquid»
  | "energyDrinks" => .«energyDrinks»
  | "filterPriceGroupI" => .«filterPriceGroupI»
  | "filterPriceGroupII" => .«filterPriceGroupII»
  | "fortifiedFruitWine" => .«fortifiedFruitWine»
  | "fruitWine" => .«fruitWine»
  | "heated" => .«heated»
  | "hookah" => .«hookah»
  | "lowAlcoholNatural" => .«lowAlcoholNatural»
  | "nicotineHookah" => .«nicotineHookah»
  | "nicotineProduct" => .«nicotineProduct»
  | "spiritContaining" => .«spiritContaining»
  | "tobaccoSystem" => .«tobaccoSystem»
  | "unfiltered" => .«unfiltered»
  | t => .other t

def BySub.text : BySub → String
  | .unstated => ""
  | .«beerCocktail» => "beerCocktail"
  | .«cider» => "cider"
  | .«cigar» => "cigar"
  | .«cigarillo» => "cigarillo"
  | .«class5» => "class5"
  | .«documentedExport» => "documentedExport"
  | .«eDevice» => "eDevice"
  | .«eLiquid» => "eLiquid"
  | .«energyDrinks» => "energyDrinks"
  | .«filterPriceGroupI» => "filterPriceGroupI"
  | .«filterPriceGroupII» => "filterPriceGroupII"
  | .«fortifiedFruitWine» => "fortifiedFruitWine"
  | .«fruitWine» => "fruitWine"
  | .«heated» => "heated"
  | .«hookah» => "hookah"
  | .«lowAlcoholNatural» => "lowAlcoholNatural"
  | .«nicotineHookah» => "nicotineHookah"
  | .«nicotineProduct» => "nicotineProduct"
  | .«spiritContaining» => "spiritContaining"
  | .«tobaccoSystem» => "tobaccoSystem"
  | .«unfiltered» => "unfiltered"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def BySub.declared : BySub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def BySub.vocab : List String := ["beerCocktail", "cider", "cigar", "cigarillo", "class5", "documentedExport", "eDevice", "eLiquid", "energyDrinks", "filterPriceGroupI", "filterPriceGroupII", "fortifiedFruitWine", "fruitWine", "heated", "hookah", "lowAlcoholNatural", "nicotineHookah", "nicotineProduct", "spiritContaining", "tobaccoSystem", "unfiltered"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def BySub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "BySub (the sub-categories this model's rules and tables name)"
    (fun t => (BySub.ofText t).declared || BySub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard BySub.vocab.all (fun t => (BySub.ofText t).text == t && (BySub.ofText t).declared)
  && (BySub.vocab.map BySub.ofText).eraseDups.length == BySub.vocab.length
  && BySub.ofText "" == .unstated && BySub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(BySub.ofText "zz-not-a-sub-D10").declared

end ByGlobal
