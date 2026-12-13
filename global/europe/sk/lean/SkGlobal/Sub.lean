import TaxKernel.Global2.InputVocab

/-!
# SkGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`SkSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace SkGlobal

inductive SkSub where
  | unstated
  | «advertisingOver50Percent»
  | «alcoholOverHalfPercent»
  | «chocolate»
  | «dieteticListedChocolate»
  | «eroticOver10Percent»
  | «foodOnly»
  | «freshPotatoes»
  | «nonAlcoholicBeverage»
  | «qualifyingFrequentPress»
  | «qualifyingPrintedBook»
  | «regulatedFacility»
  | «statutoryProvider»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def SkSub.ofText : String → SkSub
  | "" => .unstated
  | "advertisingOver50Percent" => .«advertisingOver50Percent»
  | "alcoholOverHalfPercent" => .«alcoholOverHalfPercent»
  | "chocolate" => .«chocolate»
  | "dieteticListedChocolate" => .«dieteticListedChocolate»
  | "eroticOver10Percent" => .«eroticOver10Percent»
  | "foodOnly" => .«foodOnly»
  | "freshPotatoes" => .«freshPotatoes»
  | "nonAlcoholicBeverage" => .«nonAlcoholicBeverage»
  | "qualifyingFrequentPress" => .«qualifyingFrequentPress»
  | "qualifyingPrintedBook" => .«qualifyingPrintedBook»
  | "regulatedFacility" => .«regulatedFacility»
  | "statutoryProvider" => .«statutoryProvider»
  | t => .other t

def SkSub.text : SkSub → String
  | .unstated => ""
  | .«advertisingOver50Percent» => "advertisingOver50Percent"
  | .«alcoholOverHalfPercent» => "alcoholOverHalfPercent"
  | .«chocolate» => "chocolate"
  | .«dieteticListedChocolate» => "dieteticListedChocolate"
  | .«eroticOver10Percent» => "eroticOver10Percent"
  | .«foodOnly» => "foodOnly"
  | .«freshPotatoes» => "freshPotatoes"
  | .«nonAlcoholicBeverage» => "nonAlcoholicBeverage"
  | .«qualifyingFrequentPress» => "qualifyingFrequentPress"
  | .«qualifyingPrintedBook» => "qualifyingPrintedBook"
  | .«regulatedFacility» => "regulatedFacility"
  | .«statutoryProvider» => "statutoryProvider"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def SkSub.declared : SkSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def SkSub.vocab : List String := ["advertisingOver50Percent", "alcoholOverHalfPercent", "chocolate", "dieteticListedChocolate", "eroticOver10Percent", "foodOnly", "freshPotatoes", "nonAlcoholicBeverage", "qualifyingFrequentPress", "qualifyingPrintedBook", "regulatedFacility", "statutoryProvider"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def SkSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "SkSub (the sub-categories this model's rules and tables name)"
    (fun t => (SkSub.ofText t).declared || SkSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard SkSub.vocab.all (fun t => (SkSub.ofText t).text == t && (SkSub.ofText t).declared)
  && (SkSub.vocab.map SkSub.ofText).eraseDups.length == SkSub.vocab.length
  && SkSub.ofText "" == .unstated && SkSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(SkSub.ofText "zz-not-a-sub-D10").declared

end SkGlobal
