import TaxKernel.Global2.InputVocab

/-!
# BaGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`BaSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace BaGlobal

inductive BaSub where
  | unstated
  | «actualExport»
  | «certifiedSmallProducer»
  | «diplomaticReciprocityAct»
  | «grapeWine»
  | «leadedRoad15C»
  | «naturalFruitRakija»
  | «registeredProductionInput»
  | «road15C»
  | «standardProducer»
  | «standardSpirits»
  | «unleadedRoad15C»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def BaSub.ofText : String → BaSub
  | "" => .unstated
  | "actualExport" => .«actualExport»
  | "certifiedSmallProducer" => .«certifiedSmallProducer»
  | "diplomaticReciprocityAct" => .«diplomaticReciprocityAct»
  | "grapeWine" => .«grapeWine»
  | "leadedRoad15C" => .«leadedRoad15C»
  | "naturalFruitRakija" => .«naturalFruitRakija»
  | "registeredProductionInput" => .«registeredProductionInput»
  | "road15C" => .«road15C»
  | "standardProducer" => .«standardProducer»
  | "standardSpirits" => .«standardSpirits»
  | "unleadedRoad15C" => .«unleadedRoad15C»
  | t => .other t

def BaSub.text : BaSub → String
  | .unstated => ""
  | .«actualExport» => "actualExport"
  | .«certifiedSmallProducer» => "certifiedSmallProducer"
  | .«diplomaticReciprocityAct» => "diplomaticReciprocityAct"
  | .«grapeWine» => "grapeWine"
  | .«leadedRoad15C» => "leadedRoad15C"
  | .«naturalFruitRakija» => "naturalFruitRakija"
  | .«registeredProductionInput» => "registeredProductionInput"
  | .«road15C» => "road15C"
  | .«standardProducer» => "standardProducer"
  | .«standardSpirits» => "standardSpirits"
  | .«unleadedRoad15C» => "unleadedRoad15C"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def BaSub.declared : BaSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def BaSub.vocab : List String := ["actualExport", "certifiedSmallProducer", "diplomaticReciprocityAct", "grapeWine", "leadedRoad15C", "naturalFruitRakija", "registeredProductionInput", "road15C", "standardProducer", "standardSpirits", "unleadedRoad15C"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def BaSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "BaSub (the sub-categories this model's rules and tables name)"
    (fun t => (BaSub.ofText t).declared || BaSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard BaSub.vocab.all (fun t => (BaSub.ofText t).text == t && (BaSub.ofText t).declared)
  && (BaSub.vocab.map BaSub.ofText).eraseDups.length == BaSub.vocab.length
  && BaSub.ofText "" == .unstated && BaSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(BaSub.ofText "zz-not-a-sub-D10").declared

end BaGlobal
