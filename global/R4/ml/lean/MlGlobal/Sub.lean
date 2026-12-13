import TaxKernel.Global2.InputVocab

/-!
# MlGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`MlSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace MlGlobal

inductive MlSub where
  | unstated
  | «domesticAlcoholForExport»
  | «importedAlcoholForProduction»
  | «medicinalAlcohol»
  | «range12StatutoryValue»
  | «range3StatutoryValue»
  | «statutoryExciseValue»
  | «warehousedForReexport»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def MlSub.ofText : String → MlSub
  | "" => .unstated
  | "domesticAlcoholForExport" => .«domesticAlcoholForExport»
  | "importedAlcoholForProduction" => .«importedAlcoholForProduction»
  | "medicinalAlcohol" => .«medicinalAlcohol»
  | "range12StatutoryValue" => .«range12StatutoryValue»
  | "range3StatutoryValue" => .«range3StatutoryValue»
  | "statutoryExciseValue" => .«statutoryExciseValue»
  | "warehousedForReexport" => .«warehousedForReexport»
  | t => .other t

def MlSub.text : MlSub → String
  | .unstated => ""
  | .«domesticAlcoholForExport» => "domesticAlcoholForExport"
  | .«importedAlcoholForProduction» => "importedAlcoholForProduction"
  | .«medicinalAlcohol» => "medicinalAlcohol"
  | .«range12StatutoryValue» => "range12StatutoryValue"
  | .«range3StatutoryValue» => "range3StatutoryValue"
  | .«statutoryExciseValue» => "statutoryExciseValue"
  | .«warehousedForReexport» => "warehousedForReexport"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def MlSub.declared : MlSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def MlSub.vocab : List String := ["domesticAlcoholForExport", "importedAlcoholForProduction", "medicinalAlcohol", "range12StatutoryValue", "range3StatutoryValue", "statutoryExciseValue", "warehousedForReexport"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def MlSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "MlSub (the sub-categories this model's rules and tables name)"
    (fun t => (MlSub.ofText t).declared || MlSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard MlSub.vocab.all (fun t => (MlSub.ofText t).text == t && (MlSub.ofText t).declared)
  && (MlSub.vocab.map MlSub.ofText).eraseDups.length == MlSub.vocab.length
  && MlSub.ofText "" == .unstated && MlSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(MlSub.ofText "zz-not-a-sub-D10").declared

end MlGlobal
