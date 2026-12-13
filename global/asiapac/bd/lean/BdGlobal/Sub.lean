import TaxKernel.Global2.InputVocab

/-!
# BdGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`BdSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace BdGlobal

inductive BdSub where
  | unstated
  | «deposit»
  | «englishMedium»
  | «freshUnpackedVegetables»
  | «government»
  | «life»
  | «lpg»
  | «powderMilkFromLiquid»
  | «sdImportForExportValue»
  | «sdImportHomeValue»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def BdSub.ofText : String → BdSub
  | "" => .unstated
  | "deposit" => .«deposit»
  | "englishMedium" => .«englishMedium»
  | "freshUnpackedVegetables" => .«freshUnpackedVegetables»
  | "government" => .«government»
  | "life" => .«life»
  | "lpg" => .«lpg»
  | "powderMilkFromLiquid" => .«powderMilkFromLiquid»
  | "sdImportForExportValue" => .«sdImportForExportValue»
  | "sdImportHomeValue" => .«sdImportHomeValue»
  | t => .other t

def BdSub.text : BdSub → String
  | .unstated => ""
  | .«deposit» => "deposit"
  | .«englishMedium» => "englishMedium"
  | .«freshUnpackedVegetables» => "freshUnpackedVegetables"
  | .«government» => "government"
  | .«life» => "life"
  | .«lpg» => "lpg"
  | .«powderMilkFromLiquid» => "powderMilkFromLiquid"
  | .«sdImportForExportValue» => "sdImportForExportValue"
  | .«sdImportHomeValue» => "sdImportHomeValue"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def BdSub.declared : BdSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def BdSub.vocab : List String := ["deposit", "englishMedium", "freshUnpackedVegetables", "government", "life", "lpg", "powderMilkFromLiquid", "sdImportForExportValue", "sdImportHomeValue"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def BdSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "BdSub (the sub-categories this model's rules and tables name)"
    (fun t => (BdSub.ofText t).declared || BdSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard BdSub.vocab.all (fun t => (BdSub.ofText t).text == t && (BdSub.ofText t).declared)
  && (BdSub.vocab.map BdSub.ofText).eraseDups.length == BdSub.vocab.length
  && BdSub.ofText "" == .unstated && BdSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(BdSub.ofText "zz-not-a-sub-D10").declared

end BdGlobal
