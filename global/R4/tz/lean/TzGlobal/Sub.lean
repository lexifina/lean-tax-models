import TaxKernel.Global2.InputVocab

/-!
# TzGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`TzSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace TzGlobal

inductive TzSub where
  | unstated
  | «importedBarley»
  | «localBarley100»
  | «tzImportedNonliquidMargarine»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def TzSub.ofText : String → TzSub
  | "" => .unstated
  | "importedBarley" => .«importedBarley»
  | "localBarley100" => .«localBarley100»
  | "tzImportedNonliquidMargarine" => .«tzImportedNonliquidMargarine»
  | t => .other t

def TzSub.text : TzSub → String
  | .unstated => ""
  | .«importedBarley» => "importedBarley"
  | .«localBarley100» => "localBarley100"
  | .«tzImportedNonliquidMargarine» => "tzImportedNonliquidMargarine"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def TzSub.declared : TzSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def TzSub.vocab : List String := ["importedBarley", "localBarley100", "tzImportedNonliquidMargarine"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def TzSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "TzSub (the sub-categories this model's rules and tables name)"
    (fun t => (TzSub.ofText t).declared || TzSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard TzSub.vocab.all (fun t => (TzSub.ofText t).text == t && (TzSub.ofText t).declared)
  && (TzSub.vocab.map TzSub.ofText).eraseDups.length == TzSub.vocab.length
  && TzSub.ofText "" == .unstated && TzSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(TzSub.ofText "zz-not-a-sub-D10").declared

end TzGlobal
