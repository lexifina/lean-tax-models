import TaxKernel.Global2.InputVocab

/-!
# LkGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`LkSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace LkGlobal

inductive LkSub where
  | unstated
  | «60to67mm»
  | «67to72mm»
  | «72to84mm»
  | «arrack»
  | «countryCider»
  | «documentedExport»
  | «gt84mm»
  | «le60mm»
  | «localPlantFermented»
  | «plantFermented»
  | «super»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def LkSub.ofText : String → LkSub
  | "" => .unstated
  | "60to67mm" => .«60to67mm»
  | "67to72mm" => .«67to72mm»
  | "72to84mm" => .«72to84mm»
  | "arrack" => .«arrack»
  | "countryCider" => .«countryCider»
  | "documentedExport" => .«documentedExport»
  | "gt84mm" => .«gt84mm»
  | "le60mm" => .«le60mm»
  | "localPlantFermented" => .«localPlantFermented»
  | "plantFermented" => .«plantFermented»
  | "super" => .«super»
  | t => .other t

def LkSub.text : LkSub → String
  | .unstated => ""
  | .«60to67mm» => "60to67mm"
  | .«67to72mm» => "67to72mm"
  | .«72to84mm» => "72to84mm"
  | .«arrack» => "arrack"
  | .«countryCider» => "countryCider"
  | .«documentedExport» => "documentedExport"
  | .«gt84mm» => "gt84mm"
  | .«le60mm» => "le60mm"
  | .«localPlantFermented» => "localPlantFermented"
  | .«plantFermented» => "plantFermented"
  | .«super» => "super"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def LkSub.declared : LkSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def LkSub.vocab : List String := ["60to67mm", "67to72mm", "72to84mm", "arrack", "countryCider", "documentedExport", "gt84mm", "le60mm", "localPlantFermented", "plantFermented", "super"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def LkSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "LkSub (the sub-categories this model's rules and tables name)"
    (fun t => (LkSub.ofText t).declared || LkSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard LkSub.vocab.all (fun t => (LkSub.ofText t).text == t && (LkSub.ofText t).declared)
  && (LkSub.vocab.map LkSub.ofText).eraseDups.length == LkSub.vocab.length
  && LkSub.ofText "" == .unstated && LkSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(LkSub.ofText "zz-not-a-sub-D10").declared

end LkGlobal
