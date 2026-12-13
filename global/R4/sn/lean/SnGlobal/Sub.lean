import TaxKernel.Global2.InputVocab

/-!
# SnGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`SnSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace SnGlobal

inductive SnSub where
  | unstated
  | «actualExport»
  | «domesticStatutoryValue»
  | «ordinaryNoRoadLevy»
  | «pureCider»
  | «standardNoRoadLevy»
  | «statutoryValueFloorConfirmed»
  | «superNoRoadLevy»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def SnSub.ofText : String → SnSub
  | "" => .unstated
  | "actualExport" => .«actualExport»
  | "domesticStatutoryValue" => .«domesticStatutoryValue»
  | "ordinaryNoRoadLevy" => .«ordinaryNoRoadLevy»
  | "pureCider" => .«pureCider»
  | "standardNoRoadLevy" => .«standardNoRoadLevy»
  | "statutoryValueFloorConfirmed" => .«statutoryValueFloorConfirmed»
  | "superNoRoadLevy" => .«superNoRoadLevy»
  | t => .other t

def SnSub.text : SnSub → String
  | .unstated => ""
  | .«actualExport» => "actualExport"
  | .«domesticStatutoryValue» => "domesticStatutoryValue"
  | .«ordinaryNoRoadLevy» => "ordinaryNoRoadLevy"
  | .«pureCider» => "pureCider"
  | .«standardNoRoadLevy» => "standardNoRoadLevy"
  | .«statutoryValueFloorConfirmed» => "statutoryValueFloorConfirmed"
  | .«superNoRoadLevy» => "superNoRoadLevy"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def SnSub.declared : SnSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def SnSub.vocab : List String := ["actualExport", "domesticStatutoryValue", "ordinaryNoRoadLevy", "pureCider", "standardNoRoadLevy", "statutoryValueFloorConfirmed", "superNoRoadLevy"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def SnSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "SnSub (the sub-categories this model's rules and tables name)"
    (fun t => (SnSub.ofText t).declared || SnSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard SnSub.vocab.all (fun t => (SnSub.ofText t).text == t && (SnSub.ofText t).declared)
  && (SnSub.vocab.map SnSub.ofText).eraseDups.length == SnSub.vocab.length
  && SnSub.ofText "" == .unstated && SnSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(SnSub.ofText "zz-not-a-sub-D10").declared

end SnGlobal
