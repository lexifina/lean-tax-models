import TaxKernel.Global2.InputVocab

/-!
# CnmoGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`CnmoSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace CnmoGlobal

inductive CnmoSub where
  | unstated
  | «cifValue»
  | «cigarsKg»
  | «manufacturedTobaccoKg»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def CnmoSub.ofText : String → CnmoSub
  | "" => .unstated
  | "cifValue" => .«cifValue»
  | "cigarsKg" => .«cigarsKg»
  | "manufacturedTobaccoKg" => .«manufacturedTobaccoKg»
  | t => .other t

def CnmoSub.text : CnmoSub → String
  | .unstated => ""
  | .«cifValue» => "cifValue"
  | .«cigarsKg» => "cigarsKg"
  | .«manufacturedTobaccoKg» => "manufacturedTobaccoKg"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def CnmoSub.declared : CnmoSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def CnmoSub.vocab : List String := ["cifValue", "cigarsKg", "manufacturedTobaccoKg"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def CnmoSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "CnmoSub (the sub-categories this model's rules and tables name)"
    (fun t => (CnmoSub.ofText t).declared || CnmoSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard CnmoSub.vocab.all (fun t => (CnmoSub.ofText t).text == t && (CnmoSub.ofText t).declared)
  && (CnmoSub.vocab.map CnmoSub.ofText).eraseDups.length == CnmoSub.vocab.length
  && CnmoSub.ofText "" == .unstated && CnmoSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(CnmoSub.ofText "zz-not-a-sub-D10").declared

end CnmoGlobal
