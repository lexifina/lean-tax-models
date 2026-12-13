import TaxKernel.Global2.InputVocab

/-!
# MnGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`MnSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace MnGlobal

inductive MnSub where
  | unstated
  | «highOctane»
  | «lowOctane»
  | «mnApprovedPassengerAllowance»
  | «mnDomesticExport»
  | «mnIndustrialMilkAlcohol»
  | «mnLooseTobacco»
  | «mnPersonalHomeMilkAlcohol»
  | «mnSnuff»
  | «ron90OrLess»
  | «ronAbove90»
  | «snuff»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def MnSub.ofText : String → MnSub
  | "" => .unstated
  | "highOctane" => .«highOctane»
  | "lowOctane" => .«lowOctane»
  | "mnApprovedPassengerAllowance" => .«mnApprovedPassengerAllowance»
  | "mnDomesticExport" => .«mnDomesticExport»
  | "mnIndustrialMilkAlcohol" => .«mnIndustrialMilkAlcohol»
  | "mnLooseTobacco" => .«mnLooseTobacco»
  | "mnPersonalHomeMilkAlcohol" => .«mnPersonalHomeMilkAlcohol»
  | "mnSnuff" => .«mnSnuff»
  | "ron90OrLess" => .«ron90OrLess»
  | "ronAbove90" => .«ronAbove90»
  | "snuff" => .«snuff»
  | t => .other t

def MnSub.text : MnSub → String
  | .unstated => ""
  | .«highOctane» => "highOctane"
  | .«lowOctane» => "lowOctane"
  | .«mnApprovedPassengerAllowance» => "mnApprovedPassengerAllowance"
  | .«mnDomesticExport» => "mnDomesticExport"
  | .«mnIndustrialMilkAlcohol» => "mnIndustrialMilkAlcohol"
  | .«mnLooseTobacco» => "mnLooseTobacco"
  | .«mnPersonalHomeMilkAlcohol» => "mnPersonalHomeMilkAlcohol"
  | .«mnSnuff» => "mnSnuff"
  | .«ron90OrLess» => "ron90OrLess"
  | .«ronAbove90» => "ronAbove90"
  | .«snuff» => "snuff"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def MnSub.declared : MnSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def MnSub.vocab : List String := ["highOctane", "lowOctane", "mnApprovedPassengerAllowance", "mnDomesticExport", "mnIndustrialMilkAlcohol", "mnLooseTobacco", "mnPersonalHomeMilkAlcohol", "mnSnuff", "ron90OrLess", "ronAbove90", "snuff"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def MnSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "MnSub (the sub-categories this model's rules and tables name)"
    (fun t => (MnSub.ofText t).declared || MnSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard MnSub.vocab.all (fun t => (MnSub.ofText t).text == t && (MnSub.ofText t).declared)
  && (MnSub.vocab.map MnSub.ofText).eraseDups.length == MnSub.vocab.length
  && MnSub.ofText "" == .unstated && MnSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(MnSub.ofText "zz-not-a-sub-D10").declared

end MnGlobal
