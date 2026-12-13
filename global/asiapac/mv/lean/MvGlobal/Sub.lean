import TaxKernel.Global2.InputVocab

/-!
# MvGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry (reviewer D18 added the two texts
TobaccoCustoms classified: heatedTobaccoStick, approvedNicotineReplacement). The rules read the text once into
`MvSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace MvGlobal

inductive MvSub where
  | unstated
  | «bidi»
  | «vapeLiquid»
  | «heatedTobaccoStick»
  | «approvedNicotineReplacement»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def MvSub.ofText : String → MvSub
  | "" => .unstated
  | "bidi" => .«bidi»
  | "vapeLiquid" => .«vapeLiquid»
  | "heatedTobaccoStick" => .«heatedTobaccoStick»
  | "approvedNicotineReplacement" => .«approvedNicotineReplacement»
  | t => .other t

def MvSub.text : MvSub → String
  | .unstated => ""
  | .«bidi» => "bidi"
  | .«vapeLiquid» => "vapeLiquid"
  | .«heatedTobaccoStick» => "heatedTobaccoStick"
  | .«approvedNicotineReplacement» => "approvedNicotineReplacement"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def MvSub.declared : MvSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def MvSub.vocab : List String := ["bidi", "vapeLiquid", "heatedTobaccoStick", "approvedNicotineReplacement"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def MvSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "MvSub (the sub-categories this model's rules and tables name)"
    (fun t => (MvSub.ofText t).declared || MvSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard MvSub.vocab.all (fun t => (MvSub.ofText t).text == t && (MvSub.ofText t).declared)
  && (MvSub.vocab.map MvSub.ofText).eraseDups.length == MvSub.vocab.length
  && MvSub.ofText "" == .unstated && MvSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(MvSub.ofText "zz-not-a-sub-D10").declared

end MvGlobal
