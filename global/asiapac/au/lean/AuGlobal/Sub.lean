import TaxKernel.Global2.InputVocab

/-!
# AuGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`AuSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace AuGlobal

inductive AuSub where
  | unstated
  | «hotFood»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def AuSub.ofText : String → AuSub
  | "" => .unstated
  | "hotFood" => .«hotFood»
  | t => .other t

def AuSub.text : AuSub → String
  | .unstated => ""
  | .«hotFood» => "hotFood"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def AuSub.declared : AuSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def AuSub.vocab : List String := ["hotFood"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def AuSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "AuSub (the sub-categories this model's rules and tables name)"
    (fun t => (AuSub.ofText t).declared || AuSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard AuSub.vocab.all (fun t => (AuSub.ofText t).text == t && (AuSub.ofText t).declared)
  && (AuSub.vocab.map AuSub.ofText).eraseDups.length == AuSub.vocab.length
  && AuSub.ofText "" == .unstated && AuSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(AuSub.ofText "zz-not-a-sub-D10").declared

end AuGlobal
