import TaxKernel.Global2.InputVocab

/-!
# EtGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`EtSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace EtGlobal

inductive EtSub where
  | unstated
  | «benzeneStatutoryValue»
  | «bottledSpiritsStatutoryValue»
  | «dieselStatutoryValue»
  | «lowLocalContentStatutoryValue»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def EtSub.ofText : String → EtSub
  | "" => .unstated
  | "benzeneStatutoryValue" => .«benzeneStatutoryValue»
  | "bottledSpiritsStatutoryValue" => .«bottledSpiritsStatutoryValue»
  | "dieselStatutoryValue" => .«dieselStatutoryValue»
  | "lowLocalContentStatutoryValue" => .«lowLocalContentStatutoryValue»
  | t => .other t

def EtSub.text : EtSub → String
  | .unstated => ""
  | .«benzeneStatutoryValue» => "benzeneStatutoryValue"
  | .«bottledSpiritsStatutoryValue» => "bottledSpiritsStatutoryValue"
  | .«dieselStatutoryValue» => "dieselStatutoryValue"
  | .«lowLocalContentStatutoryValue» => "lowLocalContentStatutoryValue"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def EtSub.declared : EtSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def EtSub.vocab : List String := ["benzeneStatutoryValue", "bottledSpiritsStatutoryValue", "dieselStatutoryValue", "lowLocalContentStatutoryValue"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def EtSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "EtSub (the sub-categories this model's rules and tables name)"
    (fun t => (EtSub.ofText t).declared || EtSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard EtSub.vocab.all (fun t => (EtSub.ofText t).text == t && (EtSub.ofText t).declared)
  && (EtSub.vocab.map EtSub.ofText).eraseDups.length == EtSub.vocab.length
  && EtSub.ofText "" == .unstated && EtSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(EtSub.ofText "zz-not-a-sub-D10").declared

end EtGlobal
