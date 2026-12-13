import TaxKernel.Global2.InputVocab

/-!
# CaGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`CaSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace CaGlobal

inductive CaSub where
  | unstated
  | «fuelChargeTaxableDelivery»
  | «singleServingBakery»
  | «standard_stamped»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def CaSub.ofText : String → CaSub
  | "" => .unstated
  | "fuelChargeTaxableDelivery" => .«fuelChargeTaxableDelivery»
  | "singleServingBakery" => .«singleServingBakery»
  | "standard_stamped" => .«standard_stamped»
  | t => .other t

def CaSub.text : CaSub → String
  | .unstated => ""
  | .«fuelChargeTaxableDelivery» => "fuelChargeTaxableDelivery"
  | .«singleServingBakery» => "singleServingBakery"
  | .«standard_stamped» => "standard_stamped"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def CaSub.declared : CaSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def CaSub.vocab : List String := ["fuelChargeTaxableDelivery", "singleServingBakery", "standard_stamped"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def CaSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "CaSub (the sub-categories this model's rules and tables name)"
    (fun t => (CaSub.ofText t).declared || CaSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard CaSub.vocab.all (fun t => (CaSub.ofText t).text == t && (CaSub.ofText t).declared)
  && (CaSub.vocab.map CaSub.ofText).eraseDups.length == CaSub.vocab.length
  && CaSub.ofText "" == .unstated && CaSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(CaSub.ofText "zz-not-a-sub-D10").declared

end CaGlobal
