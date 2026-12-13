import TaxKernel.Global2.InputVocab

/-!
# SaGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`SaSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace SaGlobal

inductive SaSub where
  | unstated
  | «commercialLease»
  | «energyDrinks»
  | «explicitFee»
  | «nonqualifyingMedicine»
  | «qualifyingLifeContract»
  | «softDrinks»
  | «sweetenedDrinks»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def SaSub.ofText : String → SaSub
  | "" => .unstated
  | "commercialLease" => .«commercialLease»
  | "energyDrinks" => .«energyDrinks»
  | "explicitFee" => .«explicitFee»
  | "nonqualifyingMedicine" => .«nonqualifyingMedicine»
  | "qualifyingLifeContract" => .«qualifyingLifeContract»
  | "softDrinks" => .«softDrinks»
  | "sweetenedDrinks" => .«sweetenedDrinks»
  | t => .other t

def SaSub.text : SaSub → String
  | .unstated => ""
  | .«commercialLease» => "commercialLease"
  | .«energyDrinks» => "energyDrinks"
  | .«explicitFee» => "explicitFee"
  | .«nonqualifyingMedicine» => "nonqualifyingMedicine"
  | .«qualifyingLifeContract» => "qualifyingLifeContract"
  | .«softDrinks» => "softDrinks"
  | .«sweetenedDrinks» => "sweetenedDrinks"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def SaSub.declared : SaSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def SaSub.vocab : List String := ["commercialLease", "energyDrinks", "explicitFee", "nonqualifyingMedicine", "qualifyingLifeContract", "softDrinks", "sweetenedDrinks"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def SaSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "SaSub (the sub-categories this model's rules and tables name)"
    (fun t => (SaSub.ofText t).declared || SaSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard SaSub.vocab.all (fun t => (SaSub.ofText t).text == t && (SaSub.ofText t).declared)
  && (SaSub.vocab.map SaSub.ofText).eraseDups.length == SaSub.vocab.length
  && SaSub.ofText "" == .unstated && SaSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(SaSub.ofText "zz-not-a-sub-D10").declared

end SaGlobal
