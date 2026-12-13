import TaxKernel.Global2.InputVocab

/-!
# MhGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`MhSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace MhGlobal

inductive MhSub where
  | unstated
  | «carbonated»
  | «cigar»
  | «mixedDrink»
  | «newMotorVehicle»
  | «nonCarbonated»
  | «publicTransportVehicle»
  | «usedMotorVehicle»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def MhSub.ofText : String → MhSub
  | "" => .unstated
  | "carbonated" => .«carbonated»
  | "cigar" => .«cigar»
  | "mixedDrink" => .«mixedDrink»
  | "newMotorVehicle" => .«newMotorVehicle»
  | "nonCarbonated" => .«nonCarbonated»
  | "publicTransportVehicle" => .«publicTransportVehicle»
  | "usedMotorVehicle" => .«usedMotorVehicle»
  | t => .other t

def MhSub.text : MhSub → String
  | .unstated => ""
  | .«carbonated» => "carbonated"
  | .«cigar» => "cigar"
  | .«mixedDrink» => "mixedDrink"
  | .«newMotorVehicle» => "newMotorVehicle"
  | .«nonCarbonated» => "nonCarbonated"
  | .«publicTransportVehicle» => "publicTransportVehicle"
  | .«usedMotorVehicle» => "usedMotorVehicle"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def MhSub.declared : MhSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def MhSub.vocab : List String := ["carbonated", "cigar", "mixedDrink", "newMotorVehicle", "nonCarbonated", "publicTransportVehicle", "usedMotorVehicle"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def MhSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "MhSub (the sub-categories this model's rules and tables name)"
    (fun t => (MhSub.ofText t).declared || MhSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard MhSub.vocab.all (fun t => (MhSub.ofText t).text == t && (MhSub.ofText t).declared)
  && (MhSub.vocab.map MhSub.ofText).eraseDups.length == MhSub.vocab.length
  && MhSub.ofText "" == .unstated && MhSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(MhSub.ofText "zz-not-a-sub-D10").declared

end MhGlobal
