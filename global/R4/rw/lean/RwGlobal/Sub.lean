import TaxKernel.Global2.InputVocab

/-!
# RwGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`RwSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace RwGlobal

inductive RwSub where
  | unstated
  | «aeratedWater»
  | «lemonade»
  | «local70StatutoryValue»
  | «mineralWater»
  | «plainWater»
  | «retailPrice20Pack»
  | «soda»
  | «sodaWater»
  | «sparklingWater»
  | «statutoryExciseValue»
  | «water»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def RwSub.ofText : String → RwSub
  | "" => .unstated
  | "aeratedWater" => .«aeratedWater»
  | "lemonade" => .«lemonade»
  | "local70StatutoryValue" => .«local70StatutoryValue»
  | "mineralWater" => .«mineralWater»
  | "plainWater" => .«plainWater»
  | "retailPrice20Pack" => .«retailPrice20Pack»
  | "soda" => .«soda»
  | "sodaWater" => .«sodaWater»
  | "sparklingWater" => .«sparklingWater»
  | "statutoryExciseValue" => .«statutoryExciseValue»
  | "water" => .«water»
  | t => .other t

def RwSub.text : RwSub → String
  | .unstated => ""
  | .«aeratedWater» => "aeratedWater"
  | .«lemonade» => "lemonade"
  | .«local70StatutoryValue» => "local70StatutoryValue"
  | .«mineralWater» => "mineralWater"
  | .«plainWater» => "plainWater"
  | .«retailPrice20Pack» => "retailPrice20Pack"
  | .«soda» => "soda"
  | .«sodaWater» => "sodaWater"
  | .«sparklingWater» => "sparklingWater"
  | .«statutoryExciseValue» => "statutoryExciseValue"
  | .«water» => "water"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def RwSub.declared : RwSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def RwSub.vocab : List String := ["aeratedWater", "lemonade", "local70StatutoryValue", "mineralWater", "plainWater", "retailPrice20Pack", "soda", "sodaWater", "sparklingWater", "statutoryExciseValue", "water"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def RwSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "RwSub (the sub-categories this model's rules and tables name)"
    (fun t => (RwSub.ofText t).declared || RwSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard RwSub.vocab.all (fun t => (RwSub.ofText t).text == t && (RwSub.ofText t).declared)
  && (RwSub.vocab.map RwSub.ofText).eraseDups.length == RwSub.vocab.length
  && RwSub.ofText "" == .unstated && RwSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(RwSub.ofText "zz-not-a-sub-D10").declared

end RwGlobal
