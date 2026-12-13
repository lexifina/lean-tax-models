import TaxKernel.Global2.InputVocab

/-!
# LbGlobal.Sub (L057, reviewer D20 2026-12-13)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The tables declare their `sub` with a
constructor of `LbSub` (`.text`); the rules read the text once into `LbSub` with `ofText` and compare constructors:
`unstated` is the empty text, any other text not listed is `other`, kept as given, and meets no constructor, exactly as it
met no literal before. A consumption line whose `sub` is not declared is named in `"assumedInputs"` (`subNotes`,
`GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace LbGlobal

inductive LbSub where
  | unstated
  | «arak»
  | «cement»
  | «cigars»
  | «cognac»
  | «energyDrinks»
  | «industrialImpure»
  | «industrialPure»
  | «lbLocalChampagneStyle»
  | «muassel»
  | «shisha»
  | «waterpipe»
  | «whisky12»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def LbSub.ofText : String → LbSub
  | "" => .unstated
  | "arak" => .«arak»
  | "cement" => .«cement»
  | "cigars" => .«cigars»
  | "cognac" => .«cognac»
  | "energyDrinks" => .«energyDrinks»
  | "industrialImpure" => .«industrialImpure»
  | "industrialPure" => .«industrialPure»
  | "lbLocalChampagneStyle" => .«lbLocalChampagneStyle»
  | "muassel" => .«muassel»
  | "shisha" => .«shisha»
  | "waterpipe" => .«waterpipe»
  | "whisky12" => .«whisky12»
  | t => .other t

def LbSub.text : LbSub → String
  | .unstated => ""
  | .«arak» => "arak"
  | .«cement» => "cement"
  | .«cigars» => "cigars"
  | .«cognac» => "cognac"
  | .«energyDrinks» => "energyDrinks"
  | .«industrialImpure» => "industrialImpure"
  | .«industrialPure» => "industrialPure"
  | .«lbLocalChampagneStyle» => "lbLocalChampagneStyle"
  | .«muassel» => "muassel"
  | .«shisha» => "shisha"
  | .«waterpipe» => "waterpipe"
  | .«whisky12» => "whisky12"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def LbSub.declared : LbSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def LbSub.vocab : List String := ["arak", "cement", "cigars", "cognac", "energyDrinks", "industrialImpure", "industrialPure", "lbLocalChampagneStyle", "muassel", "shisha", "waterpipe", "whisky12"]

/-- L057 (reviewer D20): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "LbSub (the sub-categories this model's rules and tables name)"
    (fun t => (LbSub.ofText t).declared) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard LbSub.vocab.all (fun t => (LbSub.ofText t).text == t && (LbSub.ofText t).declared)
  && (LbSub.vocab.map LbSub.ofText).eraseDups.length == LbSub.vocab.length
  && LbSub.ofText "" == .unstated && LbSub.ofText "zz-not-a-sub-D20" == .other "zz-not-a-sub-D20"
  && !(LbSub.ofText "zz-not-a-sub-D20").declared

end LbGlobal
