import TaxKernel.Global2.InputVocab

/-!
# UsGlobal.Sub (L057, reviewer D20 2026-12-13)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The tables declare their `sub` with a
constructor of `UsSub` (`.text`); the rules read the text once into `UsSub` with `ofText` and compare constructors:
`unstated` is the empty text, any other text not listed is `other`, kept as given, and meets no constructor, exactly as it
met no literal before. A consumption line whose `sub` is not declared is named in `"assumedInputs"` (`subNotes`,
`GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace UsGlobal

inductive UsSub where
  | unstated
  | «aviationGasoline»
  | «beer»
  | «candy»
  | «cannabis»
  | «cider»
  | «largeCigar»
  | «maltBeverage»
  | «pipeTobacco»
  | «rollYourOwnTobacco»
  | «smallCigar»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def UsSub.ofText : String → UsSub
  | "" => .unstated
  | "aviationGasoline" => .«aviationGasoline»
  | "beer" => .«beer»
  | "candy" => .«candy»
  | "cannabis" => .«cannabis»
  | "cider" => .«cider»
  | "largeCigar" => .«largeCigar»
  | "maltBeverage" => .«maltBeverage»
  | "pipeTobacco" => .«pipeTobacco»
  | "rollYourOwnTobacco" => .«rollYourOwnTobacco»
  | "smallCigar" => .«smallCigar»
  | t => .other t

def UsSub.text : UsSub → String
  | .unstated => ""
  | .«aviationGasoline» => "aviationGasoline"
  | .«beer» => "beer"
  | .«candy» => "candy"
  | .«cannabis» => "cannabis"
  | .«cider» => "cider"
  | .«largeCigar» => "largeCigar"
  | .«maltBeverage» => "maltBeverage"
  | .«pipeTobacco» => "pipeTobacco"
  | .«rollYourOwnTobacco» => "rollYourOwnTobacco"
  | .«smallCigar» => "smallCigar"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def UsSub.declared : UsSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def UsSub.vocab : List String := ["aviationGasoline", "beer", "candy", "cannabis", "cider", "largeCigar", "maltBeverage", "pipeTobacco", "rollYourOwnTobacco", "smallCigar"]

/-- L057 (reviewer D20): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "UsSub (the sub-categories this model's rules and tables name)"
    (fun t => (UsSub.ofText t).declared) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard UsSub.vocab.all (fun t => (UsSub.ofText t).text == t && (UsSub.ofText t).declared)
  && (UsSub.vocab.map UsSub.ofText).eraseDups.length == UsSub.vocab.length
  && UsSub.ofText "" == .unstated && UsSub.ofText "zz-not-a-sub-D20" == .other "zz-not-a-sub-D20"
  && !(UsSub.ofText "zz-not-a-sub-D20").declared

end UsGlobal
