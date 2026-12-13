import TaxKernel.Global2.InputVocab

/-!
# MdGlobal.Sub (L057, reviewer D20 2026-12-13)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The tables declare their `sub` with a
constructor of `MdSub` (`.text`); the rules read the text once into `MdSub` with `ofText` and compare constructors:
`unstated` is the empty text, any other text not listed is `other`, kept as given, and meets no constructor, exactly as it
met no literal before. A consumption line whose `sub` is not declared is named in `"assumedInputs"` (`subNotes`,
`GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace MdGlobal

inductive MdSub where
  | unstated
  | «cider»
  | «eLiquid»
  | «fineCut»
  | «heatedTobacco»
  | «lpg»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def MdSub.ofText : String → MdSub
  | "" => .unstated
  | "cider" => .«cider»
  | "eLiquid" => .«eLiquid»
  | "fineCut" => .«fineCut»
  | "heatedTobacco" => .«heatedTobacco»
  | "lpg" => .«lpg»
  | t => .other t

def MdSub.text : MdSub → String
  | .unstated => ""
  | .«cider» => "cider"
  | .«eLiquid» => "eLiquid"
  | .«fineCut» => "fineCut"
  | .«heatedTobacco» => "heatedTobacco"
  | .«lpg» => "lpg"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def MdSub.declared : MdSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def MdSub.vocab : List String := ["cider", "eLiquid", "fineCut", "heatedTobacco", "lpg"]

/-- L057 (reviewer D20): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "MdSub (the sub-categories this model's rules and tables name)"
    (fun t => (MdSub.ofText t).declared) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard MdSub.vocab.all (fun t => (MdSub.ofText t).text == t && (MdSub.ofText t).declared)
  && (MdSub.vocab.map MdSub.ofText).eraseDups.length == MdSub.vocab.length
  && MdSub.ofText "" == .unstated && MdSub.ofText "zz-not-a-sub-D20" == .other "zz-not-a-sub-D20"
  && !(MdSub.ofText "zz-not-a-sub-D20").declared

end MdGlobal
