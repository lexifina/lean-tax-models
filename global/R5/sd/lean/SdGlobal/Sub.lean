import TaxKernel.Global2.InputVocab

/-!
# SdGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`SdSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace SdGlobal

inductive SdSub where
  | unstated
  | «bread»
  | «butter»
  | «cheese»
  | «flour»
  | «freshFish»
  | «ghee»
  | «milk»
  | «poultryEggs»
  | «yogurt»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def SdSub.ofText : String → SdSub
  | "" => .unstated
  | "bread" => .«bread»
  | "butter" => .«butter»
  | "cheese" => .«cheese»
  | "flour" => .«flour»
  | "freshFish" => .«freshFish»
  | "ghee" => .«ghee»
  | "milk" => .«milk»
  | "poultryEggs" => .«poultryEggs»
  | "yogurt" => .«yogurt»
  | t => .other t

def SdSub.text : SdSub → String
  | .unstated => ""
  | .«bread» => "bread"
  | .«butter» => "butter"
  | .«cheese» => "cheese"
  | .«flour» => "flour"
  | .«freshFish» => "freshFish"
  | .«ghee» => "ghee"
  | .«milk» => "milk"
  | .«poultryEggs» => "poultryEggs"
  | .«yogurt» => "yogurt"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def SdSub.declared : SdSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def SdSub.vocab : List String := ["bread", "butter", "cheese", "flour", "freshFish", "ghee", "milk", "poultryEggs", "yogurt"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def SdSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "SdSub (the sub-categories this model's rules and tables name)"
    (fun t => (SdSub.ofText t).declared || SdSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard SdSub.vocab.all (fun t => (SdSub.ofText t).text == t && (SdSub.ofText t).declared)
  && (SdSub.vocab.map SdSub.ofText).eraseDups.length == SdSub.vocab.length
  && SdSub.ofText "" == .unstated && SdSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(SdSub.ofText "zz-not-a-sub-D10").declared

end SdGlobal
