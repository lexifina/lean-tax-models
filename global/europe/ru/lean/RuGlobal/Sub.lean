import TaxKernel.Global2.InputVocab

/-!
# RuGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`RuSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace RuGlobal

inductive RuSub where
  | unstated
  | «advertising»
  | «erotic»
  | «fortified»
  | «sparkling»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def RuSub.ofText : String → RuSub
  | "" => .unstated
  | "advertising" => .«advertising»
  | "erotic" => .«erotic»
  | "fortified" => .«fortified»
  | "sparkling" => .«sparkling»
  | t => .other t

def RuSub.text : RuSub → String
  | .unstated => ""
  | .«advertising» => "advertising"
  | .«erotic» => "erotic"
  | .«fortified» => "fortified"
  | .«sparkling» => "sparkling"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def RuSub.declared : RuSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def RuSub.vocab : List String := ["advertising", "erotic", "fortified", "sparkling"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def RuSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "RuSub (the sub-categories this model's rules and tables name)"
    (fun t => (RuSub.ofText t).declared || RuSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard RuSub.vocab.all (fun t => (RuSub.ofText t).text == t && (RuSub.ofText t).declared)
  && (RuSub.vocab.map RuSub.ofText).eraseDups.length == RuSub.vocab.length
  && RuSub.ofText "" == .unstated && RuSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(RuSub.ofText "zz-not-a-sub-D10").declared

end RuGlobal
