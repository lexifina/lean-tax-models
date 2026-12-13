import TaxKernel.Global2.InputVocab

/-!
# NpGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`NpSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace NpGlobal

inductive NpSub where
  | unstated
  | «70to75mm»
  | «75to85mm»
  | «grape»
  | «gt85mm»
  | «le70mm»
  | «nonFilter»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def NpSub.ofText : String → NpSub
  | "" => .unstated
  | "70to75mm" => .«70to75mm»
  | "75to85mm" => .«75to85mm»
  | "grape" => .«grape»
  | "gt85mm" => .«gt85mm»
  | "le70mm" => .«le70mm»
  | "nonFilter" => .«nonFilter»
  | t => .other t

def NpSub.text : NpSub → String
  | .unstated => ""
  | .«70to75mm» => "70to75mm"
  | .«75to85mm» => "75to85mm"
  | .«grape» => "grape"
  | .«gt85mm» => "gt85mm"
  | .«le70mm» => "le70mm"
  | .«nonFilter» => "nonFilter"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def NpSub.declared : NpSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def NpSub.vocab : List String := ["70to75mm", "75to85mm", "grape", "gt85mm", "le70mm", "nonFilter"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def NpSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "NpSub (the sub-categories this model's rules and tables name)"
    (fun t => (NpSub.ofText t).declared || NpSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard NpSub.vocab.all (fun t => (NpSub.ofText t).text == t && (NpSub.ofText t).declared)
  && (NpSub.vocab.map NpSub.ofText).eraseDups.length == NpSub.vocab.length
  && NpSub.ofText "" == .unstated && NpSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(NpSub.ofText "zz-not-a-sub-D10").declared

end NpGlobal
