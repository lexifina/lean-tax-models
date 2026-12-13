import TaxKernel.Global2.InputVocab

/-!
# ScGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`ScSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace ScGlobal

inductive ScSub where
  | unstated
  | «scBeerGlassHigh»
  | «scWhiskyGlass»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def ScSub.ofText : String → ScSub
  | "" => .unstated
  | "scBeerGlassHigh" => .«scBeerGlassHigh»
  | "scWhiskyGlass" => .«scWhiskyGlass»
  | t => .other t

def ScSub.text : ScSub → String
  | .unstated => ""
  | .«scBeerGlassHigh» => "scBeerGlassHigh"
  | .«scWhiskyGlass» => "scWhiskyGlass"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def ScSub.declared : ScSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def ScSub.vocab : List String := ["scBeerGlassHigh", "scWhiskyGlass"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def ScSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "ScSub (the sub-categories this model's rules and tables name)"
    (fun t => (ScSub.ofText t).declared || ScSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard ScSub.vocab.all (fun t => (ScSub.ofText t).text == t && (ScSub.ofText t).declared)
  && (ScSub.vocab.map ScSub.ofText).eraseDups.length == ScSub.vocab.length
  && ScSub.ofText "" == .unstated && ScSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(ScSub.ofText "zz-not-a-sub-D10").declared

end ScGlobal
