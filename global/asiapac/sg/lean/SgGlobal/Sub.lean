import TaxKernel.Global2.InputVocab

/-!
# SgGlobal.Sub (L057, reviewer D20 2026-12-13)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The tables declare their `sub` with a
constructor of `SgSub` (`.text`); the rules read the text once into `SgSub` with `ofText` and compare constructors:
`unstated` is the empty text, any other text not listed is `other`, kept as given, and meets no constructor, exactly as it
met no literal before. A consumption line whose `sub` is not declared is named in `"assumedInputs"` (`subNotes`,
`GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace SgGlobal

inductive SgSub where
  | unstated
  | «24011010»
  | «24011020»
  | «24011040»
  | «24011050»
  | «24011090»
  | «24012010»
  | «24012020»
  | «24012030»
  | «24012040»
  | «24012050»
  | «24012090»
  | «24013010»
  | «24013090»
  | «24022010»
  | «24031911»
  | «24031920»
  | «24031991»
  | «24039950»
  | «27112110»
  | «ron97»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def SgSub.ofText : String → SgSub
  | "" => .unstated
  | "24011010" => .«24011010»
  | "24011020" => .«24011020»
  | "24011040" => .«24011040»
  | "24011050" => .«24011050»
  | "24011090" => .«24011090»
  | "24012010" => .«24012010»
  | "24012020" => .«24012020»
  | "24012030" => .«24012030»
  | "24012040" => .«24012040»
  | "24012050" => .«24012050»
  | "24012090" => .«24012090»
  | "24013010" => .«24013010»
  | "24013090" => .«24013090»
  | "24022010" => .«24022010»
  | "24031911" => .«24031911»
  | "24031920" => .«24031920»
  | "24031991" => .«24031991»
  | "24039950" => .«24039950»
  | "27112110" => .«27112110»
  | "ron97" => .«ron97»
  | t => .other t

def SgSub.text : SgSub → String
  | .unstated => ""
  | .«24011010» => "24011010"
  | .«24011020» => "24011020"
  | .«24011040» => "24011040"
  | .«24011050» => "24011050"
  | .«24011090» => "24011090"
  | .«24012010» => "24012010"
  | .«24012020» => "24012020"
  | .«24012030» => "24012030"
  | .«24012040» => "24012040"
  | .«24012050» => "24012050"
  | .«24012090» => "24012090"
  | .«24013010» => "24013010"
  | .«24013090» => "24013090"
  | .«24022010» => "24022010"
  | .«24031911» => "24031911"
  | .«24031920» => "24031920"
  | .«24031991» => "24031991"
  | .«24039950» => "24039950"
  | .«27112110» => "27112110"
  | .«ron97» => "ron97"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def SgSub.declared : SgSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def SgSub.vocab : List String := ["24011010", "24011020", "24011040", "24011050", "24011090", "24012010", "24012020", "24012030", "24012040", "24012050", "24012090", "24013010", "24013090", "24022010", "24031911", "24031920", "24031991", "24039950", "27112110", "ron97"]

/-- L057 (reviewer D20): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "SgSub (the sub-categories this model's rules and tables name)"
    (fun t => (SgSub.ofText t).declared) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard SgSub.vocab.all (fun t => (SgSub.ofText t).text == t && (SgSub.ofText t).declared)
  && (SgSub.vocab.map SgSub.ofText).eraseDups.length == SgSub.vocab.length
  && SgSub.ofText "" == .unstated && SgSub.ofText "zz-not-a-sub-D20" == .other "zz-not-a-sub-D20"
  && !(SgSub.ofText "zz-not-a-sub-D20").declared

end SgGlobal
