import TaxKernel.Global2.InputVocab

/-!
# NzGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`NzSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace NzGlobal

inductive NzSub where
  | unstated
  | «99.65.21B»
  | «fortified»
  | «largeCigarettes»
  | «smallCigarettes»
  | «smoking»
  | «tobacco»
  | «unfortified»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def NzSub.ofText : String → NzSub
  | "" => .unstated
  | "99.65.21B" => .«99.65.21B»
  | "fortified" => .«fortified»
  | "largeCigarettes" => .«largeCigarettes»
  | "smallCigarettes" => .«smallCigarettes»
  | "smoking" => .«smoking»
  | "tobacco" => .«tobacco»
  | "unfortified" => .«unfortified»
  | t => .other t

def NzSub.text : NzSub → String
  | .unstated => ""
  | .«99.65.21B» => "99.65.21B"
  | .«fortified» => "fortified"
  | .«largeCigarettes» => "largeCigarettes"
  | .«smallCigarettes» => "smallCigarettes"
  | .«smoking» => "smoking"
  | .«tobacco» => "tobacco"
  | .«unfortified» => "unfortified"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def NzSub.declared : NzSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def NzSub.vocab : List String := ["99.65.21B", "fortified", "largeCigarettes", "smallCigarettes", "smoking", "tobacco", "unfortified"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def NzSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "NzSub (the sub-categories this model's rules and tables name)"
    (fun t => (NzSub.ofText t).declared || NzSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard NzSub.vocab.all (fun t => (NzSub.ofText t).text == t && (NzSub.ofText t).declared)
  && (NzSub.vocab.map NzSub.ofText).eraseDups.length == NzSub.vocab.length
  && NzSub.ofText "" == .unstated && NzSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(NzSub.ofText "zz-not-a-sub-D10").declared

end NzGlobal
