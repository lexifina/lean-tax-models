import TaxKernel.Global2.InputVocab

/-!
# DeGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`DeSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: "pv") is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace DeGlobal

inductive DeSub where
  | unstated
  | «ordinaryElectricity»
  | «ordinaryMedicine»
  | «pvNonqualifyingSupply»
  | «pvOperatorAtMost30kWp»
  | «pvOperatorEligibleBuilding»
  | «pvQualifyingInstallation»
  | «standardRate»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def DeSub.ofText : String → DeSub
  | "" => .unstated
  | "ordinaryElectricity" => .«ordinaryElectricity»
  | "ordinaryMedicine" => .«ordinaryMedicine»
  | "pvNonqualifyingSupply" => .«pvNonqualifyingSupply»
  | "pvOperatorAtMost30kWp" => .«pvOperatorAtMost30kWp»
  | "pvOperatorEligibleBuilding" => .«pvOperatorEligibleBuilding»
  | "pvQualifyingInstallation" => .«pvQualifyingInstallation»
  | "standardRate" => .«standardRate»
  | t => .other t

def DeSub.text : DeSub → String
  | .unstated => ""
  | .«ordinaryElectricity» => "ordinaryElectricity"
  | .«ordinaryMedicine» => "ordinaryMedicine"
  | .«pvNonqualifyingSupply» => "pvNonqualifyingSupply"
  | .«pvOperatorAtMost30kWp» => "pvOperatorAtMost30kWp"
  | .«pvOperatorEligibleBuilding» => "pvOperatorEligibleBuilding"
  | .«pvQualifyingInstallation» => "pvQualifyingInstallation"
  | .«standardRate» => "standardRate"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def DeSub.declared : DeSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def DeSub.vocab : List String := ["ordinaryElectricity", "ordinaryMedicine", "pvNonqualifyingSupply", "pvOperatorAtMost30kWp", "pvOperatorEligibleBuilding", "pvQualifyingInstallation", "standardRate"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def DeSub.prefixes : List String := ["pv"]

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "DeSub (the sub-categories this model's rules and tables name)"
    (fun t => (DeSub.ofText t).declared || DeSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard DeSub.vocab.all (fun t => (DeSub.ofText t).text == t && (DeSub.ofText t).declared)
  && (DeSub.vocab.map DeSub.ofText).eraseDups.length == DeSub.vocab.length
  && DeSub.ofText "" == .unstated && DeSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(DeSub.ofText "zz-not-a-sub-D10").declared

/-- L057 (reviewer D18): the scope a consumption line's `sub` declares. A text that begins with a prefix code this model
declares (`DeSub.prefixes`) is `scoped`: it names an entry of this model's basket rate table. Any other text is
`unscoped`. The text is read once here; the basket rule compares the constructor (it tested the text before). -/
inductive DeScope where
  | scoped
  | unscoped
  deriving Repr, DecidableEq, Inhabited, BEq

def DeScope.ofText (t : String) : DeScope :=
  if DeSub.prefixes.any (fun p => t.startsWith p) then .scoped else .unscoped

-- provenance: regression (the scope reader on a declared prefix and on other text)
#guard DeSub.prefixes.all (fun p => DeScope.ofText (p ++ "x") == .scoped)
  && DeScope.ofText "" == .unscoped && DeScope.ofText "zz-not-a-sub-D18" == .unscoped

end DeGlobal
