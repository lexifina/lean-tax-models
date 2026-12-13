import TaxKernel.Global2.InputVocab

/-!
# VnGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`VnSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: "vn") is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace VnGlobal

inductive VnSub where
  | unstated
  | «e10»
  | «e5»
  | «vnBottledWaterEligible»
  | «vnCleanWater»
  | «vnFarmerUnprocessed»
  | «vnMetalProduct»
  | «vnNewspaper»
  | «vnNonlifeOrdinary»
  | «vnOrdinaryRealEstate»
  | «vnPublicBusTramInlandWaterway»
  | «vnSocialHousing»
  | «vnTextbook»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def VnSub.ofText : String → VnSub
  | "" => .unstated
  | "e10" => .«e10»
  | "e5" => .«e5»
  | "vnBottledWaterEligible" => .«vnBottledWaterEligible»
  | "vnCleanWater" => .«vnCleanWater»
  | "vnFarmerUnprocessed" => .«vnFarmerUnprocessed»
  | "vnMetalProduct" => .«vnMetalProduct»
  | "vnNewspaper" => .«vnNewspaper»
  | "vnNonlifeOrdinary" => .«vnNonlifeOrdinary»
  | "vnOrdinaryRealEstate" => .«vnOrdinaryRealEstate»
  | "vnPublicBusTramInlandWaterway" => .«vnPublicBusTramInlandWaterway»
  | "vnSocialHousing" => .«vnSocialHousing»
  | "vnTextbook" => .«vnTextbook»
  | t => .other t

def VnSub.text : VnSub → String
  | .unstated => ""
  | .«e10» => "e10"
  | .«e5» => "e5"
  | .«vnBottledWaterEligible» => "vnBottledWaterEligible"
  | .«vnCleanWater» => "vnCleanWater"
  | .«vnFarmerUnprocessed» => "vnFarmerUnprocessed"
  | .«vnMetalProduct» => "vnMetalProduct"
  | .«vnNewspaper» => "vnNewspaper"
  | .«vnNonlifeOrdinary» => "vnNonlifeOrdinary"
  | .«vnOrdinaryRealEstate» => "vnOrdinaryRealEstate"
  | .«vnPublicBusTramInlandWaterway» => "vnPublicBusTramInlandWaterway"
  | .«vnSocialHousing» => "vnSocialHousing"
  | .«vnTextbook» => "vnTextbook"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def VnSub.declared : VnSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def VnSub.vocab : List String := ["e10", "e5", "vnBottledWaterEligible", "vnCleanWater", "vnFarmerUnprocessed", "vnMetalProduct", "vnNewspaper", "vnNonlifeOrdinary", "vnOrdinaryRealEstate", "vnPublicBusTramInlandWaterway", "vnSocialHousing", "vnTextbook"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def VnSub.prefixes : List String := ["vn"]

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "VnSub (the sub-categories this model's rules and tables name)"
    (fun t => (VnSub.ofText t).declared || VnSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard VnSub.vocab.all (fun t => (VnSub.ofText t).text == t && (VnSub.ofText t).declared)
  && (VnSub.vocab.map VnSub.ofText).eraseDups.length == VnSub.vocab.length
  && VnSub.ofText "" == .unstated && VnSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(VnSub.ofText "zz-not-a-sub-D10").declared

/-- L057 (reviewer D18): the scope a consumption line's `sub` declares. A text that begins with a prefix code this model
declares (`VnSub.prefixes`) is `scoped`: it names an entry of this model's basket rate table. Any other text is
`unscoped`. The text is read once here; the basket rule compares the constructor (it tested the text before). -/
inductive VnScope where
  | scoped
  | unscoped
  deriving Repr, DecidableEq, Inhabited, BEq

def VnScope.ofText (t : String) : VnScope :=
  if VnSub.prefixes.any (fun p => t.startsWith p) then .scoped else .unscoped

-- provenance: regression (the scope reader on a declared prefix and on other text)
#guard VnSub.prefixes.all (fun p => VnScope.ofText (p ++ "x") == .scoped)
  && VnScope.ofText "" == .unscoped && VnScope.ofText "zz-not-a-sub-D18" == .unscoped

end VnGlobal
