import TaxKernel.Global2.InputVocab

/-!
# ZmGlobal.Sub (L057, reviewer D10 2026-12-12)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The rules read the text once into
`ZmSub` with `ofText` and compare constructors (they compared the text): `unstated` is the empty text, any other text
not listed is `other`, kept as given, and meets no constructor, exactly as it met no literal before. A consumption line
whose `sub` is not declared (and that no prefix test of the model takes: none) is named in
`"assumedInputs"` (`subNotes`, `GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace ZmGlobal

inductive ZmSub where
  | unstated
  | «bottledWater»
  | «carrierBags»
  | «cartridges»
  | «cement»
  | «cider»
  | «coal»
  | «coke»
  | «cosmetics»
  | «ecigarettes»
  | «firearms»
  | «heatedTobacco»
  | «kerosene»
  | «lightOils»
  | «lpg»
  | «mineralWater»
  | «nicotine»
  | «opaque»
  | «petroleumGas»
  | «plasticBags»
  | «reconstitutedMilk»
  | «stillWater»
  | «sweetenedWater»
  | «vape»
  | «whiteSpirit»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def ZmSub.ofText : String → ZmSub
  | "" => .unstated
  | "bottledWater" => .«bottledWater»
  | "carrierBags" => .«carrierBags»
  | "cartridges" => .«cartridges»
  | "cement" => .«cement»
  | "cider" => .«cider»
  | "coal" => .«coal»
  | "coke" => .«coke»
  | "cosmetics" => .«cosmetics»
  | "ecigarettes" => .«ecigarettes»
  | "firearms" => .«firearms»
  | "heatedTobacco" => .«heatedTobacco»
  | "kerosene" => .«kerosene»
  | "lightOils" => .«lightOils»
  | "lpg" => .«lpg»
  | "mineralWater" => .«mineralWater»
  | "nicotine" => .«nicotine»
  | "opaque" => .«opaque»
  | "petroleumGas" => .«petroleumGas»
  | "plasticBags" => .«plasticBags»
  | "reconstitutedMilk" => .«reconstitutedMilk»
  | "stillWater" => .«stillWater»
  | "sweetenedWater" => .«sweetenedWater»
  | "vape" => .«vape»
  | "whiteSpirit" => .«whiteSpirit»
  | t => .other t

def ZmSub.text : ZmSub → String
  | .unstated => ""
  | .«bottledWater» => "bottledWater"
  | .«carrierBags» => "carrierBags"
  | .«cartridges» => "cartridges"
  | .«cement» => "cement"
  | .«cider» => "cider"
  | .«coal» => "coal"
  | .«coke» => "coke"
  | .«cosmetics» => "cosmetics"
  | .«ecigarettes» => "ecigarettes"
  | .«firearms» => "firearms"
  | .«heatedTobacco» => "heatedTobacco"
  | .«kerosene» => "kerosene"
  | .«lightOils» => "lightOils"
  | .«lpg» => "lpg"
  | .«mineralWater» => "mineralWater"
  | .«nicotine» => "nicotine"
  | .«opaque» => "opaque"
  | .«petroleumGas» => "petroleumGas"
  | .«plasticBags» => "plasticBags"
  | .«reconstitutedMilk» => "reconstitutedMilk"
  | .«stillWater» => "stillWater"
  | .«sweetenedWater» => "sweetenedWater"
  | .«vape» => "vape"
  | .«whiteSpirit» => "whiteSpirit"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def ZmSub.declared : ZmSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def ZmSub.vocab : List String := ["bottledWater", "carrierBags", "cartridges", "cement", "cider", "coal", "coke", "cosmetics", "ecigarettes", "firearms", "heatedTobacco", "kerosene", "lightOils", "lpg", "mineralWater", "nicotine", "opaque", "petroleumGas", "plasticBags", "reconstitutedMilk", "stillWater", "sweetenedWater", "vape", "whiteSpirit"]

/-- The prefixes a rule of the model tests the text with (`startsWith`): such a text is read by that rule. -/
def ZmSub.prefixes : List String := []

/-- L057 (reviewer D10): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "ZmSub (the sub-categories this model's rules and tables name)"
    (fun t => (ZmSub.ofText t).declared || ZmSub.prefixes.any (fun p => t.startsWith p)) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard ZmSub.vocab.all (fun t => (ZmSub.ofText t).text == t && (ZmSub.ofText t).declared)
  && (ZmSub.vocab.map ZmSub.ofText).eraseDups.length == ZmSub.vocab.length
  && ZmSub.ofText "" == .unstated && ZmSub.ofText "zz-not-a-sub-D10" == .other "zz-not-a-sub-D10"
  && !(ZmSub.ofText "zz-not-a-sub-D10").declared

end ZmGlobal
