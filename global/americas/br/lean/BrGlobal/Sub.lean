import TaxKernel.Global2.InputVocab

/-!
# BrGlobal.Sub (L057, reviewer D20 2026-12-13)
The sub-categories (`sub`: a consumption line's `"sub"`, the kernel excise / goods-value tables' `sub`) this model names:
every literal its rules compared the text with, and every `sub` its tables carry. The tables declare their `sub` with a
constructor of `BrSub` (`.text`); the rules read the text once into `BrSub` with `ofText` and compare constructors:
`unstated` is the empty text, any other text not listed is `other`, kept as given, and meets no constructor, exactly as it
met no literal before. A consumption line whose `sub` is not declared is named in `"assumedInputs"` (`subNotes`,
`GlobalModel.inputNotes`). `text` gives the text back (checked on every form).
-/
namespace BrGlobal

inductive BrSub where
  | unstated
  | «airCarrierAviation»
  | «airCarrierLiability»
  | «brasilsatDomesticLaunch»
  | «exportCredit»
  | «health»
  | «insuranceGuarantee»
  | «internationalGoodsTransport»
  | «life»
  | «reinsurance»
  | «rural»
  | «sfhMandatoryHousing»
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def BrSub.ofText : String → BrSub
  | "" => .unstated
  | "airCarrierAviation" => .«airCarrierAviation»
  | "airCarrierLiability" => .«airCarrierLiability»
  | "brasilsatDomesticLaunch" => .«brasilsatDomesticLaunch»
  | "exportCredit" => .«exportCredit»
  | "health" => .«health»
  | "insuranceGuarantee" => .«insuranceGuarantee»
  | "internationalGoodsTransport" => .«internationalGoodsTransport»
  | "life" => .«life»
  | "reinsurance" => .«reinsurance»
  | "rural" => .«rural»
  | "sfhMandatoryHousing" => .«sfhMandatoryHousing»
  | t => .other t

def BrSub.text : BrSub → String
  | .unstated => ""
  | .«airCarrierAviation» => "airCarrierAviation"
  | .«airCarrierLiability» => "airCarrierLiability"
  | .«brasilsatDomesticLaunch» => "brasilsatDomesticLaunch"
  | .«exportCredit» => "exportCredit"
  | .«health» => "health"
  | .«insuranceGuarantee» => "insuranceGuarantee"
  | .«internationalGoodsTransport» => "internationalGoodsTransport"
  | .«life» => "life"
  | .«reinsurance» => "reinsurance"
  | .«rural» => "rural"
  | .«sfhMandatoryHousing» => "sfhMandatoryHousing"
  | .other t => t

/-- A sub-category the model declares (not `other` text). -/
def BrSub.declared : BrSub → Bool
  | .other _ => false | _ => true

/-- The declared texts. -/
def BrSub.vocab : List String := ["airCarrierAviation", "airCarrierLiability", "brasilsatDomesticLaunch", "exportCredit", "health", "insuranceGuarantee", "internationalGoodsTransport", "life", "reinsurance", "rural", "sfhMandatoryHousing"]

/-- L057 (reviewer D20): every consumption line whose `sub` the model does not declare, named in `"assumedInputs"`. -/
def subNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.subNotesOf "BrSub (the sub-categories this model's rules and tables name)"
    (fun t => (BrSub.ofText t).declared) g

-- provenance: regression (the reader on every declared form and on other text: round trip, distinct constructors)
#guard BrSub.vocab.all (fun t => (BrSub.ofText t).text == t && (BrSub.ofText t).declared)
  && (BrSub.vocab.map BrSub.ofText).eraseDups.length == BrSub.vocab.length
  && BrSub.ofText "" == .unstated && BrSub.ofText "zz-not-a-sub-D20" == .other "zz-not-a-sub-D20"
  && !(BrSub.ofText "zz-not-a-sub-D20").declared

end BrGlobal
