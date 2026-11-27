import TaxKernel.Global

namespace NoGlobal.InboundPosting
open TaxKernel TaxKernel.Global Lean

def applies (year : Nat) (adult : Json) : Bool :=
  (year == 2025 || year == 2026) &&
    ["US", "CA", "KR"].contains (strField adult "noInboundPostingAgreement")

def taxableWageRate (year : Nat) (adult : Adult) (raw : Json) : Option Int :=
  if applies year raw && boolField raw "noInboundPostingTaxableWages" &&
      adult.pension == 0 && adult.selfEmployment == 0 then some 510 else none

def nonTaxableWageRate : Int := 680

def nonTaxableWageBase (year : Nat) (adult : Adult) (raw : Json) : Int :=
  let declared := (raw.getObjValAs? Int "noInboundPostingNonTaxableWages").toOption.getD 0
  if applies year raw && !boolField raw "noInboundPostingTaxableWages" &&
      adult.pension == 0 && adult.selfEmployment == 0 &&
      decide (0 < declared) && adult.wages == declared then declared else 0

end NoGlobal.InboundPosting
