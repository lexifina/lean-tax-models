import TaxKernel.Global

namespace NoGlobal.InboundPosting
open TaxKernel TaxKernel.Global Lean

def applies (year : Nat) (adult : Json) : Bool :=
  (year == 2025 || year == 2026) &&
    ["US", "CA", "KR"].contains (strField adult "noInboundPostingAgreement")

def nonTaxableWageRate : Int := 680

def wageAssessment (year : Nat) (adult : Adult) (raw : Json) : Int × Option Int :=
  if !applies year raw || adult.pension != 0 || adult.selfEmployment != 0 then (0, none)
  else if boolField raw "noInboundPostingTaxableWages" then (0, some 510)
  else
    let declared := (raw.getObjValAs? Int "noInboundPostingNonTaxableWages").toOption.getD 0
    if 0 < declared && declared == adult.wages then (declared, none)
    else if boolField raw "noInboundPostingMixedWages" && 0 < declared && declared < adult.wages then
      (declared, some 510)
    else (0, none)

end NoGlobal.InboundPosting
