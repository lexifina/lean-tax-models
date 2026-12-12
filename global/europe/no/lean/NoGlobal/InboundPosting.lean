import TaxKernel.Global
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace NoGlobal.InboundPosting
open TaxKernel TaxKernel.Global Lean

def applies (year : Nat) (adult : Json) : Bool :=
  (year == 2025 || year == 2026) &&
    ["US", "CA", "KR"].contains (TaxKernel.K.«noInboundPostingAgreement».str adult)

def nonTaxableWageRate : Int := 680

def wageAssessment (year : Nat) (adult : Adult) (raw : Json) : Int × Option Int :=
  if !applies year raw || adult.pension != 0 || adult.selfEmployment != 0 then (0, none)
  else if TaxKernel.K.«noInboundPostingTaxableWages».bool raw then (0, some 510)
  else
    let declared := (raw.getObjValAs? Int "noInboundPostingNonTaxableWages").toOption.getD 0
    if 0 < declared && declared == adult.wages then (declared, none)
    else if TaxKernel.K.«noInboundPostingMixedWages».bool raw && 0 < declared && declared < adult.wages then
      (declared, some 510)
    else (0, none)

end NoGlobal.InboundPosting
