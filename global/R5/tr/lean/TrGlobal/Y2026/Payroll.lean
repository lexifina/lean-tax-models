import TrGlobal.Payroll

/-! # Türkiye 2026: work-permit fee (3000)

Harçlar Kanunu 492 tariff (6) IV-1: TL 10.571,60 (2025, Seri No: 96) -> TL 12.574,90 a year per foreign worker from
1.1.2026 (HKGT Seri No: 98; revaluation +18,95 %, CK 10783). Same model as 2025 (`company.expatWorkers`). -/

namespace TrGlobal.Y2026
open TaxKernel TaxKernel.Global TrGlobal

/-- tariff (6) IV-1, 2026 (Seri No: 98), in kuruş -/
def permitKurus26 : Int := 1257490

def permitFee26 (n : Int) : Int := (n * permitKurus26 + 50) / 100

def payroll26 : Family :=
  { TrGlobal.payroll with
    run := fun _ g _ =>
      if g.entity == .company && 0 ≤ trCoInt g "expatWorkers" then
        [charge .payroll "çalışma izni harcı (yabancı çalışan başına, yıllık)" (trCoInt g "expatWorkers") pos permitFee26
          (statute := "Harçlar Kanunu 492 tariff (6) IV-1 (Law 6735 art. 27), TL 12.574,90 a year per foreign worker for 2026 (Harçlar Kanunu Genel Tebliği Seri No: 98 tariff (6) IV-1; CK 10783 revaluation +18,95 %; RESEARCH_ERRATA)")]
      else [] }

def payrollUnsupported26 (g : CanonGlobal) : List String :=
  if g.entity == .company && trCoInt g "expatWorkers" < 0 then
    ["3000 work-permit fee (TL 12.574,90 a year per foreign worker in 2026): company.expatWorkers not given (incomplete)"]
  else []

-- one and ten foreign workers in 2026, and the same through the 2025 fee
#guard permitFee26 1 == 12575
#guard permitFee26 10 == 125749
#guard TrGlobal.permitFee 1 == 10572
#guard TrGlobal.permitFee 10 == 105716

end TrGlobal.Y2026
