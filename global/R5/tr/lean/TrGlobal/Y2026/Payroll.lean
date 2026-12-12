import TrGlobal.Payroll

/-! # Türkiye 2026: work-permit fee (3000; builder 6, errata reviewer H4, grade A)

Harçlar Kanunu 492 tariff (6) IV-1: “Yabancılara verilecek çalışma izni ve çalışma izni muafiyeti belgeleri”;
“1 yıla kadar (1 yıl dâhil) (Süre uzatımları da her yıl için aynı miktarda harca tabidir.)” —
TL 12.574,90 per fee-bearing fixed-term permit year from 1.1.2026 (HKGT Seri No: 98, tariff (6) IV-1).
`company.workPermitFeeYearUnitsPaid` states the paid document years; employee headcount does not establish this event. -/

namespace TrGlobal.Y2026
open TaxKernel TaxKernel.Global TrGlobal

/-- tariff (6) IV-1, 2026 (Seri No: 98), in kuruş -/
def permitKurus26 : Int := 1257490

def permitFee26 (n : Int) : Int := (n * permitKurus26 + 50) / 100

def payroll26 : Family :=
  { TrGlobal.payroll with
    run := fun _ g _ =>
      if g.entity == .company && 0 ≤ trCoInt g "workPermitFeeYearUnitsPaid" then
        [charge .payroll "çalışma izni harcı (ödenen süreli izin yılı)" (trCoInt g "workPermitFeeYearUnitsPaid") pos permitFee26
          (statute := "Harçlar Kanunu 492 tariff (6) IV-1 (Law 6735 art. 27), TL 12.574,90 per fee-bearing fixed-term permit year paid by the company in 2026 (Harçlar Kanunu Genel Tebliği Seri No: 98 tariff (6) IV-1; CK 10783 revaluation +18,95 %; RESEARCH_ERRATA reviewer H4, A)")]
      else [] }

def payrollUnsupported26 (g : CanonGlobal) : List String :=
  if g.entity == .company && trCoInt g "workPermitFeeYearUnitsPaid" < 0 then
    ["3000 work-permit fee (2026: TL 12.574,90 per fee-bearing fixed-term permit year): company.workPermitFeeYearUnitsPaid not given; foreign-worker headcount alone does not establish a permit grant or extension (grade C)"]
  else []

-- one and ten fee-bearing permit-year units in 2026 and under the 2025 amount
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard permitFee26 1 == 12575
#guard permitFee26 10 == 125749
#guard TrGlobal.permitFee 1 == 10572
#guard TrGlobal.permitFee 10 == 105716

end TrGlobal.Y2026
