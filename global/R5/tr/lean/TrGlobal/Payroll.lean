import TaxKernel.Global
import R5Common
import TaxKernel.Keys

/-! # Türkiye 2025: work-permit document fee (çalışma izni harcı; OECD 3000)

* Harçlar Kanunu 492, tariff (6) part IV (added by Law 4817 art. 34, in force 6/9/2003; as changed by Law 6735 art. 27,
  in force 13/8/2016): 1. fixed-term work permit and work-permit exemption certificate, up to one year (one year
  included); "extensions are charged the same amount for each year". Amount for 2025: **TL 10.571,60**, Harçlar Kanunu
  Genel Tebliği (Seri No: 96), Resmî Gazete 32768 (2. mükerrer) of 30/12/2024, annex (tariff 6, IV-1; the 2024 amounts
  raised by the revaluation rate 43,93 %, art. 3), in force 1/1/2025 (art. 4) and until the next revaluation on
  1/1/2026 (`law/tr_rg_20241230M2-10_harc_seri96.htm`, annex PDF `law/tr_rg_20241230M2-10-1_harc_seri96_ek.pdf`, page 6
  read on the image). Indefinite and independent work permits (TL 105.760,60 once) are not per-worker yearly charges.
* International Labour Force Law 6735 art. 10(1)-(2) (text from the team's git history of mevzuat.gov.tr,
  lexifina/turkey-law, act 6735): the permit is for work at a given employer's workplace, at most one year at first,
  then up to two and three years; art. 22: employers of foreigners report and pay social security.
Tariff wording: “Yabancılara verilecek çalışma izni ve çalışma izni muafiyeti belgeleri”;
“1 yıla kadar (1 yıl dâhil) (Süre uzatımları da her yıl için aynı miktarda harca tabidir.)” —
2025 amount TL 10.571,60 per fee-bearing permit year. A count of employed foreign
workers does not establish that a document was issued or extended in this year.
Only `company.workPermitFeeYearUnitsPaid` explicitly states fee-bearing fixed-term
permit years paid by this company. Indefinite/independent permits and reciprocity
exceptions are outside this count. The company payer is an input fact, not inferred
from headcount. The document fee is classified under OECD 3000 as previously decided.
-/

namespace TrGlobal
open TaxKernel TaxKernel.Global R5Common

/-- an optional integer field of the company object (-1 when absent) -/
def trCoInt (g : CanonGlobal) (k : String) : Int :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok cj => intField cj k (-1)
  | _ => -1

/-- tariff (6) IV-1, 2025 (Seri No: 96), in kuruş -/
def permitKurus : Int := 1057160

def permitFee (n : Int) : Int := (n * permitKurus + 50) / 100

def payroll : Family :=
  { name := "3000 çalışma izni harcı", covers := [.payroll],
    run := fun _ g _ =>
      if g.entity == .company && 0 ≤ trCoInt g "workPermitFeeYearUnitsPaid" then
        [charge .payroll "çalışma izni harcı (ödenen süreli izin yılı)" (trCoInt g "workPermitFeeYearUnitsPaid") pos permitFee
          (statute := "Harçlar Kanunu 492 tariff (6) IV-1 (Law 6735 art. 27), TL 10.571,60 per fee-bearing fixed-term permit year paid by the company in 2025 (Harçlar Kanunu Genel Tebliği Seri No: 96, RG 30/12/2024); Law 6735 art. 10")]
      else [] }

def payrollUnsupported (g : CanonGlobal) : List String :=
  if g.entity == .company && trCoInt g "workPermitFeeYearUnitsPaid" < 0 then
    ["3000 work-permit fee (2025: TL 10.571,60 per fee-bearing fixed-term permit year): company.workPermitFeeYearUnitsPaid not given; foreign-worker headcount alone does not establish a permit grant or extension (grade C)"]
  else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard permitFee 1 == 10572
#guard permitFee 10 == 105716

end TrGlobal
