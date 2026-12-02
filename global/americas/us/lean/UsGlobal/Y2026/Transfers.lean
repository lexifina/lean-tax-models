import UsGlobal.Transfers
import TaxKernel.Global2

/-!
# United States 2026: 4400 documentary transfer taxes

* **LA County documentary transfer tax**, Cal. R&TC § 11911 (a) ($0.55 per $500): not amended 2025-01-01..2026-11-22
  (united-states-california-law, chaptered statutes to Stats. 2026 ch. 1036; repodiff touches of rtc 11911, 11912:
  none). Charged as in 2025.
* **City of Los Angeles real property transfer tax and Measure ULA** (LAMC Art. 1.9): base $2.25 per $500 and ULA rates
  4 % / 5.5 % unchanged; the ULA thresholds are indexed every 1 July: $5,300,000 / $10,600,000 for FY 2025-26 and
  $5,400,000 / $10,900,000 for transactions closing after 30 June 2026 (LA Office of Finance, Measure ULA FAQ, read
  2026-11-22). By the event date.
-/

namespace UsGlobal.Y2026.Transfers
open TaxKernel TaxKernel.Global AmerCommon UsGlobal UsGlobal.Transfers

/-- Measure ULA on the whole consideration: 4 % above `lo`, 5.5 % from `hi`. -/
def ula26 (lo hi p : Int) : Int := if p ≥ hi then divR .down (550 * p) BP else if p > lo then divR .down (400 * p) BP else 0

def dttWith (lo hi : Int) (ulaStatute : String) : Family :=
  { name := "4400 documentary transfer taxes (LA County, City of LA, Measure ULA)", covers := [.transactions],
    run := fun _ g _ =>
      (g.purchases.zipIdx.filter fun (p, _) => p.kind.isRealEstate && ((p.region == "" && !UsGlobal.Transfers.otherState g) || p.region == "CA-LA")).flatMap fun (p, i) =>
        [charge .transactions "Documentary transfer tax (LA County)" p.price id countyDtt (event := s!"purchase {i + 1}") (level := .local)
           (statute := "Cal. R&TC § 11911 (a): $0.55 per $500 or fractional part; 2026: not amended (united-states-california-law to Stats. 2026 ch. 1036)"),
         charge .transactions "Real property transfer tax (City of LA, base)" p.price id cityBase (event := s!"purchase {i + 1}") (level := .local)
           (statute := "LAMC21.9.2(a): City of Los Angeles municipal base tax,$2.25 per $500 or fractional part only when value excluding remaining liens exceeds $100;ordinary no-remaining-lien sale scope,wholeUSD component floor display; 2026: unchanged (Measure ULA FAQ read 2026-11-22)"),
         charge .transactions "Measure ULA (City of LA)" p.price id (ula26 lo hi) (event := s!"purchase {i + 1}") (level := .local)
           (statute := ulaStatute)] }

def dttF : Family :=
  Family.dated "4400 documentary transfer taxes (LA County, City of LA, Measure ULA)" [.transactions]
    (versions [("2026-01-01", dttWith 5300000 10600000 "LAMC Art. 1.9 Measure ULA (Office of Finance FAQ): 4 % over $5,300,000, 5.5 % from $10,600,000 (FY 2025-26, to 30 June 2026)"),
               ("2026-07-01", dttWith 5400000 10900000 "LAMC Art. 1.9 Measure ULA (Office of Finance FAQ, read 2026-11-22): 4 % over $5,400,000, 5.5 % from $10,900,000 (transactions closing after 30 June 2026)")])

def families : List Family := [dttF]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.purchases.any (fun p => p.kind.isRealEstate && ((p.region == "" && !UsGlobal.Transfers.otherState g) || p.region == "CA-LA")) then
    ["transfer taxes: ULA thresholds by the event date ($5,300,000 / $10,600,000 to 30 June 2026, $5,400,000 / $10,900,000 from 1 July 2026); ULA exemptions (affordable-housing and nonprofit buyers) not modelled"]
   else [])
  ++ UsGlobal.Transfers.waUnsupported g

-- unchanged county rate: $0.55 per $500 or part: $1,000,000 -> 1,100; city base $2.25 per $500: 4,500
#guard countyDtt 1000000 == 1100
#guard cityBase 1000000 == 4500
-- ULA thresholds: 5,350,000 is above the FY 2025-26 threshold only; 10,700,000 is 5.5 % before 1.7.2026, 4 % after
#guard ula26 5300000 10600000 5350000 == 214000
#guard ula26 5400000 10900000 5350000 == 0
#guard ula26 5400000 10900000 5400000 == 0
#guard ula26 5400000 10900000 5400001 == 216000
#guard ula26 5300000 10600000 10700000 == 588500
#guard ula26 5400000 10900000 10700000 == 428000
#guard ula26 5400000 10900000 10900000 == 599500
-- year boundary: the 2025 definition is the FY 2025-26 version
#guard [5350000, 6000000, 10700000].map ula == [5350000, 6000000, 10700000].map (ula26 5300000 10600000)

end UsGlobal.Y2026.Transfers
