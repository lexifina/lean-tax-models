import KrGlobal.Consumption
import KrGlobal.Capital
import KrGlobal.Social

/-!
# Korea 2026: 5111 부가가치세 and 5200 자동차세; 2200 건강보험 and 장기요양보험 (employer)

Sources: (law.go.kr versions in force 2026-01-02 / 2026-07-01).
* **부가가치세법 제30조** (10 %): no amendment after 2025. **지방세법 제127조** (자동차세): last amended 2011. Unchanged.
  담배소비세 (제52조 ① 1,007원 / 20 cigarettes) and its 지방교육세 (제151조): unchanged in the version in force 2026-11-22
  (A; the 2025-12-31 change taxes nicotine from non-leaf sources, not modelled): charged as in
  2025.
* **국민건강보험법 시행령 제44조 ①** (amended 2025-12-23): 7.19 %, half each (3.595 %); **노인장기요양보험법 시행령 제4조**:
  0.9448 % of pay, half each (0.4724 %), from 2026-01-01.
* Not read for 2026 (incomplete, noted): 고용보험 (not in the research entry), 국민연금 (4.75 % from 2026-01-01 read, but the
  기준소득월액 상한 from July 2026 was not), 증권거래세 (KOSPI 0.05 % and KOSDAQ 0.20 % read, but the model has no market
  input and the 농어촌특별세 rate was not re-read).
-/

namespace KrGlobal.Y2026.Other
open TaxKernel TaxKernel.Global KrGlobal.Consumption

def vatStatute26 : String := vatStatute ++ "; 2026: no amendment (version in force 2026-01-02)"

def tobaccoEvidence26 : String :=
  "; 2026: unchanged (지방세법 제52조 ①, 제151조 in the version in force 2026-11-22)"

def consumption : Family :=
  { name := "5111 부가가치세, 5121 담배소비세·지방교육세", covers := [.vat, .excise, .useOfGoods],
    run := fun _ g _ =>
      (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute26])
      ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat.businessCharge g.company vatStatute26] else [])
      ++ (tobacco g.consumption).map (fun ch => { ch with statute := ch.statute ++ tobaccoEvidence26 })
      ++ vehicleTaxCharges krVehicleTaxes g }

-- Y2026: 건강보험 employer 3.595 % (시행령 제44조 ①, 7.19 %), 장기요양 employer 0.4724 % of pay (시행령 제4조, 0.9448 %)
def health (w : Int) : Int := divR .down (3595 * w) 100000
def ltc (w : Int) : Int := divR .down (4724 * w) 1000000

def social : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "건강보험 (employer 3.595 %)" a.wages pos health (event := s!"adult {k + 1}") (level := .social)
          (bearer := .employer) (statute := "국민건강보험법 art. 73; 시행령 제44조 ① as amended 2025-12-23 (7.19 %, half each)"))
      ++ ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "장기요양보험 (employer 0.4724 %)" a.wages pos ltc (event := s!"adult {k + 1}") (level := .social)
          (bearer := .employer) (statute := "노인장기요양보험법 art. 9; 시행령 제4조 (0.9448 % of pay from 2026-01-01, half each)")) }

def families : List Family := [consumption]
def socialFamilies : List Family := [social]

def unsupported (args : List String) (g : CanonGlobal) : List String :=
  ((KrGlobal.Consumption.unsupported args g).filter fun s => !s.startsWith "담배")
  ++ (if g.entity != .company && g.household.adults.any (·.wages > 0) then
        ["2200 고용보험 (employer) and 국민연금 (employer): 2026 not modelled (incomplete): the 2026 employment-insurance rates and the pension 기준소득월액 상한 from July 2026 were not read"] else [])

-- 50 m won: 건강보험 1 797 500 (2025 3.545 %: 1 772 500); 장기요양 236 200 (2025 0.4591 %: 229 550)
#guard health 50000000 == 1797500
#guard ltc 50000000 == 236200
#guard divR .down (3545 * 50000000) 100000 == 1772500

-- tobacco as in 2025: 1,007 won per 20 cigarettes + 43.99 % of it
#guard (tobacco [{ good := .cigarettes, amount := 4500, quantity := 20000 }]).map (·.due) == [1007, 442]
end KrGlobal.Y2026.Other
