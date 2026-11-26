import KrGlobal.Social

/-! Korea 2026 company pension: National Pension Act20903 supplementary arts1,4(1)(1),
current consolidation22096 of20October2026; EnforcementDecree35602 art5;
MOHW notices2025-24 (3February2025) and2026-31 (2February2026).
"2026년은 1만분의 475" is the employer share for2026. Notice2025-24:
"하한액 : 400천원", "상한액 : 6,370천원", "2025년도 7월분부터 2026년도 6월분까지".
Notice2026-31: "하한액 : 410천원", "상한액 : 6,590천원",
"2026년도 7월분부터 2027년도 6월분까지".
Decree5(1): "신고한 소득월액에서 천원 미만을 버린 금액".
Official source URLs/hashes and condition inventory: Y26C/LAW2026.jsonl.
Payroll is divided equally across full-year ordinarily insured employees aged18-59;
the resulting constant wages stand for declared standard monthly earnings. -/

namespace KrGlobal.Y2026.CompanyPension
open TaxKernel TaxKernel.Global

def annual (wages : Int) : Int :=
  if wages <= 0 then 0 else
  let monthly := wages / 12 / 1000 * 1000
  6 * divR .down (475 * clamp 400000 6370000 monthly) BP +
  6 * divR .down (475 * clamp 410000 6590000 monthly) BP

def charges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 || g.company.employees == 0 || g.company.payroll <= 0 then [] else
  let n : Int := Int.ofNat g.company.employees
  [flatCharge .sscEmployer "국민연금 (employer 4.75 %; 2026 monthly standard earnings)"
    (n * annual (g.company.payroll / n)) (event := "payroll") (level := .social)
    (statute := "NationalPensionAct20903 supplementary4(1)(1), effective1January2026: employer475/10000; EnforcementDecree35602 art5; MOHW2025-24 Jan-Jun2026 floor400000/ceiling6370000, MOHW2026-31 Jul-Dec2026 floor410000/ceiling6590000; equal full-year eligible employee earnings")]

def unsupported (g : CanonGlobal) : List String :=
  if g.entity == .company && g.company.payroll > 0 then
    ["Company pension2026 assumes equal constant earnings for full-year ordinarily insured employees aged18-59. Actual declared prior-year standard earnings, unequal wages, age/membership exclusions, subsidies, changed employment periods and monthly bill10-won settlement are not represented; zero headcount is not expressible. Other company social contributions remain outside this calculation."]
  else []

end KrGlobal.Y2026.CompanyPension
