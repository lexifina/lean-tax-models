import VnGlobal.Y2026.Model

/-! Household workplace facts for employee unemployment insurance.
The existing ordinary employer profile declares the same insured household wages.
Employment Law38/2013 arts57(1)(a),58(2): “Người lao động đóng bằng 1% tiền lương tháng”;
employer-set pay above “hai mươi tháng lương tối thiểu vùng” is capped there in2025.
https://congbaocdn.chinhphu.vn/CongBaoCP/VanBan/2013/11/3071/6800-1-201310031004-382013qh13pdf
SHA25624656196c6ec9d0c20558880456e5028c2f158de8cf8a1b87ea3e5ef90a7d189.
Employment Law74/2025,16June2025, art34(2): “cao nhất bằng 20 lần mức lương tối thiểu tháng theo vùng”;
art54(1): “có hiệu lực thi hành từ ngày 01 tháng 01 năm 2026”.
https://congbaocdn.chinhphu.vn/CongBaoCP/VanBan/2025/6/45562/57700-1-2025967-96874-2025-qh15.pdf
SHA25663cf9e29dc924956a1dcc6e28dab4ba9b518866241d0eaddca07f7e168761cc7.
Regional minima use the already modelled Decree74/2024 art3(1) in2025 and
Decree293/2025 arts3(1),5(1) from1January2026. The employee rates are unchanged.
This profile assumes full-year ordinary insurance and assessable wages.
Without a supplied final ceiling, it assumes employer-set pay and one final region
uniform across the household's employment. EmploymentLaw38/2013 art58(1) in2025
requires the applicable ceiling for an insured state-set-pay household. An explicit household ceiling takes priority; an explicit root ceiling is
forwarded to the household when its own ceiling is absent. Company workforce regions do not identify the
household owner's workplace. Other employment periods and pay regimes need their facts.
-/

namespace VnGlobal.UiRegion
open TaxKernel TaxKernel.Global Lean

def route (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  if g.entity == .company || !(g.year == 2025 || g.year == 2026) ||
      (c.int? "vnUiBaseCapMonthly").isSome then c else
  let cap : Option Int :=
    match explicitUiCapMonthly g with
    | some x => some x
    | none =>
      if Social.ordinaryAssessment2025 g then some (20 * Social.regionalMinimum2025 g)
      else if Y2026.ordinaryAssessment26 g then some (20 * Y2026.regionalMinimum26 g)
      else none
  match cap with
  | none => c
  | some x => { c with raw := setIfAbsent c.raw "vnUiBaseCapMonthly" x }

def model (m : GlobalModel) : GlobalModel :=
  -- EmploymentLaw38/2013 art58(2), Law74/2025 art34(2): carry the same declared
  -- regional UI ceiling into a household concept's baseline and virtual return.
  let fs := m.families.map (fun f => { f with run := (fun args g previous => f.run args { g with household := route g g.household } previous) })
  { m with route := (fun g => route g (m.route g)), families := fs }

def dated (d : DatedModel) : DatedModel :=
  { d with base := model d.base, years := d.years.map model }

def regionInput (y r : Nat) : CanonGlobal :=
  { id := "r", year := y, household := { id := "r" },
    raw := Json.mkObj [("vnEmployerRegion", toJson r)] }

-- Decree74/2024 art3(1): “Vùng IV 3.450.000” dong/month in2025; art58(2) uses20 times this.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((route (regionInput 2025 4) { id := "r" }).int? "vnUiBaseCapMonthly") == some 69000000
-- Decree293/2025 art3(1): “Vùng IV 3.700.000” dong/month in2026; Law74/2025 art34(2) uses20 times this.
#guard ((route (regionInput 2026 4) { id := "r" }).int? "vnUiBaseCapMonthly") == some 74000000
#guard ((route (regionInput 2027 4) { id := "r" }).int? "vnUiBaseCapMonthly") == none
#guard ((route { id := "r", year := 2025, entity := .company, household := { id := "r" }, raw := Json.mkObj [("vnEmployerRegion", toJson (4 : Nat))] } { id := "r" }).int? "vnUiBaseCapMonthly") == none
#guard ((route (regionInput 2025 4) { id := "r", raw := Json.mkObj [("vnUiBaseCapMonthly", toJson (50000000 : Int))] }).int? "vnUiBaseCapMonthly") == some 50000000

end VnGlobal.UiRegion
