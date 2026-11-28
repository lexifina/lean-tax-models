import DeTax.Legacy
import DeGlobal.Y2026.Pit.Years

namespace DeGlobal.PayrollMonth
open Lean DeTax

private def periodParams (year month : Int) : Option DeTax26.YP := do
  guard (1 ≤ month && month ≤ 12)
  -- SGB XI §§55,58; PBAV 2025 §1: full-year care rates from the dated tables, not the 2023 blended rate.
  if 2024 ≤ year && year ≤ 2026 then return DeTax26.ypFor year
  if year == 2022 then return if month < 10 then DeTax26.y2022a else DeTax26.y2022b
  guard (year == 2023)
  if month < 7 then
    return { DeTax26.y2023 with
      pvEmp100 := DeTax26.y2022a.pvEmp100, pvKl100 := DeTax26.y2022a.pvKl100, pvAb100 := DeTax26.y2022a.pvAb100 }
  -- PUEG Art.1, SGB XI §§55,58 from 1 July 2023: „3,4 Prozent“ shared equally; „0,6“ surcharge, „0,25“ discount.
  return { DeTax26.y2023 with pvEmp100 := 17000, pvKl100 := 6000, pvAb100 := 2500 }

private def snapshot (home facts : Json) : Option Json := do
  guard (facts.getObjValD "profile" == .str "fullMonthStandardEmployeeOutsideSaxonyAverageFund")
  let year ← (home.getObjValD "year").getInt?.toOption
  let month ← (facts.getObjValD "month").getInt?.toOption
  let params ← periodParams year month
  let .arr #[person] := home.getObjValD "adults" | none
  let age ← (person.getObjValD "age").getInt?.toOption
  let gross ← (facts.getObjValD "grossPayCents").getInt?.toOption
  guard (24 ≤ age && age ≤ 64 && ct params.minijobMonat < gross && 12 * gross ≤ ct params.bbgKV)
  let .bool parent := facts.getObjValD "careParent" | none
  let childField := facts.getObjValD "careChildrenUnder25"
  let count ← if childField == Json.null && (!parent || params.pvAb100 == 0) then some 0 else childField.getInt?.toOption
  guard (count ≥ 0 && (parent || count == 0))
  let transition := gross ≤ ct params.uebergangOG
  let oldTransition := transition && year == 2022 && month < 10
  let totalBase := if transition then transitionBaseC params.minijobMonat params.uebergangOG params.faktorF gross else gross
  -- SGB IV §20(2a); BVV §§1–2: monthly bases and branch shares rounded to cents.
  let workerBase := if transition then rndHalf (params.uebergangOG * (gross - ct params.minijobMonat))
    (params.uebergangOG - params.minijobMonat) else gross
  let share (rate : Int) := if oldTransition then transition2022Share rate gross totalBase / 12
    else bpOf100 rate workerBase
  let pension := share (100 * params.rvEmployeeBp)
  let unemployment := share (100 * params.avEmployeeBp)
  let health := share (100 * params.kvEmployeeBp) + share (50 * params.kvZusatzBp)
  let careRate := params.pvEmp100 - params.pvAb100 * min 4 (max 0 (count - 1))
  let surcharge := if parent then 0 else params.pvKl100
  -- BVV §2(1), SGB XI §§55(3),58(1): round the employee share once on ordinary wages.
  let care := if transition then share careRate + bpOf100 surcharge totalBase
    else bpOf100 (careRate + surcharge) gross
  return Json.mkObj [("available", .bool true), ("year", toJson year), ("month", toJson month),
    ("RV", eur pension), ("AV", eur unemployment), ("KV", eur health), ("PV", eur care),
    ("employeeSocial", eur (pension + unemployment + health + care))]

def attach (home facts result : Json) : Json :=
  let detail := result.getObjValD "detail"
  if !detail.getObj?.isOk then result else
  let monthly := (snapshot home facts).getD (Json.mkObj [("available", .bool false),
    ("reason", .str "Missing or unsupported 2022–2026 payroll month, employee profile, pay or care-insurance facts")])
  result.setObjVal! "detail" (detail.setObjVal! "payrollMonth" monthly)

end DeGlobal.PayrollMonth
