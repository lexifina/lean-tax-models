import CzGlobal.EmployerMonthly

namespace CzGlobal.EmployerDuty
open Lean TaxKernel TaxKernel.Global

private def minutes (record : Json) (key : String) : Except String Nat := do
  (← record.getObjVal? key).getNat?

/-- `soleInsuredEmployeeABNoRelief`: one domestic employer and its sole §3(3) insured employee,
    final monthly bases before the annual ceiling, exclusively §5a(1)(a) and (b) work, no other employment, discounts or
    category (c). Minutes are actual time in those legal classes, not a job title. In 2026
    `mandatoryProductDuty` is the established obligation for that month under 324/2025 §§2–4. -/
private def premium (year : Nat) (input : CanonGlobal) (profile : Json) : Except String Int := do
  unless input.entity == .household && input.household.adults.length == 1 &&
      !EmployerMonthly.requested input &&
      !(input.household.str? "czEmployerClaimMode" == some "full") &&
      !["czEmployerForeignInsurance", "czEmployerExemptEmployment", "czEmployerMultipleEmployment",
        "czEmployerDisabilitySheltered", "czEmployerOtherPensionBase"].any (fun key => (input.household.bool? key).getD false) &&
      (← (← profile.getObjVal? "scope").getStr?) == "soleInsuredEmployeeABNoRelief" do
    throw "requires the sole insured employee, classes (a)/(b) only, no relief or conflicting ordinary profile"
  let worker := input.household.adults.head!
  let months ← (← profile.getObjVal? "months").getArr?
  unless months.size == 12 && worker.wages > 0 do
    throw "requires twelve final monthly bases and positive annual wages"
  let mut previous : Nat × Nat := (0, 0)
  if (profile.getObjVal? "precedingOrdinaryMinutes").isOk || (profile.getObjVal? "precedingCategoryBMinutes").isOk then
    previous := (← minutes profile "precedingOrdinaryMinutes", ← minutes profile "precedingCategoryBMinutes")
  let mut totalBase := 0
  let mut totalDue := 0
  for month in months do
    let base : Int := Int.ofNat (← (← month.getObjVal? "base").getNat?)
    let ordinary ← minutes month "ordinaryMinutes"
    let special ← minutes month "categoryBMinutes"
    let duty ← match month.getObjVal? "mandatoryProductDuty" with
      | .ok value => value.getBool?
      | .error _ => if year == 2026 then throw "missing 2026 monthly product-duty status" else pure false
    if duty && (year != 2026 || ordinary + special == 0) then throw "inconsistent monthly product duty"
    let (ordMinutes, specialMinutes) := if ordinary + special == 0 then previous else (ordinary, special)
    previous := (ordinary, special)
    -- §15a(1),(2)(a),(4): “Do vyměřovacího základu zaměstnavatele se nezahrnuje částka, která přesahuje maximální vyměřovací základ”.
    let assessed := min base (max 0 (48 * EmployerMonthly.average year - totalBase))
    if assessed > 0 && ordMinutes + specialMinutes == 0 then throw "missing preceding worked-time allocation (§5a(2))"
    -- §5a(2): ordinary base rounds down; category (b) rounds up. §5a(3) takes priority for that month.
    let ordinaryBase := if duty || assessed == 0 then assessed else assessed * ordMinutes / (ordMinutes + specialMinutes : Nat)
    let specialBase := assessed - ordinaryBase
    -- §7(1)(a),(b)3–4: “24,8 %”, “v roce 2025 28,8 %”, “počínaje rokem 2026 29,8 %”.
    let ordinaryPart := 248 * ordinaryBase
    let specialPart := (if year == 2025 then 288 else 298) * specialBase
    let due := ceilDiv (ordinaryPart + specialPart) 1000
    unless due == ceilDiv ordinaryPart 1000 + ceilDiv specialPart 1000 do
      throw "mixed monthly premium: rounding by class versus total not established (§7(3))"
    totalDue := totalDue + due
    totalBase := totalBase + base
  unless totalBase == worker.wages do throw "sum of final monthly bases must match the declared assessed wages"
  return totalDue

private def profile? (input : CanonGlobal) : Option Json :=
  (input.household.raw.getObjVal? "czEmployerABMonths").toOption

private def employerSocial (item : Charge) : Bool :=
  item.oecd == .sscEmployer && item.tax == Social.c0.name

private def wrap (model : GlobalModel) : GlobalModel :=
  if model.year != "2025" && model.year != "2026" then model else
  let year := if model.year == "2025" then 2025 else 2026
  { model with
    families := model.families.map fun family =>
      if family.name != "2200/3000 employer contributions" then family else
      { family with run := fun args input prior =>
          let charges := family.run args input prior
          match profile? input with
          | none => charges
          | some profile =>
            if input.entity == .company then charges else
            match premium year input profile with
            | .error _ => charges.filter (fun item => !employerSocial item)
            | .ok due => charges.map fun item => if !employerSocial item then item else
                charge .sscEmployer item.tax item.base (fun wage => min wage (48 * EmployerMonthly.average year)) (fun _ => due) (event := item.event)
                  (level := item.level) (bearer := .employer)
                  (statute := s!"589/1992 Sb. §§5a,6(1),7(1)(a),(b),7(3),15a; {year}; měsíční vyměřovací základy") }
    unsupported := fun args input =>
      let notices := model.unsupported args input
      match profile? input with
      | none => notices
      | some profile => match premium year input profile with
        | .error why => notices ++ ["2200 employer monthly class profile unsupported: " ++ why]
        | .ok _ => (notices.filter (· != "maximum assessment base for social insurance (48 × average wage) not applied")) ++
            (if year == 2026 then ["2200: private retirement-product payments are not public social premiums and are not computed here"] else []) }

def dated (model : DatedModel) : DatedModel :=
  { model with base := wrap model.base, years := model.years.map wrap }

end CzGlobal.EmployerDuty
