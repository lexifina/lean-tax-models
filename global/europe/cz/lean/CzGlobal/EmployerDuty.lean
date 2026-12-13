import CzGlobal.EmployerMonthly
import TaxKernel.Keys
import CzGlobal.FamilyIds

namespace CzGlobal.EmployerDuty
open Lean TaxKernel TaxKernel.Global

private def minutes (record : Json) (key : String) : Except String Nat := do
  (← record.getObjVal? key).getNat?

private structure EmployerAmounts where
  social : Int
  knownProductTotal : Int
  periods : Array Json
  productBaseKnown : Bool

/-- `soleInsuredEmployeeABNoRelief`: one domestic employer and its sole §3(3) insured employee,
    final monthly bases before the annual ceiling, exclusively §5a(1)(a) and (b) work, no other employment, discounts or
    category (c). Minutes are actual time in those legal classes, not a job title. In 2026
    `mandatoryProductDuty` is the established obligation for that month under 324/2025 §§2–4. -/
private def premium (year : Nat) (input : CanonGlobal) (profile : Json) : Except String EmployerAmounts := do
  unless input.entity == .household && input.household.adults.length == 1 &&
      !EmployerMonthly.requested input &&
      !(input.household.str? "czEmployerClaimMode" == some "full") &&
      !["czEmployerForeignInsurance", "czEmployerExemptEmployment", "czEmployerMultipleEmployment",
        "czEmployerDisabilitySheltered", "czEmployerOtherPensionBase"].any (fun key => (input.household.bool? key).getD false) &&
      (← (← profile.getObjVal? TaxKernel.K.«scope».name).getStr?) == "soleInsuredEmployeeABNoRelief" do
    throw "requires the sole insured employee, classes (a)/(b) only, no relief or conflicting ordinary profile"
  let worker := input.household.adults.head!
  let months ← (← profile.getObjVal? TaxKernel.K.«months».name).getArr?
  unless months.size == 12 && worker.wages > 0 do
    throw "requires twelve final monthly bases and positive annual wages"
  let mut previous : Nat × Nat := (0, 0)
  if (profile.getObjVal? TaxKernel.K.«precedingOrdinaryMinutes».name).isOk || (profile.getObjVal? TaxKernel.K.«precedingCategoryBMinutes».name).isOk then
    previous := (← minutes profile "precedingOrdinaryMinutes", ← minutes profile "precedingCategoryBMinutes")
  let mut totalBase := 0
  let mut totalDue := 0
  let mut knownProductTotal := 0
  let mut periods := #[]
  let mut productBaseKnown := true
  for index in [:months.size] do
    let month := months[index]!
    let base : Int := Int.ofNat (← (← month.getObjVal? TaxKernel.K.«base».name).getNat?)
    let ordinary ← minutes month "ordinaryMinutes"
    let special ← minutes month "categoryBMinutes"
    let duty ← match month.getObjVal? TaxKernel.K.«mandatoryProductDuty».name with
      | .ok value => value.getBool?
      | .error _ => if year == 2026 then throw "missing 2026 monthly product-duty status" else pure false
    if duty && (year != 2026 || ordinary + special == 0) then throw "inconsistent monthly product duty"
    let (ordMinutes, specialMinutes) := if ordinary + special == 0 then previous else (ordinary, special)
    previous := (ordinary, special)
    -- §15a(1),(2)(a),(4): “Do vyměřovacího základu zaměstnavatele se nezahrnuje částka, která přesahuje maximální vyměřovací základ”.
    let assessed := min base (max 0 (48 * EmployerMonthly.average year - totalBase))
    if duty then
      -- 324/2025 Sb. §3(1),(3),(4): “4 % z vyměřovacího základu za rozhodné období”; “na celé koruny směrem nahoru”.
      let period := index + 1
      let deadline := Json.mkObj [("month", toJson (period % 12 + 1)), ("year", toJson (year + period / 12))]
      let entry := Json.mkObj [("month", toJson period), ("dueByMonthEnd", deadline)]
      -- 324/2025 Sb. §2(h), §3(1),(3): each established calendar period has its own amount and deadline.
      if assessed == base then
        let amount := ceilDiv (4 * base) 100
        periods := periods.push (entry.setObjVal! TaxKernel.K.«amountCZK».name (toJson amount))
        knownProductTotal := knownProductTotal + amount
      else
        periods := periods.push entry
        productBaseKnown := false
    if assessed > 0 && ordMinutes + specialMinutes == 0 then throw "missing preceding worked-time allocation (§5a(2))"
    -- §5a(2): ordinary base rounds down; category (b) rounds up. §5a(3) takes priority for that month.
    let ordinaryBase := if duty || assessed == 0 then assessed else assessed * ordMinutes / (ordMinutes + specialMinutes : Nat)
    let specialBase := assessed - ordinaryBase
    -- §7(1)(a),(b)3–4: “24,8 %”, “v roce 2025 28,8 %”, “počínaje rokem 2026 29,8 %”.
    let ordinaryPart := 248 * ordinaryBase
    let specialPart := (if year == 2025 then 288 else 298) * specialBase
    -- §§7(3), 9(2): round each class premium up before summing (JMHZ 10024, 10026, 10027).
    let due := ceilDiv ordinaryPart 1000 + ceilDiv specialPart 1000
    totalDue := totalDue + due
    totalBase := totalBase + base
  unless totalBase == worker.wages do throw "sum of final monthly bases must match the declared assessed wages"
  return ⟨totalDue, knownProductTotal, periods, productBaseKnown⟩

private def profile? (input : CanonGlobal) : Option Json :=
  (input.household.raw.getObjVal? TaxKernel.K.«czEmployerABMonths».name).toOption

private def employerSocial (item : Charge) : Bool :=
  item.oecd == .sscEmployer && item.tax == Social.c0.name

private def derivedKey := "czDerivedProductPeriods"

private def productRoute (model : GlobalModel) (input : CanonGlobal) : HouseholdLine := Id.run do
  let routed := model.route input
  if let some profile := profile? input then
    if let .ok amounts := premium 2026 input profile then
      let sumKey := if amounts.productBaseKnown then "totalCZK" else "knownSubtotalCZK"
      let ledger := Json.mkObj [("statute", toJson "324/2025 Sb. §§2–4, 12"), ("periodYear", toJson (2026 : Nat)),
        (sumKey, toJson amounts.knownProductTotal), ("periods", Json.arr amounts.periods)]
      return { routed with raw := routed.raw.setObjVal! derivedKey ledger }
  if (routed.raw.getObjVal? derivedKey).isOk then
    return { routed with raw := routed.raw.setObjVal! derivedKey Json.null }
  return routed

private def wrap (model : GlobalModel) : GlobalModel :=
  if model.year != 2025 && model.year != 2026 then model else
  let year := if model.year == 2025 then 2025 else 2026
  { model with
    route := if year == 2026 then productRoute model else model.route
    pit := fun args household => Id.run do
      let output := model.pit args household
      if year == 2026 then
        if let .ok ledger := household.raw.getObjVal? derivedKey then
          if ledger != Json.null then
            if let .ok detail := output.getObjVal? TaxKernel.K.«detail».name then
              return output.setObjVal! TaxKernel.K.«detail».name (detail.setObjVal! TaxKernel.K.«czPrivateRetirementProduct».name ledger)
      return output
    families := model.families.map fun family =>
      if family.id != some CzGlobal.FamilyIds.fam22003000EmployerContributions then family else
      { family with run := fun args input prior =>
          let charges := family.run args input prior
          match profile? input with
          | none => charges
          | some profile =>
            if input.entity == .company then charges else
            match premium year input profile with
            | .error _ => charges.filter (fun item => !employerSocial item)
            | .ok amounts => charges.map fun item => if !employerSocial item then item else
                charge .sscEmployer item.tax item.base (fun wage => min wage (48 * EmployerMonthly.average year)) (fun _ => amounts.social) (event := item.event)
                  (level := item.level) (bearer := .employer)
                  (statute := s!"589/1992 Sb. §§5a,6(1),7(1)(a),(b),7(3),9(2),15a; {year}; měsíční vyměřovací základy") }
    unsupported := fun args input =>
      let notices := model.unsupported args input
      match profile? input with
      | none => notices
      | some profile => match premium year input profile with
        | .error why => notices ++ ["2200 employer monthly class profile unsupported: " ++ why]
        | .ok amounts => (notices.filter (· != "maximum assessment base for social insurance (48 × average wage) not applied")) ++
            (if !amounts.productBaseKnown then ["Private retirement-product amount unresolved for periods without amountCZK at the public insurance ceiling; no annual total"] else []) }

def dated (model : DatedModel) : DatedModel :=
  { model with base := wrap model.base, years := model.years.map wrap }

end CzGlobal.EmployerDuty
