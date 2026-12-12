import WsGlobal.RentRecords
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace WsGlobal.WageRecords
open Lean TaxKernel TaxKernel.Global

private def payDay (year : Nat) (text : String) : Option Nat := do
  let [ys, ms, ds] := text.splitOn "-" | none
  guard (ys.length == 4 && ms.length == 2 && ds.length == 2)
  let actualYear ← ys.toNat?
  let month ← ms.toNat?
  let day ← ds.toNat?
  let leap := year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)
  let lengths : List Nat := [31, if leap then 29 else 28, 31,30,31,30,31,31,30,31,30,31]
  guard (actualYear == year && month > 0 && day > 0)
  let length ← lengths[month - 1]?
  guard (day ≤ length)
  let prev := year - 1
  return 365 * prev + prev / 4 - prev / 100 + prev / 400 + (lengths.take (month - 1)).sum + day - 1

private structure Receipt where
  owner : Option Nat
  day : Option Nat
  inReturnYear : Bool
  gross : Int

private def receipts (g : CanonGlobal) : List Receipt :=
  if g.entity != .household then [] else
  let raw := TaxKernel.K.«incomes».arr g.raw
  g.incomes.zipIdx.filterMap fun (income, index) =>
    if income.kind != .wages || income.foreign || income.amount == 0 then none else
    let facts := raw[index]?.getD Json.null
    let owner := match facts.getObjVal? TaxKernel.K.«person».name with
      | .error _ => some 0
      | .ok value => value.getNat?.toOption
    let day := payDay g.year (TaxKernel.K.«date».str facts)
    let dateValue := (facts.getObjVal? TaxKernel.K.«date».name).toOption
    let yearValue := (facts.getObjVal? TaxKernel.K.«year».name).toOption
    some {owner := owner.filter (· < min 2 g.household.adults.length),
          day := day, gross := income.amount,
          inReturnYear := (day.isSome || dateValue.isNone || dateValue == some (Json.str "")) &&
            (yearValue.isNone || (yearValue.bind (·.getNat?.toOption)) == some g.year)}

private def periodTax (offset : Nat) (dated : List (Nat × Int)) : Int :=
  let buckets := dated.foldl (init := ([] : List (Nat × Int))) fun groups (day, amount) =>
    let period := (day + offset) / 14
    (period, amount + (groups.lookup period).getD 0) :: groups.filter (·.1 != period)
  (buckets.map fun item => WsTax.fortnightTaxCents (item.2 * 100)).sum

private def resolvedPeriods (year : Nat) (dated : List (Nat × Int)) : Int × Int := Id.run do
  let some startDay := payDay year s!"{year}-01-01" | return (0, 0)
  let some endDay := payDay year s!"{year}-12-31" | return (0, 0)
  let ordered := dated.mergeSort (fun left right => left.1 ≤ right.1)
  let groups := ordered.foldl (init := ([] : List (List (Nat × Int)))) fun groups entry =>
    match groups with
    | (prev :: rest) :: others =>
      if entry.1 / 7 ≤ prev.1 / 7 + 1 then (entry :: prev :: rest) :: others
      else [entry] :: groups
    | _ => [entry] :: groups
  let mut gross := 0
  let mut cents := 0
  for group in groups do
    if group.all (fun entry =>
        let week := entry.1 / 7
        startDay ≤ (week - 1) * 7 && (week + 2) * 7 - 1 ≤ endDay) then
      let amount := periodTax 0 group
      if amount == periodTax 7 group then
        gross := gross + (group.map Prod.snd).sum
        cents := cents + amount
  return (gross, cents)

private structure Assessment where
  charges : List Charge := []
  notice : List String := []

private def assessment (g : CanonGlobal) : Assessment := Id.run do
  let items := receipts g
  if items.isEmpty then return {}
  let mut charges := []
  let mut notice := ["2100 Employee contribution bases and recovery on additional wage records are not assessed (grade C)"]
  if items.any (·.owner.isNone) then
    return {notice := "1100 Wage records do not identify a modelled employee (grade C)" :: notice}
  let nested := (g.raw.getObjVal? TaxKernel.K.«household».name).toOption.getD Json.null
  let years := [g.raw, nested].filterMap fun field => (field.getObjVal? TaxKernel.K.«year».name).toOption
  let consistentYear := years.all (fun field => field.getNat?.toOption == some g.year)
  let statedYear := !years.isEmpty && consistentYear
  for (adult, owner) in g.household.adults.zipIdx do
    let records := items.filter (·.owner == some owner)
    if !records.isEmpty then
      let dated := records.filterMap fun record => record.day.map (·, record.gross)
      let first := periodTax 0 dated
      let second := periodTax 7 dated
      let complete := adult.wages == 0 && records.all (·.gross >= 0) && dated.length == records.length
      if !complete || first != second then
        notice := s!"1100 Additional salary tax for adult {owner + 1} needs a complete dated payroll and a determinate fortnight (grade C)" :: notice
      if complete && first != second && consistentYear && records.all (·.inReturnYear) then
        let (base, cents) := resolvedPeriods g.year dated
        if cents > 0 then
          charges := flatCharge .pit "Salary and wage tax on resolved receipt groups" (cents / 100) s!"adult {owner + 1}"
            (statute := "Income Tax Act 2012 ss 59-61, Schedule 1(7)") (base := base) :: charges
      let rent := g.household.rentalIncome + ((g.incomes.filter (·.kind == .rent)).map (·.amount)).sum - RentRecords.unmatchedRent g
      let shares := RentRecords.shares? g
      let knownOther := adult.pension == 0 && (businessAssessmentNotes g).isEmpty &&
        g.household.rentalIncome >= 0 && (g.household.adults.length == 1 || rent == 0 || shares.isSome) &&
        g.incomes.all (fun item => item.amount == 0 || (!item.foreign &&
          (item.kind == .wages || (item.kind == .rent && item.amount > 0))))
      let annualKnown := statedYear && adult.wages >= 0 && knownOther &&
        records.all (fun record => record.gross > 0 && record.inReturnYear)
      if (complete && (first == second || knownOther)) || annualKnown then
        let gross := (records.map (·.gross)).sum
        let event := s!"adult {owner + 1}"
        if complete && first == second then
          charges := flatCharge .pit "Salary and wage tax on dated receipts" (first / 100) event
            (statute := "Income Tax Act 2012 ss 59-61, Schedule 1(7)") (base := gross) :: charges
        let allocated := if g.household.adults.length == 1 then rent else
          shares.elim 0 fun amounts => if owner == 0 then amounts.1 else amounts.2
        let taxable := pos (adult.selfEmployment + allocated)
        if g.household.adults.length != 1 && rent != 0 && shares.isNone then
          notice := s!"1100 Annual rate adjustment for rental income and dated wages of adult {owner + 1} not computed (grade C)" :: notice
        else if taxable > 0 then
          let annual := WsTax.sched.tax Rule.unitDown
          let salary := adult.wages + gross
          let booked := annual (taxable + adult.wages) - annual adult.wages
          let adjustment := annual (taxable + salary) - annual salary - booked
          if adjustment != 0 then
            charges := flatCharge .pit "Annual rate adjustment on other taxable income" adjustment event
              (statute := "Income Tax Act 2012 ss 9(6)-(7), 60(a), Schedule 1(1)") (base := taxable) :: charges
        if g.incomes.any (fun item => item.person == owner && item.amount != 0 &&
            [.selfEmployment, .services, .royalty, .other].contains item.kind) then
          notice := s!"1100 Annual rate adjustment on additional unclassified taxable income for adult {owner + 1} not computed (grade C)" :: notice
  return {charges := charges.reverse, notice := notice.reverse}

def family : Family :=
  {name := "1100 dated wage receipts", covers := [.pit], run := fun _ g _ => (assessment g).charges}

def unsupported (g : CanonGlobal) : List String := (assessment g).notice

end WsGlobal.WageRecords
