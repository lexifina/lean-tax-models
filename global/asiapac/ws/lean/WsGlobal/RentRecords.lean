import WsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace WsGlobal.RentRecords
open Lean TaxKernel TaxKernel.Global

def unmatchedRent (g : CanonGlobal) : Int :=
  if g.entity != .household || g.household.adults.length != 1 then 0 else
  let raw := TaxKernel.K.«incomes».arr g.raw
  (g.incomes.zipIdx.filterMap fun (income, index) => do
    guard (income.kind == .rent && !income.foreign && income.amount > 0)
    let record ← raw[index]?
    let recipient ← (record.getObjVal? TaxKernel.K.«person».name).toOption
    guard (recipient.getNat?.toOption != some 0)
    return income.amount).sum

def shares? (g : CanonGlobal) : Option (Int × Int) := do
  guard (g.entity == .household && g.household.adults.length == 2 && g.household.rentalIncome == 0)
  guard (!(TaxKernel.K.«adults».arr g.household.raw).any fun adult =>
    (adult.getObjVal? TaxKernel.K.«taxResident».name).toOption == some (Json.bool false))
  let raw := TaxKernel.K.«incomes».arr g.raw
  let mut first := 0
  let mut second := 0
  for (income, index) in g.incomes.zipIdx do
    if income.kind == .rent && income.amount != 0 then
      guard (!income.foreign && income.amount > 0)
      let record ← raw[index]?
      let owner ← (record.getObjVal? TaxKernel.K.«person».name).toOption >>= (·.getNat?.toOption)
      match owner with
      | 0 => first := first + income.amount
      | 1 => second := second + income.amount
      | _ => failure
  guard (first + second > 0)
  return (first, second)

private def charges (g : CanonGlobal) (booked : List Charge) : List Charge := Id.run do
  let unmatched := unmatchedRent g
  if unmatched > 0 then
    let [adult] := g.household.adults | return []
    let rent := g.household.rentalIncome + ((g.incomes.filter (·.kind == .rent)).map (·.amount)).sum
    let previous := WsTax.person adult rent
    if !(booked.any fun item => item.oecd == .pit && item.isId legacyIncomeTaxId && item.due == previous.wageTax + previous.otherTax) then return []
    let difference := (WsTax.person adult (rent - unmatched)).otherTax - previous.otherTax
    if difference == 0 then return []
    return [flatCharge .pit "Rental income attributable to the stated adult" difference
      (statute := "Income Tax Act 2012 ss 9(6), 16(1)(a), 41, 47; Schedule 1(1)")]
  let some (first, second) := shares? g | return []
  let [owner, other] := g.household.adults | return []
  let total := first + second
  let legacy := WsTax.persons { g.household with rentalIncome := total }
  let previous := (legacy.map fun person => person.wageTax + person.otherTax).sum
  if !(booked.any fun item => item.oecd == .pit && item.isId legacyIncomeTaxId && item.due == previous) then return []
  let assessed := (WsTax.person owner first).otherTax + (WsTax.person other second).otherTax
  let difference := assessed - (legacy.map (·.otherTax)).sum
  if difference == 0 then return []
  return [flatCharge .pit "Rental income allocation to identified recipients" difference
    (statute := "Income Tax Act 2012 ss 9(6)-(7), 16(1)(a), 41; Schedule 1(1)") (base := total)]

def family : Family :=
  {name := "1100 rental income allocation", covers := [.pit], run := fun _ g booked => charges g booked}

end WsGlobal.RentRecords
