import PwTax.Legacy
import TaxKernel.Global
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace PwGlobal
open TaxKernel TaxKernel.Global Lean

private def matchingAmount (value : Json) (fallback : Int) : JsonNumber :=
  match value with
  | .num amount => if numToInt amount == fallback then amount else .fromInt fallback
  | _ => .fromInt fallback

private def addAmounts (left right : JsonNumber) : JsonNumber :=
  let scale := max left.exponent right.exponent
  ⟨left.mantissa * (10 : Int) ^ (scale - left.exponent) +
    right.mantissa * (10 : Int) ^ (scale - right.exponent), scale⟩

private def routeWages (g : CanonGlobal) : HouseholdLine :=
  let household := g.household
  let rawIncomes := TaxKernel.K.«incomes».arr g.raw
  let additions := g.incomes.zipIdx.filterMap fun (income, index) =>
    if income.kind == .wages && !income.foreign && income.person < household.adults.length then
      let item := (rawIncomes[index]?).getD .null
      let amount := matchingAmount (item.getObjValD TaxKernel.K.«amount».name) income.amount
      if amount.mantissa > 0 then some (income.person, amount) else none
    else none
  if g.entity == .company || additions.isEmpty then household
  else
    let rawAdults := TaxKernel.K.«adults».arr household.raw
    let routed := household.adults.zipIdx.map fun (adult, index) =>
      let record := (rawAdults[index]?).getD .null
      let extra := additions.filterMap fun (person, amount) => if person == index then some amount else none
      if extra.isEmpty then (adult, record)
      else
        let amount := extra.foldl addAmounts (matchingAmount (record.getObjValD TaxKernel.K.«wages».name) adult.wages)
        ({ adult with wages := numToInt amount }, record.mergeObj (Json.mkObj [("wages", .num amount)]))
    { household with
      adults := routed.map Prod.fst
      raw := household.raw.mergeObj (Json.mkObj [("adults", .arr (routed.map Prod.snd).toArray)]) }

/-- 40 PNC §§ 1002(gg), 1101: include additional remuneration for "personal services in the Republic"
    in "all wages and salaries received by every employee". A plain 1.x household still passes unchanged. -/
def base : GlobalModel := { GlobalModel.ofCountry PwTax.country with route := routeWages }

/-- The 1.x income tax (income tax + surtaxes + local income tax) of a household: for stacking (`stackedTax`). -/
def pitOf (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (base.pit args c)

end PwGlobal
