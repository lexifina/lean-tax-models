import LrTax.Basic
import LrGlobal.Pensions
import LrGlobal.Dividends
import TaxKernel.Global2.Vehicle
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace LrGlobal.InvestmentGains
open Lean TaxKernel TaxKernel.Global

def resident (facts : CanonGlobal) (owner : Nat) : Bool :=
  let adult := (TaxKernel.K.«adults».arr facts.household.raw)[owner]?.getD Json.null
  TaxKernel.K.«taxResident».bool facts.raw true && TaxKernel.K.«taxResident».bool facts.household.raw true &&
    TaxKernel.K.«taxResident».bool adult true

def sale (facts : CanonGlobal) (line : Json) : Except String (Nat × Int) := do
  let disposal := parseDisposal line
  if !disposal.kind.isShares then throw "asset is not a listed or unlisted investment share"
  if (line.getObjVal? TaxKernel.K.«person».name).isOk && TaxKernel.K.«person».int line (-1) < 0 ||
      disposal.person >= facts.household.adults.length then throw "seller is not a household adult"
  if !resident facts disposal.person then throw "nonresident seller"
  if TaxKernel.K.«buyerConnected».bool line || TaxKernel.K.«donatedToCharity».bool line || TaxKernel.K.«personalUse».bool line ||
      !(TaxKernel.K.«acquiredBy».str line).isEmpty && TaxKernel.K.«acquiredBy».str line != "purchase" ||
      TaxKernel.K.«marketValueAtDisposal».int line > disposal.proceeds then
    throw "transfer or acquisition needs a separate valuation or basis rule"
  if disposal.proceeds <= 0 || TaxKernel.K.«cost».int line (-1) < 0 then
    throw "give positive cash proceeds and an explicit nonnegative tax cost"
  if TaxKernel.K.«costs».int line != 0 || disposal.indexBp != 10000 then
    throw "separate transaction costs or basis adjustments are not computed"
  return (disposal.person, disposal.proceeds - disposal.cost)

def inTaxYear (year : Nat) (line : Json) : Except String Bool := do
  if !(parseDisposal line).kind.isShares || !(line.getObjVal? TaxKernel.K.«date».name).isOk then return true
  let date := TaxKernel.K.«date».str line
  let [yearText, monthText, dayText] := date.splitOn "-" | throw "share sale date is unreadable"
  unless yearText.length == 4 && monthText.length == 2 && dayText.length == 2 do
    throw "share sale date is unreadable"
  let some (saleYear, _, _) := isoYmd? date | throw "share sale date is unreadable"
  return saleYear == year

def annualNet (facts : CanonGlobal) : Except String (List Int × Bool) := do
  let lines := (TaxKernel.K.«disposals».arr facts.raw).toList
  if facts.entity == .company || lines.isEmpty then return ([], false)
  if facts.household.capitalGains != 0 then throw "both aggregate capitalGains and disposal records supplied"
  let dated ← lines.mapM fun line => do return (line, ← inTaxYear facts.year line)
  let sales ← (dated.filterMap fun (line, inYear) => if inYear then some line else none).mapM (sale facts)
  let gains := facts.household.adults.zipIdx.map fun (_, owner) =>
    isum (sales.filterMap fun (seller, gain) => if seller == owner then some gain else none)
  return (gains, dated.any fun (_, inYear) => !inYear)

def wrap (model : GlobalModel) : GlobalModel :=
  { model with
    route := fun facts =>
      let household := model.route facts
      let gains := ((annualNet facts).toOption.getD ([], false)).1.map pos
      let pensions := Pensions.taxable facts (resident facts)
      let dividends := Dividends.taxable facts (resident facts)
      if gains.any (· ≠ 0) || pensions.any (· ≠ 0) || dividends.any (· ≠ 0) then
        { household with raw := Json.arr #[household.raw, toJson gains, toJson pensions, toJson dividends] }
      else household
    pit := fun args household =>
      match household.raw with
      | .arr pack =>
        match (fromJson? (α := List Int) (pack[1]?.getD Json.null)),
            (fromJson? (α := List Int) (pack[2]?.getD Json.null)),
            (fromJson? (α := List Int) (pack[3]?.getD Json.null)) with
        | .ok gains, .ok pensions, .ok dividends =>
          (LrTax.outWithAnnualIncome { household with raw := pack[0]?.getD Json.null } gains pensions dividends).toJson
        | _, _, _ => model.pit args household
      | _ => model.pit args household
    unsupported := fun args facts => model.unsupported args facts ++
      (match annualNet facts with
      | .error reason => ["1100 Investment disposals: not computed: " ++ reason]
      | .ok (gains, outsideYear) =>
        (if outsideYear then ["1100 Investment disposals: dated share sales outside the tax year not included"] else []) ++
        (if gains.any (· < 0) then ["1100 Unused investment losses: carryforward not computed"] else [])) ++
      Pensions.notes facts (resident facts) ++ Dividends.notes facts (resident facts) }

def dated (model : DatedModel) : DatedModel :=
  { base := wrap model.base, years := model.years.map wrap }

end LrGlobal.InvestmentGains
