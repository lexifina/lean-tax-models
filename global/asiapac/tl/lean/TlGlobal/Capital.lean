import TaxKernel.Global2.Records
import TlGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Timor-Leste: rent withholding and ordinary itemised interest (1100)
Lei 8/2008 (`jr2008_no26.txt`) art. 55: payments of rent for land or buildings, "à taxa de 10%" of the gross, final.
-/

namespace TlGlobal.Capital
open TaxKernel TaxKernel.Global

def otherUnpricedIncome (income : Income) : Bool :=
  if income.kind == .interest then
    income.withheld != 0 || (income.amount != 0 && (income.foreign || decide (income.amount < 0)))
  else income.amount != 0 &&
    ([.selfEmployment, .pension, .royalty, .services, .other].contains income.kind ||
      (income.kind == .rent && income.foreign))

def interestSupported (g : CanonGlobal) (income : Income) : Bool :=
  !income.foreign && income.withheld == 0 && decide (0 < income.amount) &&
    TlTax.ordinaryInterestSupported g.household income.person && g.household.capitalGains == 0 &&
    (g.household.adults[income.person]?).any (fun adult =>
      decide (0 ≤ adult.selfEmployment) && adult.pension == 0) &&
    !(g.incomes.any fun other => other.person == income.person && otherUnpricedIncome other) &&
    !(g.disposals.any fun sale => sale.person == income.person &&
      (sale.proceeds != 0 || sale.cost != 0 || sale.costs != 0))

def interestCharges (g : CanonGlobal) : List Charge :=
  let items := g.incomes.filter fun income => income.kind == .interest && interestSupported g income
  g.household.adults.zipIdx.filterMap fun (adult, index) =>
    let amount := sumInts ((items.filter fun income => income.person == index).map (·.amount))
    if amount == 0 then none else
      let base := TlTax.nonWageIncome g.household index adult
      let annualTax := TlTax.incomeSched.tax Rule.unitDown
      some (charge .pit "Imposto sobre o rendimento (juros)" amount pos
        (fun addition => annualTax (base + addition) - annualTax base)
        (event := s!"adult {index + 1}, annual interest") (statute := "Lei 8/2008 arts. 26.º, 28.º(3)(a), Anexo VI(a)"))

def prizeRule : RecordLevy :=
  { list := .gambling, oecd := .pit, tax := "Retenção na fonte sobre prémios e ganhos do jogo",
    kinds := ["lottery", "betting", "casino", "gamingMachine", "bingo", "raffle"],
    conds := [.textOr TaxKernel.K.«role» ["player"] "player", .text TaxKernel.K.«sourceCountry» ["TL"]],
    base := .field "winnings", statute := "Lei 8/2008 arts. 56.º, 61.º(1)(b)" }

/-- Lei 8/2008 art. 56.º: withholding on prizes and gambling winnings, 10 % (basis points). -/
def prizeRateBp : Int := 1000

-- provenance: statute (exchange/law/TL/consolidated.pdf, Jornal da República I-33-B 27 Aug 2019, Lei 8/2008 republished, sha256 ab1cc7e9... art. 56.º "Qualquer pessoa que efetue o pagamento de um prémio, incluindo um ganho de jogo ou prémio de lotaria ... deve reter imposto do montante ilíquido recebido, à taxa de 10%")
theorem prizeRateBp_anchor : prizeRateBp = 10 * 100 := by decide

def prizeResults (g : CanonGlobal) : List (Except String Charge) :=
  match readRecs g.raw .gambling with
  | .absent => []
  | .bad _ => [.error "gambling: unreadable prize records"]
  | .list items => items.zipIdx.filterMap fun (item, index) =>
      let event := s!"gambling {index + 1}"
      match TaxKernel.K.«winnings».readNum item with
      | .num winnings =>
        if winnings == 0 then none else
        if !(g.entity == .household && g.household.adults.length == 1 && TlTax.isTaxResident g.household 0 &&
            TaxKernel.K.«resident».bool g.raw true && TaxKernel.K.«taxResident».bool g.raw true) then
          some (.error s!"{event}: prize outside the single resident recipient calculation")
        else
          match CondRes.all [prizeRule.condsRes item (index + 1), prizeRule.dateRes g item (index + 1)] with
          | .holds =>
            let tax := charge .pit prizeRule.tax winnings pos (fun amount => divR .down (prizeRateBp * amount) BP)
              (event := event) (statute := prizeRule.statute)
            if tax.due > 0 then some (.ok tax) else none
          | .unknown why => some (.error s!"{event}: {why}")
          | .fails => some (.error s!"{event}: prize outside the domestic player calculation")
      | _ => some (.error s!"{event}: gross winnings absent or unreadable")

def prizeCharges (g : CanonGlobal) : List Charge :=
  (prizeResults g).filterMap fun result => match result with
    | .ok tax => some tax
    | .error _ => none

def prizeUnsupported (g : CanonGlobal) : List String :=
  (prizeResults g).filterMap fun result => match result with
    | .ok _ => none
    | .error why => some why

def fam0 : Family :=
  { name := "1100 capital income (final/schedular)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.incomes.zipIdx.filter fun (i, _) => i.kind == .rent && !i.foreign).map fun (i, k) =>
        charge .pit "Retenção na fonte sobre rendas (10 %)" i.amount pos (fun b => divR .down (1000 * b) BP) (event := s!"income {k + 1}") (level := .central) (statute := "Lei 8/2008 art. 55"))
      ++ interestCharges g
      ++ prizeCharges g }

def families : List Family := [fam0]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  prizeUnsupported g ++ (if g.entity == .company then
    g.disposals.zipIdx.filterMap fun (sale, index) =>
      if sale.proceeds != 0 || sale.cost != 0 || sale.costs != 0 then
        some s!"disposal {index + 1}: this record does not adjust company profit; reconcile taxable proceeds and allocated basis if not already included"
      else none
  else
    (if g.household.pensionContributions > 0 then
      ["Pension contribution deduction is not calculated: verify the contributor's amount and the fund's written approval"] else []) ++
    g.incomes.zipIdx.filterMap fun (income, index) =>
      if income.kind == .interest && (income.amount != 0 || income.withheld != 0) && !interestSupported g income then
        some s!"income {index + 1}: itemised interest outside ordinary domestic resident income or mixed with unmodelled income/deductions"
      else if income.kind == .pension && (income.amount != 0 || income.withheld != 0) then
        some s!"income {index + 1}: pension payment is not calculated; verify its statutory character and withholding"
      else none)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .rent, amount := 100000 }] } []).map (·.due) == [10000]

end TlGlobal.Capital
