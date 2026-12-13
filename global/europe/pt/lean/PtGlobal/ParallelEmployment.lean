import TaxKernel.Canon
import TaxKernel.Rounding
import PtGlobal.HouseholdConcepts
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace PtGlobal.ParallelEmployment
open Lean TaxKernel

/-- IAS in cents by year: Portaria 6-B/2025/1 art. 2.º “para o ano de 2025 é de € 522,50”;
Portaria 480-A/2025/1 art. 2.º “para o ano de 2026 é de € 537,13”. -/
def iasFor (year : Nat) : Option Int :=
  match year with
  | 2025 => some 52250
  | 2026 => some 53713
  | _ => none

def serviceDue? (adult : Json) (year : Nat) (cashWages grossServices servicePct rate : Int) : Option Int := do
  let facts ← (adult.getObjVal? TaxKernel.K.«pt_parallelEmployment».name).toOption
  guard (["steadyFullYear", "distinctNonGroupEntities", "fullEmploymentCoverage", "recognised"].all
    (fun key => (facts.getObjValAs? Bool key).toOption == some true)) -- CRC art. 157.º(1)(a)(i)–(iii), (2).
  guard ((facts.getObjVal? TaxKernel.K.«electedToContribute».name).isOk == false ||
    (facts.getObjValAs? Bool "electedToContribute").toOption == some false)
  let ledger := TaxKernel.K.«businessRevenue».int adult
  guard (ledger == 0 || (ledger > 0 && HouseholdConcepts.ptListedProfession adult)) -- CRC arts. 162.º(1)(a), 163.º(4): the adapter already includes these services in grossServices.
  guard (grossServices ≥ 0 && ["pt_otherServiceReceipts", "pt_accountingProfit"].all
    (fun key => intField adult key == 0) && !(adult.getObjVal? TaxKernel.K.«pt_accountingAssessmentPriorProfit».name).isOk)
  let ias ← iasFor year
  guard (cashWages ≥ 12 * ias) -- CRC art. 157.º(1)(a)(iii): “remuneração mensal média ... igual ou superior a 1 vez o valor do IAS”.
  let excess := max 0 (servicePct * grossServices - 100 * 12 * 4 * ias) -- CRC arts. 157.º(1)(a), 163.º(4): “valor que ultrapasse aquele limite”.
  let capped := min excess (100 * 12 * 12 * ias) -- CRC art. 163.º(5): “em cada mês ... limite máximo 12 vezes o valor do IAS”.
  return divR .halfUp (rate * capped) 1000000 -- CRC arts. 162.º(1)(a), 168.º(1): “70 % do valor total de prestação de serviços”; “21,4 %”.

end PtGlobal.ParallelEmployment
