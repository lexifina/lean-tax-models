import TaxKernel.Global
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
Initial component assessments under ErbStG §§3(1) Nr.2,13a(1),(2),(6) Nr.3/Nr.4,
13b(2),(4) Nr.5; official current provisions and 2020 R E13a.16(1),(4), R E13b.7 read:
https://www.gesetze-im-internet.de/erbstg_1974/__13a.html
https://www.gesetze-im-internet.de/erbstg_1974/__3.html
https://www.gesetze-im-internet.de/erbstg_1974/__13b.html
https://erbsth.bundesfinanzministerium.de/erbsth/2020/A-ErbStG-ErbStDV-BewG/ErbStG/II-Wertermittlung/Paragraf-13a/inhalt.html
https://erbsth.bundesfinanzministerium.de/erbsth/2020/A-ErbStG-ErbStDV-BewG/ErbStG/II-Wertermittlung/Paragraf-13b/inhalt.html
Eligible valuations are assessed inputs; negative separate-unit values do not
reduce the eligible relief pool. Exchange values measure the portion of the
originally acquired value affected; time-based recapture remains separate.
The withdrawal calculation uses the listed periods and transactions before
additional contribution adjustments. Ownership outputs are basis points.
-/
namespace DeGlobal.EstateBusinessExtra
open TaxKernel TaxKernel.Global Lean

def nums (r : Json) (key : String) : List Int :=
  ((arrField r key).toList).map (fun j => match j with
    | .num n => numToInt n
    | _ => 0)

def validNums (r : Json) (key : String) : Bool :=
  (arrField r key).all (fun j => match j with
    | .num _ => true
    | _ => false)

def eligibleAfterRelief (value : Int) : Int :=
  let rest := value - divR .down (value * 85) 100
  let allowance := pos (150000 - divR .down (pos (rest - 150000)) 2)
  pos (rest - allowance)

def amount (r : Json) : Option Int :=
  match TaxKernel.K.«kind».str r with
  | "businessFinance13b" =>
    let value := TaxKernel.K.«businessValue».int r (-1)
    let finance := TaxKernel.K.«financialAssets».int r (-1)
    let debt := TaxKernel.K.«businessDebt».int r (-1)
    let mode := TaxKernel.K.«financeAssessmentStage».str r
    let young := if mode == "beforeYoungAdjustment" then 0 else TaxKernel.K.«youngFinancialAssets».int r (-1)
    if value < 0 || finance < 0 || debt < 0 || young < 0 ||
      !(mode == "standard15" || mode == "beforeYoungAdjustment") then none else
      some (pos (pos (finance - min finance young - debt) - divR .down (value * 15) 100))
  | "businessWithdrawals13a" =>
    let share := TaxKernel.K.«companyOwnershipBp».int r (-1)
    let profits := nums r "companyProfits"
    let distributions := nums r "companyDistributions"
    let withdrawals := nums r "personalWithdrawals"
    if share < 0 || share > BP || profits.isEmpty ||
      !["companyProfits","companyDistributions","personalWithdrawals"].all (validNums r) || !profits.all (· >= 0) ||
      !distributions.all (· >= 0) || !withdrawals.all (· >= 0) then none else
      some (pos (divR .down (isum distributions * share) BP + isum withdrawals -
        divR .down (isum profits * share) BP - 150000))
  | "businessExchange13a" =>
    let original := TaxKernel.K.«originalEligibleValue».int r (-1)
    let current := TaxKernel.K.«currentExchangedValue».int r 0
    let replacement := TaxKernel.K.«replacementValue».int r (-1)
    if original < 0 || current <= 0 || replacement < 0 then none else
      some (divR .down (original * pos (current - replacement)) current)
  | "acquiredShareDisposed13a" =>
    let prior := TaxKernel.K.«priorOwnershipBp».int r (-1)
    let acquired := TaxKernel.K.«acquiredOwnershipBp».int r (-1)
    let sold := TaxKernel.K.«soldOwnershipBp».int r (-1)
    if prior < 0 || acquired < 0 || sold < 0 || prior + acquired > BP || sold > prior + acquired then none else
      some (min acquired (pos (sold - prior)))
  | "businessCompensation13b" =>
    let value := TaxKernel.K.«wholeEligibleValue».int r (-1)
    let compensation := TaxKernel.K.«wholeCompensation».int r (-1)
    let num := TaxKernel.K.«shareNum».int r 0
    let den := TaxKernel.K.«shareDen».int r 0
    if value < 0 || value > 26000000 || compensation < 0 || num <= 0 || num > den then none else
      some (eligibleAfterRelief (divR .down (pos (value - compensation) * num) den))
  | "businessEligible13a" | "businessSignedNet13b" =>
    let aa := nums r "eligibleAssets"
    let other := nums r "otherSignedAssets"
    let value := isum aa
    if aa.isEmpty || !["eligibleAssets","otherSignedAssets"].all (validNums r) || !aa.all (· >= 0) || value > 26000000 then none else
      let eligible := eligibleAfterRelief value
      some (if TaxKernel.K.«kind».str r == "businessSignedNet13b" then eligible + isum other else eligible)
  | _ => none

end DeGlobal.EstateBusinessExtra
