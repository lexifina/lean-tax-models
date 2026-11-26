import TaxKernel.Global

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
  match strField r "kind" with
  | "businessFinance13b" =>
    let value := intField r "businessValue" (-1)
    let finance := intField r "financialAssets" (-1)
    let debt := intField r "businessDebt" (-1)
    let mode := strField r "financeAssessmentStage"
    let young := if mode == "beforeYoungAdjustment" then 0 else intField r "youngFinancialAssets" (-1)
    if value < 0 || finance < 0 || debt < 0 || young < 0 ||
      !(mode == "standard15" || mode == "beforeYoungAdjustment") then none else
      some (pos (pos (finance - min finance young - debt) - divR .down (value * 15) 100))
  | "businessWithdrawals13a" =>
    let share := intField r "companyOwnershipBp" (-1)
    let profits := nums r "companyProfits"
    let distributions := nums r "companyDistributions"
    let withdrawals := nums r "personalWithdrawals"
    if share < 0 || share > BP || profits.isEmpty ||
      !["companyProfits","companyDistributions","personalWithdrawals"].all (validNums r) || !profits.all (· >= 0) ||
      !distributions.all (· >= 0) || !withdrawals.all (· >= 0) then none else
      some (pos (divR .down (isum distributions * share) BP + isum withdrawals -
        divR .down (isum profits * share) BP - 150000))
  | "businessExchange13a" =>
    let original := intField r "originalEligibleValue" (-1)
    let current := intField r "currentExchangedValue" 0
    let replacement := intField r "replacementValue" (-1)
    if original < 0 || current <= 0 || replacement < 0 then none else
      some (divR .down (original * pos (current - replacement)) current)
  | "acquiredShareDisposed13a" =>
    let prior := intField r "priorOwnershipBp" (-1)
    let acquired := intField r "acquiredOwnershipBp" (-1)
    let sold := intField r "soldOwnershipBp" (-1)
    if prior < 0 || acquired < 0 || sold < 0 || prior + acquired > BP || sold > prior + acquired then none else
      some (min acquired (pos (sold - prior)))
  | "businessCompensation13b" =>
    let value := intField r "wholeEligibleValue" (-1)
    let compensation := intField r "wholeCompensation" (-1)
    let num := intField r "shareNum" 0
    let den := intField r "shareDen" 0
    if value < 0 || value > 26000000 || compensation < 0 || num <= 0 || num > den then none else
      some (eligibleAfterRelief (divR .down (pos (value - compensation) * num) den))
  | "businessEligible13a" | "businessSignedNet13b" =>
    let aa := nums r "eligibleAssets"
    let other := nums r "otherSignedAssets"
    let value := isum aa
    if aa.isEmpty || !["eligibleAssets","otherSignedAssets"].all (validNums r) || !aa.all (· >= 0) || value > 26000000 then none else
      let eligible := eligibleAfterRelief value
      some (if strField r "kind" == "businessSignedNet13b" then eligible + isum other else eligible)
  | _ => none

end DeGlobal.EstateBusinessExtra
