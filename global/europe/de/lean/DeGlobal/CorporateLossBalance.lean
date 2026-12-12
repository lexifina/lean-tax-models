import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Corporation-tax loss balances, Germany 2025 and 2026

EStG §10d(4) sentences 1-2: "Der am Schluss eines Veranlagungszeitraums
verbleibende Verlustvortrag ist gesondert festzustellen"; the balance is reduced
by "die nach Absatz 2 abziehbaren Beträge". §10d(2) permits subsequent use only
where the losses could not already be deducted. KStG §8(1) applies the income rules.
Official BMF annual LStH 2025/2026 §10d and held KStG sources are recorded, with
URL, version and SHA256, in jobs/owndeb/X-ebca124f-law.json.

`company.dePreviousLossBalance` supplies the same company's previous-year balance
as {year, remaining}; `company.deLossBalanceReduction` supplies any intervening
reduction already legally determined (e.g. ownership/reorganisation restrictions).
These are assessment facts, not an election to deduct losses. The previous balance
is authoritative over an omitted or inconsistent current lossesForward. A new
assessment must supply the revised previous balance. Records remain independent.
The output deCorporateLossBalance can be passed as the next year's previous balance.
It reports the existing annual model's deduction and remaining opening losses;
new current losses, carrybacks and eligibility restrictions are not assessed here.
No new tax rate or annual deduction limit is introduced. Trade-tax losses are separate.
-/
namespace DeGlobal.CorporateLossBalance
open Lean TaxKernel TaxKernel.Global

def nonnegativeInt (j : Json) (key : String) : Option Int :=
  match j.getObjVal? key with
  | .ok (.num n) =>
    let x := numToInt n
    if x >= 0 && n.mantissa == x * ((10 : Int) ^ n.exponent) then some x else none
  | _ => none

def errorLine (j : Json) (message : String) : String :=
  (Json.mkObj [("id", j.getObjValD TaxKernel.K.«id».name), ("error", toJson message)]).compress

def addBalance (year : Nat) (company : Json) (out : String) : String :=
  match Json.parse out with
  | .error _ => out
  | .ok o =>
    match (TaxKernel.K.«taxes».arr o).toList.find? (fun c => TaxKernel.K.«tax».str c "" == "Körperschaftsteuer") with
    | none => out
    | some c =>
      let opening := pos (TaxKernel.K.«lossesForward».int company)
      let used := min opening (pos (TaxKernel.K.«base».int c - TaxKernel.K.«relieved».int c))
      -- EStG §10d(4) sentence 2: reduce the opening balance by deductible losses.
      let balance := Json.mkObj [("year", toJson year), ("opening", toJson opening),
        ("deducted", toJson used), ("remaining", toJson (opening - used)),
        ("scope", toJson "Remaining opening losses only; new losses, carrybacks and eligibility changes require separate assessment")]
      (o.setObjVal! TaxKernel.K.«deCorporateLossBalance».name balance).compress

def line (run : String → String) (text : String) : String :=
  match Json.parse text with
  | .error _ => run text
  | .ok j =>
    let year := TaxKernel.K.«year».nat j (TaxKernel.K.«year».nat (j.getObjValD TaxKernel.K.«household».name) 2025)
    if TaxKernel.K.«entity».str j "household" != "company" || !(year == 2025 || year == 2026)
    then run text else
    let co := j.getObjValD TaxKernel.K.«company».name
    match co.getObjVal? TaxKernel.K.«dePreviousLossBalance».name with
    | .error _ => addBalance year co (run text)
    | .ok prior =>
      match nonnegativeInt prior "year", nonnegativeInt prior "remaining" with
      | some priorYear, some remaining =>
        if priorYear + 1 != (year : Int) then
          errorLine j "EStG §10d(4): the previous loss balance must belong to the immediately preceding assessment year"
        else
          let reduction := match co.getObjVal? TaxKernel.K.«deLossBalanceReduction».name with
            | .error _ => some 0
            | _ => nonnegativeInt co "deLossBalanceReduction"
          match reduction with
          | none => errorLine j "The assessed intervening loss-balance reduction must be a nonnegative whole-euro amount"
          | some reduction =>
            if reduction > remaining then errorLine j "The intervening loss-balance reduction exceeds the previous balance"
            else
              -- EStG §10d(2),(4): an inconsistent current zero cannot erase a known remaining balance.
              let updated := co.setObjVal! TaxKernel.K.«lossesForward».name (toJson (remaining - reduction))
              let prepared := j.setObjVal! TaxKernel.K.«company».name updated
              addBalance year updated (run prepared.compress)
      | _, _ => errorLine j "EStG §10d(4): previous loss balance requires its assessment year and nonnegative whole-euro remaining amount"
end DeGlobal.CorporateLossBalance
