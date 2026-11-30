import UsGlobal.Pit
import UsGlobal.Y2026.Pit.Compare.Us
import UsGlobal.IncomePaymentFacts

/-!
# Pennsylvania personal income tax, tax years 2025 and 2026

Tax Reform Code of 1971 (Act of Mar. 4, 1971, P.L. 6, No. 2), Article III, as consolidated by the Pennsylvania General
Assembly (record of 2026-11-10). Called from `UsGlobal.States.statePit` for household `usState` "PA" (residents) and,
for any other `usState`, from the state family when `paSourceIncome` is given (nonresidents).

§ 302 (a), (b): 3.07 % on each dollar of the eight classes of § 303 (a); no standard deduction or exemptions exist in the
article. Each class is its own base: a net loss in a class is not set against another class, and on a joint return each
spouse's class is computed apart (one spouse's business loss does not reduce the other's profit). No loss is carried to
another year. Household inputs (per adult in `adults[]`, else on the household for the first adult):
| key | provision |
|---|---|
| `wages`, `electiveDeferrals` (401(k)/403(b) deferrals left out of the wages given), `unreimbursedEmployeeExpenses` | § 303 (a) (1) (i), (ii) (B), (E) (compensation; deferrals are compensation); 61 Pa. Code ch. 101 not used |
| `pension` | § 301 (d) (iii) (retirement benefits after retirement age are not compensation): left out at age 60 or over, compensation below |
| `selfEmployment`, `federalBonusDepreciation`, `paDepreciation` | § 303 (a) (2), (a.2) (net profits; the federal bonus depreciation is added back and the straight-line amount deducted) |
| `capitalGains` | § 303 (a) (3) (net gains less net losses, no rate preference) |
| `rentalIncome` | § 303 (a) (4) |
| `dividends` | § 303 (a) (5) |
| `interest`, `usObligationInterest` | § 303 (a) (6) (obligations free from state tax are out) |
| `gamblingWinnings`, `lotteryWinnings`, `gamblingLosses` | § 303 (a) (7) (cash Pennsylvania Lottery prizes included) |
| `estateTrustIncome` | § 303 (a) (8) |
| `pa529Contribution`, `pa529Beneficiaries` | § 303 (a.7) (1) (deduction to the IRC § 2503 (b) amount, $19,000 for 2025 and 2026, per beneficiary) |
| `hsaContribution` | § 303 (a.6) (IRC § 223 applies: contributions not taxed) |
| `studentLoanInterest` | § 303 (a.11) (to $2,500, from 2025) |
| `otherStateTaxPaid`, `otherStateIncome` | § 314 (credit at most the PA tax on the income taxed by the other state) |
| `paSourceIncome` (nonresident) | § 302 (b) |
Social Security benefits are in no class (no key read). Tax forgiveness: § 304 (d) on poverty income (§ 301 (o.2)).
-/

namespace UsGlobal.PaPit
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def hr (g : CanonGlobal) : Json := g.household.raw
def rateBp : Int := 307

def adultsRaw (g : CanonGlobal) : List Json :=
  match (hr g).getObjValD "adults" with | .arr a => a.toList | _ => []

/-- A per-adult key, falling back to the household key for the first adult. -/
def akey (g : CanonGlobal) (i : Nat) (k : String) : Int :=
  let a := ((adultsRaw g).drop i).headD Json.null
  if i == 0 then intField a k (intField (hr g) k) else intField a k

/-- The eight § 303 (a) classes, each floored at nil: compensation and net profits per adult, the rest for the household. -/
def classes (g : CanonGlobal) : List Int :=
  let hh := g.household
  let inc (p : IncomeKind → Bool) : Int := isum ((g.incomes.filter (fun i => p i.kind)).map (·.amount))
  let comp : Int := isum (hh.adults.zipIdx.map fun (a, i) =>
    pos (a.wages + pos (akey g i "electiveDeferrals") + (if a.age ≥ 60 then 0 else a.pension)
      - pos (akey g i "unreimbursedEmployeeExpenses") - pos (akey g i "hsaContribution")))
    + pos (inc (fun k => k == IncomeKind.wages))
  let profit : Int := isum (hh.adults.zipIdx.map fun (a, i) =>
    pos (a.selfEmployment + pos (akey g i "federalBonusDepreciation") - pos (akey g i "paDepreciation")))
    + pos (inc (fun k => k == IncomeKind.selfEmployment || k == IncomeKind.services))
  let gains : Int := pos hh.capitalGains
  let rents : Int := pos (hh.rentalIncome + inc (fun k => k == IncomeKind.rent || k == IncomeKind.royalty))
  let divs : Int := pos (hh.dividends + inc (fun k => k == IncomeKind.dividend))
  let intr : Int := pos (hh.interest - pos (intField (hr g) "usObligationInterest") + inc (fun k => k == IncomeKind.interest))
  let h := hr g
  let gamb : Int := pos (intField h "gamblingWinnings" + intField h "lotteryWinnings" - pos (intField h "gamblingLosses"))
  let trust : Int := pos (intField h "estateTrustIncome")
  [comp, profit, gains, rents, divs, intr, gamb, trust]

/-- § 304 (d): share of the tax forgiven, in per cent. -/
def forgivenPct (married : Bool) (nDep : Int) (poverty : Int) : Int :=
  let lim := (if married then 13000 else 6500) + 9500 * nDep
  if poverty ≤ lim then 100 else
  let steps := (poverty - lim + 249) / 250
  if steps ≥ 10 then 0 else 100 - 10 * steps

def charges (g : CanonGlobal) : List Charge :=
  let h := hr g
  let hh := g.household
  let y := g.year
  let cls := classes g
  let income := isum cls
  -- § 303 (a.7) (1), (a.11): deductions that may not take taxable income below nil
  let ded529 := min (pos (intField h "pa529Contribution")) (19000 * max 1 (intField h "pa529Beneficiaries" 1))
  let dedSl := if y ≥ 2025 then min 2500 (pos (intField h "studentLoanInterest")) else 0
  let taxable := pos (income - ded529 - dedSl)
  let tax := divR .down (taxable * rateBp) BP
  -- § 314
  let osInc := min (pos (intField h "otherStateIncome" taxable)) taxable
  let osCr : Int := if taxable ≤ 0 then 0 else min (pos (intField h "otherStateTaxPaid")) (divR .down (tax * osInc) taxable)
  -- § 304 (d): poverty income (§ 301 (o.2)) includes income from obligations free from tax; retirement benefits excluded
  let married : Bool := hh.married && strField h "filingStatus" != "MFS"
  let poverty := income + pos (intField h "usObligationInterest")
  let pct := forgivenPct married (hh.children.length : Int) poverty
  let forgiven := divR .down ((tax - osCr) * pct) 100
  [charge .pit "Pennsylvania personal income tax" taxable id (fun _ => tax) (credit := min tax (osCr + forgiven)) (level := .state)
    (statute := s!"Tax Reform Code of 1971 § 302 (a) (3.07 % on each dollar), § 303 (a) (1)-(8) classes [{cls}] each floored at nil (no cross-class or spousal loss offset, no carryover), (a.2) (no federal bonus depreciation), (a.6), (a.7) (529 to $19,000 per beneficiary), (a.11), § 301 (d) (retirement benefits and Social Security outside compensation), § 304 (d) (tax forgiveness {pct} %), § 314 (resident credit)")]

/-- § 302 (b): a nonresident pays 3.07 % on the classes of income from Pennsylvania sources (`paSourceIncome`). -/
def nonresCharges (g : CanonGlobal) : List Charge :=
  let h := hr g
  if strField h "usState" == "PA" then [] else
  match h.getObjVal? "paSourceIncome" with
  | .ok (.num _) =>
    let src := pos (intField h "paSourceIncome")
    [charge .pit "Pennsylvania personal income tax (nonresident)" src id (fun b => divR .down (b * rateBp) BP) (level := .state)
      (statute := "Tax Reform Code of 1971 § 302 (b): 3.07 % on each dollar of the § 303 classes received from sources within the Commonwealth (reciprocal agreements on compensation are not applied)")]
  | _ => []

end UsGlobal.PaPit
