import BnGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Brunei 2025 and 2026: income tax on companies and withholding on non-residents (1200)

Source: Laws of Brunei Chapter 35, Income Tax, revised edition B.L.R.O. 1/2024 (`world/B15-no-pit/bn/law/ita_cap35_2024.txt`;
SHA-256 and URL in `owners/BN/sources/HELD.jsonl`).
* **s. 35 (1) (f)**: "the year of assessment 2015 and subsequent years of assessment upon the chargeable income of every company,
  tax at the rate of 18.5 per cent".
* **s. 35 (2)**: "tax at the rate of 2.5 per cent … on the gross amount of any income referred to in section 9(4)" (interest,
  commission and fees on loans) of a non-resident; **(2A)**: payments of s. 9 (5) (a), (b), (ba), (d) (royalties, technical
  knowledge and services, rent of movable property) and (c) (management) "at the rate of 10 per cent".
Dividends are not taxed (no dividend withholding).

Sections 35(4), (5), (7), read 2026-11-26 for both 2025 and 2026:
* s. 35(4)(a): "for every dollar of the first $100,000 of the chargeable income,
  only 25 per cent shall be charged with tax"; (b): "the next $150,000 ... only
  50 per cent shall be charged with tax". Applies from YA 2011 onwards.
* s. 35(5): "for each of the first 3 years of assessment" of a qualifying company,
  "the first $100,000 ... shall be exempt from tax"; the next $150,000 is half charged.
* s. 35(7): incorporated and registered in Brunei, not limited by guarantee, and
  resident in Brunei for each of those first three consecutive assessment years.
  The explicit company flag `bnQualifyingCompanyFirstThreeYA` asserts ALL these
  conditions for the requested year; absent flag uses the ordinary s. 35(4) bands.
Official edition: https://www.agc.gov.bn/wp-content/uploads/2026/07/CAP-35-2024-ED-INCOME-TAX-ACT.pdf
SHA-256 ad50ed528b50e727a6b89ce06446144a60c69c7c7c39c6fd6a98ead2df4a7334.
Current AGC index checked 2026-11-26; S 46/2024 (latest listed amendment) does not
amend s. 35. MOF current income-tax page confirms the ongoing thresholds. Sources,
year checks and unmodelled special income are recorded in owners/BN/CIT_LAW.md.
The base fractions are kept exact until the existing whole-dollar rounding step.
-/

namespace BnGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Income tax on companies",
    sched := Schedule.flat 1850 }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

/-- Four times the portion of chargeable income subject to the ordinary rate.
This preserves quarter-dollar fractions until the final whole-dollar calculation. -/
def chargeableQuarters (co : Company) : Int :=
  let p := cit.taxableProfit co
  (if co.flags.contains "bnQualifyingCompanyFirstThreeYA" then 0 else min p 100000)
    + 2 * min (pos (p - 100000)) 150000 + 4 * pos (p - 250000)

def citTax (co : Company) : Int :=
  divR .down (cit.sched.ticks (chargeableQuarters co)) (4 * BP)

def citStatute : String := "Income Tax Act (Cap. 35) s. 35(1)(f), (4), (5), (7): 18.5 %; first BND 100000 quarter charged (exempt for a qualifying company in its first three assessment years), next BND 150000 half charged; YA 2025 and 2026"

/-- The registered donation concept is the cash gift already expensed in profit. -/
def charitableGift (g : CanonGlobal) : Int :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok j => pos (TaxKernel.K.«charitableDonations».int j)
  | _ => 0

/-- A gift qualifies only when the caller asserts all section 30(2)(c) conditions. -/
def giftConfirmed (co : Company) : Bool :=
  co.flags.contains "bnApprovedCashGiftInBasisYear"

/-- One-sixth income precision and section 35 marginal quarters are retained until final tax rounding. -/
def qualifiedGiftTax (co : Company) (gift : Int) : Int × Int × Int :=
  let c := if co.flags.contains "bnCashGiftIncludedInAddBacks" then co else { co with profit := co.profit + gift }
  let p := cit.taxableProfit c
  let taxable6 := 6 * p - min (6 * gift) p
  let quarters6 := (if co.flags.contains "bnQualifyingCompanyFirstThreeYA" then 0 else min taxable6 600000)
    + 2 * min (pos (taxable6 - 600000)) 900000 + 4 * pos (taxable6 - 1500000)
  (cit.beforeLosses c, divR .down taxable6 6, divR .down (cit.sched.ticks quarters6) (24 * BP))

/-- An explicitly supplied, complete basis-period gross turnover; decimals are compared exactly. -/
def turnoverExempt (g : CanonGlobal) : Option Bool :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok j =>
    match j.getObjVal? TaxKernel.K.«bnGrossTurnover».name with
    | .ok (.num n) =>
      if n.mantissa < 0 then none
      else some (decide (n.mantissa ≤ 1000000 * ((10 : Int) ^ n.exponent)))
    | _ => none
  | _ => none

def citCharge (g : CanonGlobal) : Charge :=
  let co := g.company
  let gift := charitableGift g
  if turnoverExempt g == some true then
    charge .cit cit.name (cit.beforeLosses co) (fun _ => 0) (fun _ => 0) 0
      (statute := "Income Tax Act (Cap. 35) s. 10(4),(5): income exempt when complete basis-period gross turnover does not exceed BND 1000000")
  else if giftConfirmed co && gift > 0 then
    let (base, relieved, due) := qualifiedGiftTax co gift
    charge .cit cit.name base (fun _ => relieved) (fun _ => due) 0
      (statute := citStatute ++ "; s. 30(2)(c): eligible cash gifts limited to one-sixth of statutory income after losses; statutory qualification asserted by caller")
  else
    charge .cit cit.name (cit.beforeLosses co) (fun _ => cit.taxableProfit co)
      (fun _ => citTax co) 0 (statute := citStatute)

def wht : Wht :=
  { name := "Withholding tax on non-residents", rules := [
      { kind := .interest, rateBp := 250, statute := "Cap. 35 s. 35 (2), s. 9 (4) (2.5 % of the gross interest)" },
      { kind := .royalty, rateBp := 1000, statute := "Cap. 35 s. 35 (2A) (a), s. 9 (5) (a) (10 %)" },
      { kind := .services, rateBp := 1000, statute := "Cap. 35 s. 35 (2A), s. 9 (5) (ba), (c) (technical and management services 10 %)" },
      { kind := .rent, rateBp := 1000, statute := "Cap. 35 s. 35 (2A) (a), s. 9 (5) (d) (rent of movable property 10 %)" },
      { kind := .dividend, rateBp := 0, statute := "Cap. 35 s. 35 (2), (2A): the non-resident tax covers s. 9 (4) interest and s. 9 (5) payments only; dividends are not charged (s. 36 is the company's own deduction at its rate, not a tax on the shareholder)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       [citCharge g]
       ++ wht.charges g.company }]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if (turnoverExempt g).isNone then ["complete basis-period gross turnover not supplied; income exemption not evaluated"] else [])
  ++ (if g.company.lossesForward ≠ 0 then ["loss carry-forward eligibility and period not checked; losses offset in full"] else [])
  ++ (if charitableGift g > 0 && !giftConfirmed g.company then
       ["charitable gift conditions and limit not checked; profit is used as supplied"] else [])
  ++ (if charitableGift g > 0 && giftConfirmed g.company && g.company.addBacks > 0 &&
         !(g.company.flags.contains "bnCashGiftIncludedInAddBacks") then
       ["charitable gift: confirm it is not already included in add-backs"] else [])
  ++ (if true then ["petroleum income (Income Tax (Petroleum) Act) not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard citTax { profit := 0 } == 0
#guard citTax { profit := 100000 } == 4625
#guard citTax { profit := 250000 } == 18500
#guard citTax { profit := 500000 } == 64750
#guard citTax { profit := 1000000 } == 157250
#guard citTax { profit := 100000, flags := ["bnQualifyingCompanyFirstThreeYA"] } == 0
#guard citTax { profit := 250000, flags := ["bnQualifyingCompanyFirstThreeYA"] } == 13875
#guard citTax { profit := 350000, lossesForward := 100000 } == 18500
#guard wht.amount { kind := .interest, amount := 1000 } == 25
#guard wht.amount { kind := .royalty, amount := 1000 } == 100
#guard wht.amount { kind := .dividend, amount := 1000 } == 0

end BnGlobal.Corporate
