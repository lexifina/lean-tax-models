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
    charge .cit cit.name (chargeId := cit.chargeId) (cit.beforeLosses co) (fun _ => 0) (fun _ => 0) 0
      (statute := "Income Tax Act (Cap. 35) s. 10(4),(5): income exempt when complete basis-period gross turnover does not exceed BND 1000000")
  else if giftConfirmed co && gift > 0 then
    let (base, relieved, due) := qualifiedGiftTax co gift
    charge .cit cit.name (chargeId := cit.chargeId) base (fun _ => relieved) (fun _ => due) 0
      (statute := citStatute ++ "; s. 30(2)(c): eligible cash gifts limited to one-sixth of statutory income after losses; statutory qualification asserted by caller")
  else
    charge .cit cit.name (chargeId := cit.chargeId) (cit.beforeLosses co) (fun _ => cit.taxableProfit co)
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

-- provenance: independent (hand arithmetic on the rule as cited, Cap. 35 text not held: s. 35(1)(f), (4), (5): 18.5 %; first BND 100 000 charged at one quarter, next BND 150 000 at one half)
-- Profit 387 643: 100 000 x 4.625 % = 4 625; 150 000 x 9.25 % = 13 875; 137 643 x 18.5 % = 25 463.955;
-- total 43 963.955, rounded down to 43 963.
#guard citTax { profit := 387643 } == 43963
-- provenance: independent (hand arithmetic on the rule as cited, Cap. 35 text not held: s. 35(7): qualifying company in its first three assessment years, first BND 100 000 exempt)
-- Profit 213 457, qualifying: 0 + 113 457 x 9.25 % = 10 494.7725, rounded down to 10 494.
#guard citTax { profit := 213457, flags := ["bnQualifyingCompanyFirstThreeYA"] } == 10494
-- provenance: independent (hand arithmetic on the rule as cited, Cap. 35 text not held: s. 35(2), s. 9(4): 2.5 % of gross interest; s. 35(2A), s. 9(5): 10 %)
-- 123 480 x 2.5 % = 3 087; 76 540 x 10 % = 7 654; 48 210 x 10 % = 4 821; 31 770 x 10 % = 3 177.
#guard wht.amount { kind := .interest, amount := 123480 } == 3087
#guard wht.amount { kind := .royalty, amount := 76540 } == 7654
#guard wht.amount { kind := .services, amount := 48210 } == 4821
#guard wht.amount { kind := .rent, amount := 31770 } == 3177

-- provenance: independent (hand arithmetic on Cap. 35 2024 ed., held at global/officialaudit/go12/evidence/bn_income_tax_act_cap35_2024ed.txt, sha256 dce197e9825597266fbd37d56b3a0b1a134cfa98df582e615afda4ffedc98859, in force for YA 2025 and 2026; s. 35(4)(a) "for every dollar of the first $100,000 of the chargeable income, only 25 per cent shall be charged with tax", (b) "the next $150,000 ... only 50 per cent", s. 35(1)(f) "18.5 per cent", s. 30(2)(c) gift "not exceeding one-sixth of the net statutory income")
-- Gift 12 345 (below one-sixth of every profit used); chargeable income n = profit - 12 345.
-- (1) profit 387 572: n = 375 227; 100 000 x 4.625 % = 4 625; 150 000 x 9.25 % = 13 875; 125 227 x 18.5 % = 23 166.995;
--     total 41 666.995, rounded down 41 666 (the fraction sits 0.005 below the next dollar, so the band edges count).
#guard (qualifiedGiftTax { profit := 387572, flags := ["bnCashGiftIncludedInAddBacks"] } 12345) == (387572, 375227, 41666)
-- (2) profit 387 518: n = 375 173; 4 625 + 13 875 + 125 173 x 18.5 % = 23 157.005; total 41 657.005, rounded down 41 657.
#guard (qualifiedGiftTax { profit := 387518, flags := ["bnCashGiftIncludedInAddBacks"] } 12345) == (387518, 375173, 41657)
-- (3) profit 226 118: n = 213 773 (inside the half-charged band); 4 625 + 113 773 x 9.25 % = 10 524.0025; total 15 149.0025, rounded down 15 149.
#guard (qualifiedGiftTax { profit := 226118, flags := ["bnCashGiftIncludedInAddBacks"] } 12345) == (226118, 213773, 15149)
-- provenance: statute (Cap. 35 2024 ed., same held file, s. 10(4): exempt "if its gross sales or turnover during the basis period does not exceed $1,000,000"; in force for YA 2015 onwards, so 2026)
-- Turnover 1 000 000 is exempt; 1 000 000.5 exceeds the limit.
#guard turnoverExempt { id := "c", year := 2026, entity := .company, household := { id := "c" }, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("bnGrossTurnover", Lean.toJson (1000000 : Int))])] } == some true
#guard turnoverExempt { id := "c", year := 2026, entity := .company, household := { id := "c" }, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("bnGrossTurnover", Lean.Json.num ⟨10000005, 1⟩)])] } == some false

end BnGlobal.Corporate
