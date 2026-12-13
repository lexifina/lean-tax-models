import TaxKernel.Global
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# JO: a non-resident adult (`resident: false` or `taxResident: false`), 2025 and 2026 keys (G-gfr2c-JO)

The model gave a non-resident the personal exemption of a resident; `resident: false` changed nothing. Income Tax Law
No. 34 of 2014 as amended by Law No. 38 of 2018 (English consolidation held
`R5/jo/law/jo_itl_34_2014_en_consol2018.pdf`, read 2026-11-30; the model's own source, ISTD's consolidated text served
2026-11-20, has no 2025-26 amending law):
* art. 3 A: "Any income generated in or from the Kingdom for any person regardless of the place of payment shall be
  taxable";
* art. 9 A: "To reach the taxable income for the resident natural person, the following amounts are deducted: 1. Ten
  thousand dinars as a personal exemption for the year 2019, and nine thousand dinars for the year 2020 and the
  following years." (with the dependents' and the 1,000-dinar exemptions); D: a non-resident Jordanian keeps only the
  dependents' exemption;
* art. 11 A: 5 %, 10 %, 15 %, 20 % on each of the first four 5,000 dinars, 25 % to one million, 30 % above;
* art. 12 A 2: deposit interest paid by banks and financial companies, 5 % for a natural person, "the withheld amounts
  shall be deemed a final tax for the non-resident natural person"; dividends are exempt (art. 4 A 8) for any
  recipient, as the model already takes them.

Scope (anything else is computed as before): one adult stated non-resident, not married, no children, wages, the
household's rent and interest paid by a bank (or no payer named) and dividends (aggregates or `incomes` records of
those kinds) only, no self-employment, pension, capital gains, disposals, charitable or pension contributions; a
record paid from abroad is not charged. The resident income tax line (`incomeTax`) is reversed and the art. 11 scale
charged on wages and rent with no exemption, plus 5 % final on the interest.
-/

namespace JoGlobal.Residence
open TaxKernel TaxKernel.Global Lean

def adult0 (hh : Json) : Json := (TaxKernel.K.«adults».arr hh).toList.getD 0 Json.null

/-- One adult, stated non-resident (`resident: false`, or `taxResident: false` as the CXX concept layer names it). -/
def nonResAdult (hh : Json) : Bool :=
  (TaxKernel.K.«adults».arr hh).size == 1 &&
    (!(TaxKernel.K.«resident».bool (adult0 hh) true) || !(TaxKernel.K.«taxResident».bool (adult0 hh) true))

def incomeRecs (g : CanonGlobal) : Array Json :=
  if (TaxKernel.K.«incomes».arr g.raw).size > 0 then TaxKernel.K.«incomes».arr g.raw else TaxKernel.K.«incomes».arr g.household.raw

def kindOf (j : Json) : String :=
  match TaxKernel.K.«kind».str j with
  | "dividends" => "dividend" | "rentalIncome" => "rent" | s => s

def foreignRec (j : Json) : Bool := TaxKernel.K.«foreign».bool j false || !(TaxKernel.K.«payerResident».bool j true)

def payerFacts (g : CanonGlobal) (k : String) : Json :=
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => (match o.getObjVal? k with | .ok f => f | _ => Json.null)
  | _ => Json.null

def bankOrNone (p : String) : Bool := p == "" || p == "bank" || p == "financialCompany"

def sumK (g : CanonGlobal) (k : String) : Int :=
  isum (((incomeRecs g).toList.filter (fun j => kindOf j == k && !foreignRec j)).map (fun j => pos (TaxKernel.K.«amount».int j)))

def inScope (g : CanonGlobal) : Bool :=
  let h := g.household.raw
  let a := adult0 h
  g.entity == .household && nonResAdult h && (TaxKernel.K.«children».arr h).size == 0 && !(TaxKernel.K.«married».bool h false) &&
    TaxKernel.K.«selfEmployment».int a == 0 && TaxKernel.K.«pension».int a == 0 && g.household.capitalGains == 0 &&
    TaxKernel.K.«charitable».int h == 0 && TaxKernel.K.«pensionContributions».int h == 0 && g.disposals.isEmpty &&
    bankOrNone (TaxKernel.K.«payer».str (payerFacts g "interest")) &&
    (incomeRecs g).all (fun j => ["dividend", "interest", "rent"].contains (kindOf j) &&
      (kindOf j != "interest" || bankOrNone (TaxKernel.K.«payer».str j)))

/-- Income Tax Law 34/2014 art. 11 A (as amended by Law 38/2018), on each dinar of the taxable income. -/
def scale (t : Int) : Int :=
  let b (lo hi : Int) : Int := max 0 (min t hi - lo)
  divR .down (500 * b 0 5000 + 1000 * b 5000 10000 + 1500 * b 10000 15000 + 2000 * b 15000 20000 +
    2500 * b 20000 1000000 + 3000 * max 0 (t - 1000000)) BP

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard scale 21600 = 2900 ∧ scale 9000 = 650 ∧ scale 12600 = 1140

def family : TaxKernel.Global.Family :=
  { name := "non-resident natural person (Income Tax Law 34/2014 arts. 9, 11, 12)", covers := [],
    run := fun _ g prev =>
      if !inScope g then [] else
      let w := pos (TaxKernel.K.«wages».int (adult0 g.household.raw))
      let r := pos g.household.rentalIncome + sumK g "rent"
      let i := pos g.household.interest + sumK g "interest"
      let resIT := isum ((prev.filter (fun c => c.oecd == .pit && c.isId legacyIncomeTaxId)).map (·.due))
      [flatCharge .pit "Income tax computed with a resident's exemptions (art. 9 A), not a non-resident's" (-resIT)
         (statute := "Income Tax Law 34/2014 art. 9 A, D"),
       flatCharge .pit "Income tax of a non-resident natural person: art. 11 A rates, no art. 9 exemptions (pay and rent)"
         (scale (w + r)) (base := w + r) (statute := "Income Tax Law 34/2014 arts. 3 A, 9 A, 11 A (Law 38/2018)"),
       flatCharge .pit "Deposit interest: 5 % withheld, final tax for a non-resident natural person"
         (divR .down (500 * i) BP) (base := i) (statute := "Income Tax Law 34/2014 art. 12 A 2, C")] }

def withNR (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [family] }

def dated (d : DatedModel) : DatedModel := { d with base := withNR d.base, years := d.years.map withNR }

/- Art. 11 A bands on a non-resident's pay and rent (same arithmetic as JoTax.taxOn tests):
   1,000,003 -> 247,500 + 0.9 -> 247,500; others worked in JoTax/Basic.lean. -/
-- provenance: statute (ITL 34/2014 art. 11 A as amended by Law 38/2018; law/itl_p2.txt)
#guard scale 4999 = 249 ∧ scale 9999 = 749 ∧ scale 10013 = 751 ∧ scale 14999 = 1499 ∧ scale 19999 = 2499
#guard scale 20020 = 2505 ∧ scale 123457 = 28364 ∧ scale 1234567 = 317870 ∧ scale 1000003 = 247500 ∧ scale 1000020 = 247506

end JoGlobal.Residence
