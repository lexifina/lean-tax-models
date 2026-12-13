import InTax.Basic
import TaxKernel.Global
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# IN: a non-resident adult (`household.adults[0].resident = false`), tax year 2026-27 (key 2026) (G-gfr2-IN)

The model computes every household as resident. The Income-tax Act 2025 (Gazette 21 August 2025, held as
`exchange/law/IN/income_tax_act_2025_official.pdf`) treats a non-resident individual otherwise:
* s. 156 (1): the rebate (60,000 up to a total income of 12 lakh, with marginal relief) is for "An assesse, being an
  individual resident in India": no rebate for a non-resident.
* s. 207 (1): "The income-tax payable on the total income of a non-resident (not being a company) ... which includes
  any income specified in the column B of the Table below, shall be the aggregate of income-tax computed at the rate
  specified in the column C": Table item 1 "Dividend [other than dividends specified against serial number 2]. 20%";
  item 8 "Total income as reduced by income referred to against serial numbers 1 to 7. Rates in force." Interest on
  rupee bank deposits is not in items 3-7: it stays in item 8 with salary and house property.
* Everything else as for a resident and as the model applies it: s. 202 new-regime rates (`InTax.sched`), salary
  standard deduction 75,000 (s. 19 (1) Table 2 (a)), house property at 70 % of the rent, cess 4 % of tax and surcharge
  (Finance Act 2026 s. 3 (15)), the payable rounded to the nearest 10 rupees (s. 516).

Scope (anything else is computed as before): one adult stated non-resident, no children, total income up to
5,000,000 (no surcharge; above it the 15 % surcharge cap on dividends and marginal relief are not implemented), wages
and the household's dividends, interest and rent (aggregates or `incomes` records of those kinds) only, no
self-employment, pension, capital gains, disposals, charitable or pension contributions; income from abroad
(`foreign`, or `payerResident: false`) is outside a non-resident's total income and is not charged. The resident
income tax lines (1100) the model computed are reversed in one line and the non-resident charges added.
-/

namespace InGlobal.Residence
open TaxKernel TaxKernel.Global Lean

def adult0 (hh : Json) : Json := (TaxKernel.K.«adults».arr hh).toList.getD 0 Json.null

def nonResAdult (hh : Json) : Bool :=
  (TaxKernel.K.«adults».arr hh).size == 1 && !(TaxKernel.K.«resident».bool (adult0 hh) true)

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

/-- (dividends, interest, rent) from India. -/
def amounts (g : CanonGlobal) : Int × Int × Int :=
  let h := g.household
  let rs := (incomeRecs g).toList.filter (fun j => !foreignRec j)
  let sumK := fun (k : String) => isum ((rs.filter (fun j => kindOf j == k)).map (fun j => pos (TaxKernel.K.«amount».int j)))
  ((if foreignRec (payerFacts g "dividends") then 0 else pos h.dividends) + sumK "dividend",
   (if foreignRec (payerFacts g "interest") then 0 else pos h.interest) + sumK "interest",
   pos h.rentalIncome + sumK "rent")

/-- (income under item 8, dividends under item 1). -/
def parts (g : CanonGlobal) : Int × Int :=
  let w := pos (TaxKernel.K.«wages».int (adult0 g.household.raw))
  let (d, i, r) := amounts g
  (w - min w 75000 + i + r * 7 / 10, d)

def inScope (g : CanonGlobal) : Bool :=
  let h := g.household.raw
  let a := adult0 h
  let (n, d) := parts g
  g.entity == .household && nonResAdult h && (TaxKernel.K.«children».arr h).size == 0 &&
    TaxKernel.K.«selfEmployment».int a == 0 && TaxKernel.K.«pension».int a == 0 && g.household.capitalGains == 0 &&
    TaxKernel.K.«charitable».int h == 0 && TaxKernel.K.«pensionContributions».int h == 0 && g.disposals.isEmpty &&
    (incomeRecs g).all (fun j => ["dividend", "interest", "rent"].contains (kindOf j)) &&
    n + d ≤ 5000000

/-- (income tax, cess) with the payable rounded to 10 rupees (s. 516), cess booked as computed. -/
def nrTax (g : CanonGlobal) : Int × Int :=
  let (n, d) := parts g
  let it := InTax.cumAt InTax.sched n + d * 20 / 100
  let ce := it * 4 / 100
  (InTax.round10 (it + ce) - ce, ce)

def nrCharges (g : CanonGlobal) : List Charge :=
  let (n, d) := parts g
  let (it, ce) := nrTax g
  [flatCharge .pit "Income-tax, non-resident (dividends 20 % under s. 207; other income at the s. 202 rates; no s. 156 rebate)" it
     (base := n + d) (statute := "Income-tax Act 2025 ss. 156 (1), 202, 207 (1) Table items 1 and 8, 516"),
   flatCharge .pit "Health and Education Cess 4 % (non-resident)" ce (base := it) (statute := "Finance Act 2026 s. 3 (15)")]

def family (y : Nat) : Family :=
  { name := "non-resident individual (Income-tax Act 2025 ss. 156, 207)", covers := [],
    run := fun _ g prev =>
      if y < 2026 || !inScope g then [] else
      let resIT := isum ((prev.filter (·.oecd == .pit)).map (·.due))
      [flatCharge .pit "Income-tax and cess computed as for a resident, not charged to a non-resident" (-resIT)
         (statute := "Income-tax Act 2025 ss. 156 (1), 207 (1)")] ++ nrCharges g }

def withNR (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++ [family (m.year)] }

def dated (d : DatedModel) : DatedModel := { d with base := withNR d.base, years := d.years.map withNR }

end InGlobal.Residence

-- B8 statute tests: begin
/- B8 (wrong-number detection): a non-resident individual in 2026 (Income-tax Act 2025, law/in_egazette_265620_income_tax_act_2025_2025-08-21.txt):
wages 1075000 less the s. 19 standard deduction 75000, rent 200000 less 30 % (s. 22 (1) (a)) = 140000 -> item 8 income
1140000 at the s. 202 rates: 5 % of 400000 = 20000 + 10 % of 340000 = 34000 -> 54000; s. 207 (1) Table item 1 dividends
100000 at 20 % = 20000; no s. 156 rebate (residents only): 74000; Finance Act 2026 s. 3 (15) cess 4 % = 2960; payable
76960 (already a multiple of ten, s. 516). The 2026 family reverses the resident computation (nothing before it here)
and books these two amounts. -/
-- provenance: statute (Income-tax Act 2025 ss. 19, 22 (1) (a), 156, 202, 207 (1) Table items 1 and 8, 516; Finance Act 2026 s. 3 (15), law/in_egazette_265620_income_tax_act_2025_2025-08-21.txt, law/in_egazette_271439_finance_act_2026_2026-03-30.txt)
#guard (match Lean.Json.parse "{\"id\":\"n\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40,\"resident\":false,\"wages\":1075000}],\"dividends\":100000,\"rentalIncome\":200000}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => InGlobal.Residence.inScope g && InGlobal.Residence.nrTax g == (74000, 2960) &&
        ((InGlobal.Residence.family 2026).run [] g []).map (·.due) == [0, 74000, 2960]
    | .error _ => false) | .error _ => false)
-- B8 statute tests: end
