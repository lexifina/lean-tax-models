import SgGlobal.Y2026.Pit
import TaxKernel.Global
import TaxKernel.Global2

/-!
# SG: a non-resident adult (`resident: false` or `taxResident: false`), 2025 and 2026 keys (G-gfr2b-SG)

The model computes the household on the resident scale with reliefs; `resident: false` changed nothing, and
`taxResident: false` (the CXX concept layer) replaced the income tax by 15 % of the wages, leaving the rent untaxed.
The Income Tax Act 1947 (2020 Rev. Ed., consolidation in force from 1 November 2024, held
read 2026-11-30) charges a non-resident individual:
* s. 43 (1) (b) (ii): "every individual not resident in Singapore — ... for the year of assessment 2024 and subsequent
  years of assessment, tax at the rate of 24% on every dollar of the chargeable income thereof"; no personal reliefs
  (s. 39 reliefs are for resident individuals).
* s. 40B (2) (a), (b): for a non-resident employee, the rate is reduced to 15 % on the part of the chargeable income
  attributable to the employment (all of it when employment is the only source); s. 40B (3): "The relief ... must be so
  limited that the tax payable in respect of such income must not be less than that which would be payable by a
  resident of Singapore in the same circumstances" (read as the resident scale on the employment income, no reliefs).
* s. 13 (1) (t): exempt "the income derived ... from interest on moneys held on deposit in an approved bank in
  Singapore by — (i) a non‑resident individual"; s. 13 (1) (za): dividends paid by a company resident in Singapore are
  exempt (one-tier), for residents and non-residents alike.

Scope (anything else is computed as before): one adult stated non-resident, no children, wages and the household's
dividends, interest and rent (aggregates or `incomes` records of those kinds) only, interest paid by a bank (or no
payer named), no self-employment, pension, SRS withdrawal, capital gains, disposals, charitable or pension
contributions; a record paid from abroad is not charged. Rent is taken net, as the model takes it. The resident income
tax lines (1100) are reversed in one line and the non-resident charges added; CPF follows citizenship and permanent
residence, not tax residence, and is unchanged.
-/

namespace SgGlobal.Residence
open TaxKernel TaxKernel.Global Lean

def adult0 (hh : Json) : Json := (arrField hh "adults").toList.getD 0 Json.null

/-- One adult, stated non-resident (`resident: false`, or `taxResident: false` as the CXX concept layer names it). -/
def nonResAdult (hh : Json) : Bool :=
  (arrField hh "adults").size == 1 &&
    (!(boolField (adult0 hh) "resident" true) || !(boolField (adult0 hh) "taxResident" true))

def incomeRecs (g : CanonGlobal) : Array Json :=
  if (arrField g.raw "incomes").size > 0 then arrField g.raw "incomes" else arrField g.household.raw "incomes"

def kindOf (j : Json) : String :=
  match strField j "kind" with
  | "dividends" => "dividend" | "rentalIncome" => "rent" | s => s

def foreignRec (j : Json) : Bool := boolField j "foreign" false || !(boolField j "payerResident" true)

def payerFacts (g : CanonGlobal) (k : String) : Json :=
  match g.raw.getObjVal? "incomePayers" with
  | .ok o => (match o.getObjVal? k with | .ok f => f | _ => Json.null)
  | _ => Json.null

def bankOrNone (p : String) : Bool := p == "" || p == "bank"

def inScope (g : CanonGlobal) : Bool :=
  let h := g.household.raw
  let a := adult0 h
  g.entity == .household && nonResAdult h && (arrField h "children").size == 0 &&
    intField a "selfEmployment" == 0 && intField a "pension" == 0 && intField a "srsTaxableWithdrawal" == 0 &&
    g.household.capitalGains == 0 && intField h "charitable" == 0 && intField h "pensionContributions" == 0 &&
    g.disposals.isEmpty && bankOrNone (strField (payerFacts g "interest") "payer") &&
    (incomeRecs g).all (fun j => ["dividend", "interest", "rent"].contains (kindOf j) &&
      (kindOf j != "interest" || bankOrNone (strField j "payer")))

/-- Rent from Singapore (aggregate plus records not paid from abroad). -/
def rent (g : CanonGlobal) : Int :=
  pos g.household.rentalIncome +
    isum (((incomeRecs g).toList.filter (fun j => kindOf j == "rent" && !foreignRec j)).map (fun j => pos (intField j "amount")))

/-- s. 40B (2), (3): 15 % of the employment income, not less than the resident scale on it. -/
def employmentTax (e : Int) : Int := max (divR .down (1500 * pos e) BP) (SgTax26.personTax e 0)

def nrCharges (g : CanonGlobal) : List Charge :=
  let e := pos (intField (adult0 g.household.raw) "wages")
  let r := rent g
  [flatCharge .pit "Income tax on employment income, non-resident (15 % or the resident scale, whichever is higher)"
     (employmentTax e) (base := e) (statute := "Income Tax Act 1947 s. 40B (2), (3); s. 43 (1) (b) (ii)"),
   flatCharge .pit "Income tax on other chargeable income (rent), non-resident individual (24 %)" (divR .down (2400 * r) BP)
     (base := r) (statute := "Income Tax Act 1947 s. 43 (1) (b) (ii); s. 13 (1) (t), (za) (bank interest, dividends exempt)")]

def family : TaxKernel.Global.Family :=
  { name := "non-resident individual (Income Tax Act 1947 ss. 40B, 43 (1) (b))", covers := [],
    run := fun _ g prev =>
      if !inScope g then [] else
      let resIT := isum ((prev.filter (·.oecd == .pit)).map (·.due))
      [flatCharge .pit "Income tax computed for a resident, not charged to a non-resident" (-resIT)
         (statute := "Income Tax Act 1947 ss. 39, 40B, 43 (1) (b)")] ++ nrCharges g }

def withNR (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [family] }

def dated (d : DatedModel) : DatedModel := { d with base := withNR d.base, years := d.years.map withNR }

#guard employmentTax 88800 == 13320 && employmentTax 2000000 == SgTax26.personTax 2000000 0

end SgGlobal.Residence
