import TaxKernel.Global
import TaxKernel.Global2

/-!
# MY: a non-resident adult (`resident: false` or `taxResident: false`), 2025 and 2026 keys (G-gfr2b-MY)

The model computes the household on the resident scale with reliefs; `resident: false` changed nothing, and
`taxResident: false` (the CXX concept layer) charged 30 % on the wages only, leaving the rent untaxed. The Income Tax
Act 1967 (Act 53, online consolidation, read 2026-11-30) charges a
non-resident individual:
* Schedule 1, Part I, paragraph 1A: "Except where paragraph 2 provides otherwise, income tax shall be charged for a year
  of assessment on the chargeable income of a person (other than a company) not resident for the basis year for that
  year of assessment at the rate of 30 per cent on every ringgit of the chargeable income." Personal reliefs
  (ss. 46 to 49) and the s. 6A rebates are for resident individuals: chargeable income is employment and rental income.
* Schedule 6, paragraph 33: exempt "Income of any person not resident in Malaysia ... in respect of interest derived
  from Malaysia ... and paid or credited by any person ... carrying on banking business or Islamic banking business in
  Malaysia and licensed ..."; paragraph 12B (2): dividends of RM100,000 or less paid to an individual are disregarded,
  for residents and non-residents alike.

Scope (anything else is computed as before): one adult stated non-resident, no children, wages and the household's
dividends (RM100,000 or less), interest paid by a bank (or no payer named) and rent (aggregates or `incomes` records
of those kinds) only, no self-employment, pension, capital gains, disposals, charitable or pension contributions; a
record paid from abroad is not charged. Rent is taken as the model takes it. The resident income tax lines (1100) are
reversed in one line and the 30 % charge added; EPF and SOCSO are unchanged.
-/

namespace MyGlobal.Residence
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

def sumK (g : CanonGlobal) (k : String) : Int :=
  isum (((incomeRecs g).toList.filter (fun j => kindOf j == k && !foreignRec j)).map (fun j => pos (intField j "amount")))

def inScope (g : CanonGlobal) : Bool :=
  let h := g.household.raw
  let a := adult0 h
  g.entity == .household && nonResAdult h && (arrField h "children").size == 0 &&
    intField a "selfEmployment" == 0 && intField a "pension" == 0 && g.household.capitalGains == 0 &&
    intField h "charitable" == 0 && intField h "pensionContributions" == 0 && g.disposals.isEmpty &&
    bankOrNone (strField (payerFacts g "interest") "payer") &&
    decide (pos g.household.dividends + sumK g "dividend" ≤ 100000) &&
    (incomeRecs g).all (fun j => ["dividend", "interest", "rent"].contains (kindOf j) &&
      (kindOf j != "interest" || bankOrNone (strField j "payer")))

def nrCharge (g : CanonGlobal) : Charge :=
  let w := pos (intField (adult0 g.household.raw) "wages")
  let r := pos g.household.rentalIncome + sumK g "rent"
  flatCharge .pit "Income tax on the chargeable income of a non-resident individual (30 %): employment and rent"
    (divR .down (3000 * (w + r)) BP) (base := w + r)
    (statute := "Income Tax Act 1967 Sch. 1 Pt. I para. 1A; Sch. 6 paras. 12B (2), 33 (dividends, bank interest exempt)")

def family : TaxKernel.Global.Family :=
  { name := "non-resident individual (Income Tax Act 1967 Sch. 1 Pt. I para. 1A)", covers := [],
    run := fun _ g prev =>
      if !inScope g then [] else
      let resIT := isum ((prev.filter (·.oecd == .pit)).map (·.due))
      [flatCharge .pit "Income tax computed for a resident, not charged to a non-resident" (-resIT)
         (statute := "Income Tax Act 1967 ss. 6A, 46; Sch. 1 Pt. I para. 1A"), nrCharge g] }

def withNR (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [family] }

def dated (d : DatedModel) : DatedModel := { d with base := withNR d.base, years := d.years.map withNR }

end MyGlobal.Residence
