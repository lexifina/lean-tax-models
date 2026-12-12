import TaxKernel.Global
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# MY: a non-resident adult (`resident: false` or `taxResident: false`), 2025 and 2026 keys (G-gfr2b-MY)

The model computes the household on the resident scale with reliefs; `resident: false` changed nothing, and
`taxResident: false` (the CXX concept layer) charged 30 % on the wages only, leaving the rent untaxed. The Income Tax
Act 1967 (Act 53, online consolidation held `exchange/law/MY/my_ita1967_online_2026.pdf`, read 2026-11-30) charges a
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

def bankOrNone (p : String) : Bool := p == "" || p == "bank"

def sumK (g : CanonGlobal) (k : String) : Int :=
  isum (((incomeRecs g).toList.filter (fun j => kindOf j == k && !foreignRec j)).map (fun j => pos (TaxKernel.K.«amount».int j)))

def inScope (g : CanonGlobal) : Bool :=
  let h := g.household.raw
  let a := adult0 h
  g.entity == .household && nonResAdult h && (TaxKernel.K.«children».arr h).size == 0 &&
    TaxKernel.K.«selfEmployment».int a == 0 && TaxKernel.K.«pension».int a == 0 && g.household.capitalGains == 0 &&
    TaxKernel.K.«charitable».int h == 0 && TaxKernel.K.«pensionContributions».int h == 0 && g.disposals.isEmpty &&
    bankOrNone (TaxKernel.K.«payer».str (payerFacts g "interest")) &&
    decide (pos g.household.dividends + sumK g "dividend" ≤ 100000) &&
    (incomeRecs g).all (fun j => ["dividend", "interest", "rent"].contains (kindOf j) &&
      (kindOf j != "interest" || bankOrNone (TaxKernel.K.«payer».str j)))

def nrCharge (g : CanonGlobal) : Charge :=
  let w := pos (TaxKernel.K.«wages».int (adult0 g.household.raw))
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
