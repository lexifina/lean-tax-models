import UsGlobal.Model
import TaxCode.Individual.C.CapitalGains
import UsGlobal.Y2026.Pit.TaxCode.Individual.C.CapitalGains
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# US: a nonresident alien adult (`household.adults[0].resident = false`), 2025 and 2026 keys (G-gfr2-US)

The Form 1040 model computes every household as resident. For a nonresident alien the Code charges otherwise
(26 U.S.C., text as in force for taxable years 2025 and 2026; govinfo.gov, uscode, read 2026-11-30):
* § 871 (b) (1): wages for services performed in the United States are effectively connected income, "taxable as
  provided in section 1 or 55"; § 63 (c) (6) (B): "In the case of— ... (B) a nonresident alien individual, ... the
  standard deduction shall be zero." Single schedule (no joint return or head of household for a nonresident alien).
* § 871 (a) (1) (A): "there is hereby imposed for each taxable year a tax of 30 percent of the amount received from
  sources within the United States by a nonresident alien individual as— (A) interest ..., dividends, rents, ..." on
  gross amounts not effectively connected (no § 871 (d) election is entered).
* § 871 (i) (1), (2) (A): "No tax shall be imposed under paragraph (1)(A) ... on ... (A) Interest on deposits, if such
  interest is not effectively connected with the conduct of a trade or business within the United States." Interest
  paid by a bank, or with no payer named (the household aggregate's default), is read as deposit interest.
* § 1411 (e) (1): the net investment income tax "shall not apply to a nonresident alien".
* § 3101 (b) (2): Additional Medicare tax, 0.9 % of wages above 200,000 (single), applies to a nonresident alien too.

Scope (anything else is computed as before): one adult stated non-resident, no children, wages and the household's
dividends, interest and rent (aggregates or `incomes` records of those kinds) only, no self-employment, pension,
capital gains, disposals, charitable or pension contributions. Income from a payer stated foreign or non-resident is
not US-source and not charged. The resident income tax lines (1100) the model computed are reversed in one line and
the nonresident charges added; employee and employer contributions are unchanged (§ 3121 (b) (19) exempts only
F, J, M and Q visa holders, not entered). AMT (§ 55) is not computed: on wages alone with no preference items the
regular tax exceeds it. State and local income tax lines are kept as computed (the state models tax the
wages as earned in the state; the state-source allocation is noted as not modelled where a state needs it).
-/

namespace UsGlobal.Residence
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .halfUp (bp * x) BP

def adult0 (hh : Json) : Json := (TaxKernel.K.«adults».arr hh).toList.getD 0 Json.null

/-- One adult, stated non-resident (`resident: false`, or `taxResident: false` as the CXX concept layer names it;
G-gfr2b-US, 2026-11-30). -/
def nonResAdult (hh : Json) : Bool :=
  (TaxKernel.K.«adults».arr hh).size == 1 &&
    (!(TaxKernel.K.«resident».bool (adult0 hh) true) || !(TaxKernel.K.«taxResident».bool (adult0 hh) true))

/-- The `incomes` records of the line (top level, else the household's). -/
def incomeRecs (g : CanonGlobal) : Array Json :=
  if (TaxKernel.K.«incomes».arr g.raw).size > 0 then TaxKernel.K.«incomes».arr g.raw else TaxKernel.K.«incomes».arr g.household.raw

def kindOf (j : Json) : String :=
  match TaxKernel.K.«kind».str j with
  | "dividends" => "dividend" | "rentalIncome" => "rent" | s => s

/-- Paid from abroad (not US-source): `foreign: true` or `payerResident: false`. -/
def foreignRec (j : Json) : Bool := TaxKernel.K.«foreign».bool j false || !(TaxKernel.K.«payerResident».bool j true)

def payerFacts (g : CanonGlobal) (k : String) : Json :=
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => (match o.getObjVal? k with | .ok f => f | _ => Json.null)
  | _ => Json.null

def inScope (g : CanonGlobal) : Bool :=
  let h := g.household.raw
  let a := adult0 h
  g.entity == .household && nonResAdult h && (TaxKernel.K.«children».arr h).size == 0 &&
    TaxKernel.K.«selfEmployment».int a == 0 && TaxKernel.K.«pension».int a == 0 && g.household.capitalGains == 0 &&
    TaxKernel.K.«charitable».int h == 0 && TaxKernel.K.«pensionContributions».int h == 0 && g.disposals.isEmpty &&
    (incomeRecs g).all (fun j => ["dividend", "interest", "rent"].contains (kindOf j))

/-- (US-source dividends, interest other than on deposits, rents) charged at 30 % under § 871 (a) (1) (A). -/
def fdap (g : CanonGlobal) : Int × Int × Int :=
  let h := g.household
  let divA := if foreignRec (payerFacts g "dividends") then 0 else pos h.dividends
  let ip := payerFacts g "interest"
  let pIA := TaxKernel.K.«payer».str ip
  let intA := if foreignRec ip || pIA == "" || pIA == "bank" then 0 else pos h.interest
  let rentA := pos h.rentalIncome
  let rs := (incomeRecs g).toList.filter (fun j => !foreignRec j)
  let sumK := fun (k : String) (keep : Json → Bool) =>
    isum ((rs.filter (fun j => kindOf j == k && keep j)).map (fun j => pos (TaxKernel.K.«amount».int j)))
  let divR' := sumK "dividend" (fun _ => true)
  let intR := sumK "interest" (fun j => let p := TaxKernel.K.«payer».str j; !(p == "" || p == "bank"))
  let rentR := sumK "rent" (fun _ => true)
  (divA + divR', intA + intR, rentA + rentR)

/-- § 1 tax on the wages (taxable income = wages: § 63 (c) (6) (B), no itemised deductions in scope), single. -/
def regTax (y : Nat) (ti : Int) : Int :=
  if y ≥ 2026 then TaxCode26.Individual.C.regularTax .single (pos ti) 0
  else TaxCode.Individual.C.regularTax .single (pos ti) 0

def nrCharges (y : Nat) (g : CanonGlobal) : List Charge :=
  let w := pos (TaxKernel.K.«wages».int (adult0 g.household.raw))
  let (d, i, r) := fdap g
  let st := "26 U.S.C. § 871 (a) (1) (A), (b) (1), (i) (2) (A); § 63 (c) (6) (B); § 1411 (e) (1); § 3101 (b) (2)"
  [flatCharge .pit "Income tax on effectively connected wages, nonresident alien (no standard deduction)" (regTax y w)
     (base := w) (statute := "26 U.S.C. § 871 (b) (1), § 1, § 63 (c) (6) (B)"),
   -- § 3101 (b) (2): the Additional Medicare tax stays in the resident line's employee contributions (2100),
   -- which this family does not reverse.
   flatCharge .pit "30 % tax on US-source dividends, rents and interest other than deposit interest (nonresident alien)"
     (pct 3000 (d + i + r)) (base := d + i + r) (statute := st)]

/-- Last family: for a nonresident alien in scope, the resident income tax lines are reversed and the § 871 charges added. -/
def family (y : Nat) : Family :=
  { name := "nonresident alien individual (26 U.S.C. § 871)", covers := [],
    run := fun _ g prev =>
      if !inScope g then [] else
      -- usbaws4 30 Nov: only the federal (central) lines are reversed; state and local income taxes on income earned
      -- in the state stay charged (e.g. K.S.A. 79-32,110(b) taxes every nonresident individual on Kansas-source income)
      let resIT := isum ((prev.filter (fun c => c.oecd == .pit && c.level == .central)).map (·.due))
      [flatCharge .pit "Income tax computed as for a resident, not charged to a nonresident alien" (-resIT)
         (statute := "26 U.S.C. § 871 (a), (b); § 63 (c) (6) (B); § 1411 (e) (1)")] ++ nrCharges y g }

def withNR (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++ [family (m.year.toNat?.getD 2025)] }

def dated (d : DatedModel) : DatedModel := { d with base := withNR d.base, years := d.years.map withNR }

end UsGlobal.Residence
