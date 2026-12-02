import BaTax.Params

/-!
# Federation of BiH 2025: income tax on employment, rent; employee contributions

* Employment income (član 10) is the gross pay; the employee's compulsory contributions are deducted (član 11).
* The personal deduction (član 24): 3 600 KM, plus 0,5 × 3 600 for a dependent spouse (spouse's income not above
  3 600: član 24 (3)), and 0,5 / 0,7 / 0,9 × 3 600 for the first / second / third and further child. When both parents
  support the children the child deductions are shared equally (član 24 (4) "ravnomjerno se raspoređuje").
* Dividends are not income (član 5-6: "prihodi na osnovu učešća u raspodjeli dobiti ... (dividende ili udjeli)"), and
  interest on bank savings/accounts and state bonds is exempt under PIT Article 6(11): “prihode na osnovu kamate na štednju u bankama, štedionicama ... i kamate na državne obveznice”; loan interest is a separate class under Article 22(1)(1) (“kamata od zajmova”) and is not represented by the aggregate input.
* Rent of immovable property: 10 % of 70 % of the rent (član 21 (2), withholding final under član 31).
-/

namespace BaTax
open TaxKernel

def contrib (w : Int) : Int :=
  if w ≤ 0 then 0 else
  divR .halfUp (w * pio) BP + divR .halfUp (w * health) BP + divR .halfUp (w * unemployment) BP

/-- Child deduction amounts by rank (thousandths of the basic deduction), for `n` children. -/
def childDed (n : Nat) : Int :=
  divR .halfUp (basicDeduction * perChildByRank childFactors n) 1000

def taxOf (base : Int) : Int := divR .halfUp (schedule.ticks (pos base)) BP

structure Person where
  wage : Int
  contrib : Int
  ded : Int
  taxable : Int
  tax : Int

def person (w se ded : Int) : Person :=
  let k := contrib w
  let taxable := pos (w - k + se - ded)
  { wage := w, contrib := k, ded, taxable, tax := taxOf taxable }

def out (c : Canon) : Out :=
  -- Article 24 (5) defines children by support, with no age cutoff; the household contract lists dependent children.
  let kids := c.nChildren
  let cd := childDed kids
  let as := c.adults
  let incomes := as.map fun a => pos (a.wages - contrib a.wages) + a.selfEmployment
  let earners := (incomes.filter (· > 0)).length
  -- Article 24 (4) allocates equally among supporters unless they agree otherwise.
  -- No agreement or share input is available, so the statutory equal default is modelled.

  -- Article 24(2): “mogu odbiti”; explicit false means no dependent deduction is claimed.
  -- FMF PIT Act consolidation through SN FBiH 65/13, held 2026-11-26; https://www.fmf.gov.ba/Content/Open/102395?n=Zakon_o_porezu_na_dohodak.pdf; SHA-256 65a991eeb42b77c95a4dd1dfb2188451c1241b9056af066f4b95e2eadd582cfc.
  let claimFamilyDeduction := (c.bool? "baDependantDeductionClaimed").getD true
  let dedFor := fun (share : Nat) (i : Nat) =>
    let own := incomes.getD i 0
    let other := incomes.getD (1 - i) 0
    let spouse := if claimFamilyDeduction && c.married && as.length == 2 && other ≤ basicDeduction && own > 0 then
      divR .halfUp (basicDeduction * spouseFactor) 1000 else 0
    let child := if !claimFamilyDeduction then 0 else if own ≤ 0 && earners > 0 then 0 else
      if earners == 2 then
        (if share == 0 then (if i == 0 then half1 cd else half2 cd) else if share == i + 1 then cd else 0)
      else cd
    basicDeduction + spouse + child
  let options := [0].map fun s => (as.zipIdx).map fun (a, i) => person a.wages a.selfEmployment (dedFor s i)
  let ps := options.foldl (fun best o => if sumInts (o.map (·.tax)) < sumInts (best.map (·.tax)) then o else best)
    (options.headD [])
  -- član 32 (1): the monthly advance on rent is set without the personal deduction ("ne uzima se u obzir lični odbitak");
  -- rent is not a final withholding (član 36 (5) lists none for it), so it is in the annual return, where član 24 (1)
  -- takes the deduction off "ukupan iznos ostvarenog dohotka": the part of the first adult's deduction that pay and
  -- business income leave unused is taken off the rent less the 30 % costs.
  let unusedDed := match ps, c.adults with
    | p :: _, a :: _ => pos (p.ded - pos (p.wage - p.contrib + a.selfEmployment))
    | _, _ => 0
  let rentT := divR .halfUp (pos (divR .halfUp (pos c.rentalIncome * (BP - rentCostRate)) BP - unusedDed) * rate) BP
  let empT := sumInts (ps.map (·.tax))
  let region := (c.str? "region").getD "federation"
  let unsup :=
    (if region != "federation" && region != "fbih" then ["region: only the Federation of BiH is modelled; Republika Srpska and Brčko District laws not modelled"] else []) ++
    (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: taken as net income (član 12-16); the self-employed's contributions not modelled"] else []) ++
    (if c.adults.any (·.pension != 0) then ["pension: treatment of pensions not modelled"] else []) ++
    (if c.capitalGains != 0 then ["capitalGains: not modelled"] else []) ++
    (if c.interest != 0 then ["interest: aggregate input is treated as exempt bank savings/account or state-bond interest (član 6(11)); loan interest (član 22(1)(1), “kamata od zajmova”) is a separate class the aggregate input cannot distinguish; the Article 33(1) withholding is not modelled"] else []) ++
    ["contributions: the minimum base (Zakon o doprinosima član 7, the lowest wage) is not applied to low pay"]
  Out.make c "BA" "BAM" (empT + rentT) (employeeSocial := sumInts (ps.map (·.contrib)))
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (·.taxable))), Out.d "personalDeductions" (sumInts (ps.map (·.ded))),
                Out.d "rentTax" rentT, Out.d "dividendsNotIncome" (pos c.dividends),
                Out.dStr "note" "Federation of BiH (entity default): 10 % on pay less 31 % employee contributions and the personal deduction 3 600 KM + family factors"])
    (unsupported := unsup)

def country : Country :=
  { code := "BA", name := "Bosnia and Herzegovina: Federation of BiH (porez na dohodak, doprinosi)", currency := "BAM",
    year := "2025", compute := out }

end BaTax
