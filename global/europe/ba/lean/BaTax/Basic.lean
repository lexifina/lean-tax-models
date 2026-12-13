import BaTax.Params
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Federation of BiH 2025: income tax on employment, rent; employee contributions

* Employment income (član 10) is the gross pay; the employee's compulsory contributions are deducted (član 11).
* The personal deduction (član 24): 3 600 KM, plus 0,5 × 3 600 for a dependent spouse (spouse's income not above
  3 600: član 24 (3)), and 0,5 / 0,7 / 0,9 × 3 600 for the first / second / third and further child. Only a person
  with income above 3 600 KM is counted as a supporter (član 24 (1), (3), (6)); when two supporters share child
  deductions, equal allocation is the default unless they agree otherwise (član 24 (4)).
* Dividends are not income (član 5-6: "prihodi na osnovu učešća u raspodjeli dobiti ... (dividende ili udjeli)"), and
  interest on bank savings/accounts and state bonds is exempt under PIT Article 6(11): “prihode na osnovu kamate na štednju u bankama, štedionicama ... i kamate na državne obveznice”; loan interest is a separate class under Article 22(1)(1) (“kamata od zajmova”) and is not represented by the aggregate input.
* Rent of immovable property: 10 % of 70 % of the rent (član 21 (2), withholding final under član 31).
-/

namespace BaTax
open TaxKernel

/-- Zakon o doprinosima FBiH član 7 (1) (consolidated text with SN FBiH 33/25, applied from 1 July 2025): "osnovica za
obračun doprinosa ne može biti niža od najniže plaće utvrđene posebnim propisom"; (2): for a worker "zaposlen na nepuno
radno vrijeme do četiri sata ili manje" the base "ne može biti niža od 50% iznosa najniže plaće". The lowest wage is set
net: 1 000 KM a month for 2025, 1 027 KM for 2026 (Odluka Vlade FBiH 1930/2025 of 30.12.2025); its gross for a worker
with the basic deduction of 300 KM a month: net = 0,69 g − 10 % × (0,69 g − 300), so g = (net − 30) / 0,621: 1 562,00 KM
(2025) and 1 605,48 KM (2026). A low annual wage does not say whether the work is part-time or part-year, so the floor
is applied only where the adult states it: `fullTime` true or `weeklyHours` (20 or less = four hours a day or less:
half the floor), with `monthsWorked` (1-12, default 12). 2026: the floor for the months worked; 2025: only a full year
is read, the second half-year floored (6 months). -/
def contribBase (year : Nat) (adult : Lean.Json) (w : Int) : Int :=
  let hours := TaxKernel.K.«weeklyHours».int adult
  let stated := TaxKernel.K.«fullTime».bool adult || hours > 0
  if w ≤ 0 || !stated then w else
  let half := !TaxKernel.K.«fullTime».bool adult && hours ≤ 20
  let m0 := TaxKernel.K.«monthsWorked».int adult
  let m : Int := if m0 ≥ 1 && m0 ≤ 12 then m0 else 12
  -- cents of the monthly gross floor
  let f (c : Int) : Int := if half then c / 2 else c
  if year ≥ 2026 then max w (divR .halfUp (f 160548 * m) 100)
  else if year == 2025 && m == 12 then (w - w / 2) + max (w / 2) (divR .halfUp (f 156200 * 6) 100)
  else w

/- 2026 floor: net 1.027,00 KM (Odluka Vlade FBiH, « neto iznosu od 1.027,00 KM »), gross (1 027 - 30) / 0,621 = 1 605,48.
   Full time, 12 months, pay 10 000: max(10 000, 1 605,48 x 12 = 19 265,76 -> 19 266) = 19 266. 20 hours a week (čl. 7 (2),
   50 %): 802,74 x 12 = 9 632,88 -> 9 633 above pay 5 000. Full time 7 months: 1 605,48 x 7 = 11 238,36 -> 11 238. -/
-- provenance: statute (Zakon o doprinosima FBiH čl. 7 (1), (2) « 50% iznosa najniže plaće »; najniža neto plaća 2026 « 1.027,00 KM »)
#guard contribBase 2026 (Lean.Json.mkObj [("fullTime", true)]) 10000 == 19266
#guard contribBase 2026 (Lean.Json.mkObj [("weeklyHours", (20 : Int))]) 5000 == 9633
#guard contribBase 2026 (Lean.Json.mkObj [("fullTime", true), ("monthsWorked", (7 : Int))]) 5000 == 11238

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

def person (w se ded : Int) (base : Int := -1) : Person :=
  let k := contrib (if base < 0 then w else base)
  let taxable := pos (w - k + se - ded)
  { wage := w, contrib := k, ded, taxable, tax := taxOf taxable }

def out (c : HouseholdLine) : Out :=
  -- Article 24 (5) defines children by support, with no age cutoff; the household contract lists dependent children.
  let kids := c.nChildren
  let cd := childDed kids
  let as := c.adults
  let baseOf := fun (i : Nat) (w : Int) => contribBase c.year ((TaxKernel.K.«adults».arr c.raw)[i]?.getD Lean.Json.null) w
  let incomes := as.zipIdx.map fun (a, i) => pos (a.wages - contrib (baseOf i a.wages)) + a.selfEmployment
  -- Zakon o porezu na dohodak FBiH (SN FBiH 10/08, 9/10, 44/11, 7/13, 65/13; in force 2025 and 2026;
  -- official FMF PDF 2024-09-30: https://www.fmf.gov.ba/Content/Open/102395?n=Zakon_o_porezu_na_dohodak.pdf,
  -- SHA-256 65a991eeb42b77c95a4dd1dfb2188451c1241b9056af066f4b95e2eadd582cfc):
  -- * Član 24(1) & (6): basic deduction 3,600 KM "za porezni period za koji postoji obaveza plaćanja poreza",
  --   and unused deductions cannot be carried forward ("neiskorišteni odbici se ne mogu prenositi").
  -- * Član 24(2): "mogu odbiti"; explicit false on `baDependantDeductionClaimed` means no dependent deduction is claimed.
  -- * Član 24(3): "Izdržavanim članovima uže porodice i izdržavanom djecom iz stava (2) ovog člana smatraju se fizička
  --   lica čiji dohodak i drugi prihodi koji se, u smislu ovog Zakona, ne smatraju dohotkom, u godini za koju se utvrđuje
  --   porez na dohodak ne prelaze iznos osnovnog ličnog odbitka iz stava (1) ovog člana."
  --   A person whose income does not exceed basicDeduction (3,600 KM) is a dependent and has no tax liability above
  --   their own basic deduction, so they are not counted as a second child supporter.
  -- * Član 24(4): "Ako više lica izdržava istog člana ili članove uže porodice i djecu, lični odbitak za ta lica
  --   ravnomjerno se raspoređuje na sva lica koja te članove izdržavaju, osim ako se ne dogovore drugačije."
  --   Equal allocation (share = 0) is evaluated first (kept on ties); single-supporter allocations (share = 1, 2)
  --   reflect agreement among supporters when equal splitting leaves part of the deduction unused.
  -- Conditions: income ≤ 3,600 KM (modelled via employment+selfEmployment; non-taxable receipts not modelled);
  -- residency (modelled via FBiH resident scope); claim election (input flag `baDependantDeductionClaimed`, default true);
  -- allocation agreement (modelled across [0, 1, 2] with equal split default on ties).
  let supporters := (incomes.filter (· > basicDeduction)).length
  let claimFamilyDeduction := (c.bool? "baDependantDeductionClaimed").getD true
  let dedFor := fun (share : Nat) (i : Nat) =>
    let own := incomes.getD i 0
    let other := incomes.getD (1 - i) 0
    let spouse := if claimFamilyDeduction && c.married && as.length == 2 && other ≤ basicDeduction && own > 0 then
      divR .halfUp (basicDeduction * spouseFactor) 1000 else 0
    let child := if !claimFamilyDeduction then 0 else if own ≤ basicDeduction && supporters > 0 then 0 else
      if supporters == 2 then
        (if share == 0 then (if i == 0 then half1 cd else half2 cd) else if share == i + 1 then cd else 0)
      else cd
    basicDeduction + spouse + child
  let options := (if supporters == 2 then [0, 1, 2] else [0]).map fun s =>
    (as.zipIdx).map fun (a, i) => person a.wages a.selfEmployment (dedFor s i) (baseOf i a.wages)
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
    ["contributions: the minimum base (Zakon o doprinosima član 7 (1)-(2): the lowest wage, half of it for four hours or less) is applied where the adult states fullTime or weeklyHours (and monthsWorked); a low wage without them is taken as paid for the time worked"]
  Out.make c "BA" "BAM" (empT + rentT) (employeeSocial := sumInts (ps.map (·.contrib)))
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (·.taxable))), Out.d "personalDeductions" (sumInts (ps.map (·.ded))),
                Out.d "rentTax" rentT, Out.d "dividendsNotIncome" (pos c.dividends),
                Out.dStr "note" "Federation of BiH (entity default): 10 % on pay less 31 % employee contributions and the personal deduction 3 600 KM + family factors"])
    (unsupported := unsup)

def country : Country :=
  { code := "BA", name := "Bosnia and Herzegovina: Federation of BiH (porez na dohodak, doprinosi)", currency := "BAM",
    year := "2025", compute := out }

end BaTax

-- B6 statute tests: begin (KM, FBiH, 2026 lines; each relief isolated as a difference of income tax between households that differ only in its condition; expected values by arithmetic from the anchored values (BaTax/Anchors.lean) and the quoted Zakon o porezu na dohodak FBiH articles; not the model's output)
/- Član 24 (2)-(3): a supported spouse whose own income does not exceed the basic deduction (3 600) adds 0,5 x 3 600 =
   1 800 to the supporter's deduction; tax 10 % (član 23): 180 less. Wages 30 000, married, spouse without income. -/
-- provenance: statute (Zakon o porezu na dohodak FBiH član 24 (2), factor 0,5, via anchor anchor_BaTax_spouseFactor; član 23 10 %)
#guard (BaTax.out { id := "b", year := 2026, adults := [{ wages := 30000 }] }).incomeTax - (BaTax.out { id := "b", year := 2026, married := true, adults := [{ wages := 30000 }, { wages := 0 }] }).incomeTax == 180
/- Član 32, 24 (1): rent less 30 % of costs is taxed at 10 % once the deductions are used up by pay. Wages 30 000 plus
   rent 10 000: 10 % x 7 000 = 700 more tax; rent 20 000: 1 400. -/
-- provenance: statute (Zakon o porezu na dohodak FBiH član 32 30 % costs, via anchor anchor_BaTax_rentCostRate; član 23 10 %)
#guard (BaTax.out { id := "b", year := 2026, adults := [{ wages := 30000 }], rentalIncome := 10000 }).incomeTax - (BaTax.out { id := "b", year := 2026, adults := [{ wages := 30000 }] }).incomeTax == 700
#guard (BaTax.out { id := "b", year := 2026, adults := [{ wages := 30000 }], rentalIncome := 20000 }).incomeTax - (BaTax.out { id := "b", year := 2026, adults := [{ wages := 30000 }] }).incomeTax == 1400
-- B6 statute tests: end
