import XkTax.Params
import TaxKernel.Keys

/-!
# Kosovo 2025: annual personal income tax, employee pension contribution

Unit: the individual (05/L-028: each taxpayer's annual gross income). Gross income (neni 7) includes wages, rent,
interest and capital gains; dividends (neni 8 (1) 1.26) and pensions paid by the Government (neni 8 (1) 1.13) are
exempt. The employee's 5 % pension contribution is not taxable (05/L-116 neni 37.2). The withholding on wages (neni 38
(2)) applies the same rate table to the month; for equal monthly pay the annual table and the monthly withholding give
the same tax when the monthly amounts are 1/12 (the model uses the annual table, neni 6).

Unattributed household investment income is split equally between two adults (`half1`/`half2`); the law taxes the recipient.
-/

namespace XkTax
open TaxKernel

def pension (w : Int) : Int := if w ≤ 0 then 0 else divR .halfUp (w * pensionEmployee) BP

def taxOf (x : Int) : Int := divR .halfUp (schedule.ticks (pos x)) BP

structure Person where
  wage : Int
  contrib : Int
  rentNet : Int
  other : Int
  taxable : Int
  tax : Int

def mayHavePreretirementWages (age : Nat) : Bool := age ≤ 65

def person (age : Nat) (w se rent other : Int) : Person :=
  let p := if mayHavePreretirementWages age then pension w else 0
  let rn := pos rent - divR .halfUp (pos rent * rentLumpRate) BP
  let taxable := pos (w - p) + se + rn + other
  { wage := w, contrib := p, rentNet := rn, other, taxable, tax := taxOf taxable }

/-- 2 Dec 2026: Law 05/L-028 neni 43 par. 2.1 (Gazeta Zyrtare, ActID 11014, read 2 Dec 2026): a taxpayer with annual
gross business income up to 50.000 € who does not keep the books of neni 33 pays each quarter «tre për qind (3%) të të
ardhurave bruto nga tregtia, transporti, bujqësia» or «nëntë për qind (9%) të të ardhurave bruto nga shërbimet,
veprimtaritë profesionale, të zanatit, të argëtimit», «por jo më pak se tridhjetë e shtatë pikë pesë euro (37.5€) për
tre (3) mujor»; neni 48 par. 2.2: no annual return for that activity. Stated by `adults[].xkPresumptiveReceipts` (the
year's gross receipts, taken as four equal active quarters) and `adults[].xkPresumptiveActivity` ("trade" for the 3 %
class; otherwise services, 9 %). Absent key: nothing changes. Above 50.000 € the regime is not open and no tax is
booked here (the net income then belongs in selfEmployment). -/
def presumptiveTax (c : HouseholdLine) : Int :=
  let records := ((c.raw.getObjVal? TaxKernel.K.«adults».name).bind Lean.Json.getArr?).toOption.getD #[]
  sumInts (records.toList.map fun r =>
    let receipts := (r.getObjValAs? Int "xkPresumptiveReceipts").toOption.getD 0
    let trade := (r.getObjValAs? String "xkPresumptiveActivity").toOption == some "trade"
    if receipts ≤ 0 || receipts > 50000 then 0
    else max (divR .halfUp (receipts * (if trade then 300 else 900)) BP) 150)

def outWithReceipts (c : HouseholdLine) (ownedRent ownedInterest : Nat → Int)
    (postRetirementForeignWages : Nat → Int := fun _ => 0) : Out :=
  let n := c.adults.length
  let sh := fun (x : Int) (i : Nat) => if n == 2 then (if i == 0 then half1 x else half2 x) else (if i == 0 then x else 0)
  let ps := (c.adults.zipIdx).map fun (a, i) =>
    person a.age a.wages a.selfEmployment (sh c.rentalIncome i + ownedRent i)
      -- 2 Dec 2026: Law 05/L-028 neni 31 par. 10 with neni 26 par. 5 (Gazeta Zyrtare 22/2015): a capital loss is carried
      -- under neni 26, «vetëm për biznesin i cili ka krijuar humbje»; it does not reduce wages or other income.
      (sh (c.interest + pos c.capitalGains) i + ownedInterest i + postRetirementForeignWages i)
  let tax := sumInts (ps.map (·.tax)) + presumptiveTax c
  let unsup :=
    (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: taken as net income of a business keeping books (neni 33); the presumptive regime for gross up to 50 000 (neni 43) and the self-employed's pension contribution not modelled"] else []) ++
    (if c.adults.any (·.pension != 0) then ["pension: Government pensions are exempt (neni 8 (1) 1.13); pension-fund payments (neni 38 (4)) not modelled"] else []) ++
    (if c.charitable != 0 || c.pensionContributions != 0 then ["charitable/pensionContributions: neni 28 donations and voluntary pension contributions not modelled"] else []) ++
    ["Full-time pay below the minimum wage: employer pension contributions use the minimum wage and employee contributions use actual full-time pay (Law 04/L-101 art. 6(6)); the employer floor is not computed from annual payroll."]
  Out.make c "XK" "EUR" tax (employeeSocial := sumInts (ps.map (·.contrib)))
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (·.taxable))), Out.d "pensionContribution" (sumInts (ps.map (·.contrib))),
                Out.d "dividendsExempt" (pos c.dividends),
                Out.dStr "note" "05/L-028 neni 6 as replaced by 08/L-142: 0 % to 3 000, 8 % to 5 400, 10 % above (annual); 5 % employee pension contribution deductible"])
    (unsupported := unsup)

def out (c : HouseholdLine) : Out := outWithReceipts c (fun _ => 0) (fun _ => 0)

def country : Country :=
  { code := "XK", name := "Kosovo (tatimi në të ardhurat personale, kontributi pensional)", currency := "EUR", year := "2025",
    compute := out }

end XkTax
