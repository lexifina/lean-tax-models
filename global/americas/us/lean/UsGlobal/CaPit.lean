import UsGlobal.Pit
import UsGlobal.Y2026.Pit.Compare.Us
import UsGlobal.IncomePaymentFacts
import TaxKernel.Keys
import TaxKernel.KeyRead
import UsGlobal.ChargeIds

/-!
# California resident personal income tax, tax years 2025 and 2026

Called from `UsGlobal.States.statePit` for household `usState` "CA" (`caBase`: household income, with the § 17082
incomplete-gift trust rule already applied there). Statute text read from the California Codes (Legislative Counsel
database, as in force 2026-01-01 and 2026-11-01).

Optional household keys (absent: no effect, the result is as before):
| key | provision |
|---|---|
| `rdp` (registered domestic partners), `filingStatus` "MFS" | § 17021.7 (b) (partners treated as spouses: joint or separate return) |
| `claimedAsDependent` | §§ 17073.5 (c) (2) (IRC § 63 (c) (5): greater of $1,350 or earned income + $450, 2025 and 2026), 17054 (h) (no own exemption credit), 17053.5 (d) (2) |
| `blind`, `spouseBlind` (or `blind` on an adult) | § 17054 (e) |
| `propertyTax`, `mortgageInterest`, `mortgageDebt`, `otherItemizedDeductions` (and `charitable`) | §§ 17201, 17220 (no deduction for state income tax), 17077 (6 % of AGI over the applicable amount, at most 80 %) |
| `renter` | § 17053.5 (a) (1), (k) ($60 / $120; the 2026 $250 / $500 amounts are $0 under (k) (1)) |
| `jointCustodyHoh`, `dependentParent` | § 17054.5 (30 % of net tax, capped) |
| `seniorHoh` | § 17054.7 (2 % of taxable income, AGI limit) |
| `childCareExpenses` | § 17052.6 with IRC § 21 as applicable for the year (Pub. L. 119-21 § 70405 from 2026) |
| `adoptionCosts`, `adoptedChildren` | § 17052.25 (50 %, at most $2,500 per child) |
| `formerFosterYouth`, `spouseFormerFosterYouth` | § 17052.2 (refundable, CalEITC recipients aged 18 to 25) |
| `otherStateTaxPaid`, `otherStateIncome` | § 18001 (a) (3) (credit at most net tax × double-taxed income / income) |
| `earlyIraDistribution`, `simpleIraWithin2Years`, `under59Half` | § 17085 (c) (2.5 %, 6 % for a SIMPLE account within two years); the amount enters income here, not also as pension |
| `hsaEarnings` | §§ 17131.4, 17215.4 (HSA earnings taxable; no HSA contribution deduction is modelled, so contributions stay taxed) |
| `isoSpread` | §§ 17062, 17063 (alternative minimum tax; credits other than the exemption credits are not limited to the tentative minimum tax here) |
| `nolCarryforward` | § 17276.24 (deduction suspended 2024-2026 when net business income and modified AGI are both $1,000,000 or more) |

Amounts: 2025 as published by the FTB (2025 Form 540 and 3514 booklets). 2026: § 17041 (h) and the sections that
follow it recompute amounts with the same inflation factor; the FTB 2026 schedules already in the model give
1.034 (11,079 -> 11,456; 5,706 -> 5,900; 153 -> 158; 475 -> 491), applied here by `idx`. The CalEITC, YCTC and
foster youth amounts use their own § 17052 adjustment and stay at 2025 values for 2026 (not published when read).
-/

namespace UsGlobal.CaPit
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def hr (g : CanonGlobal) : Json := g.household.raw
def bp (x r : Int) : Int := divR .down (x * r) BP

/-- § 17041 (h): a 2025 amount recomputed for 2026 with the 1.034 factor, rounded to the dollar. -/
def idx (y : Nat) (a : Int) : Int := if y ≥ 2026 then divR .halfUp (a * 1034) 1000 else a

/-- R&TC § 17041 (a), (c), (h) Schedules X/Y/Z (2025 Form 540 Booklet; 2026 FTB schedules), § 17043 1 % above $1,000,000. -/
def caTaxYear (y : Nat) (married hoh : Bool) (x : Int) : Int :=
  let s : Schedule :=
    if y ≥ 2026 then
      if hoh && !married then
        Schedule.ofList [(0, 100), (22927, 200), (54316, 400), (70018, 600), (86654, 800), (102356, 930),
          (522385, 1030), (626864, 1130), (1044771, 1230)]
      else
        let m : Int := if married then 2 else 1
        Schedule.ofList [(0, 100), (11456 * m, 200), (27157 * m, 400), (42861 * m, 600), (59498 * m, 800), (75197 * m, 930),
          (384109 * m, 1030), (460927 * m, 1130), (768213 * m, 1230)]
    else
      if hoh && !married then
        Schedule.ofList [(0, 100), (22173, 200), (52530, 400), (67716, 600), (83805, 800), (98990, 930),
          (505208, 1030), (606251, 1130), (1010417, 1230)]
      else
        let m : Int := if married then 2 else 1
        Schedule.ofList [(0, 100), (11079 * m, 200), (26264 * m, 400), (41452 * m, 600), (57542 * m, 800), (72724 * m, 930),
          (371479 * m, 1030), (445771 * m, 1130), (742953 * m, 1230)]
  s.tax {} (pos x) + bp (pos (x - 1000000)) 100

/-- R&TC § 17052 (a)(2) (0.85 factor), (b)(1)-(2), (f), (o)(1)-(4): refundable CalEITC (2025 Form FTB 3514 Booklet). -/
def caCalEitc2025 (nKids : Nat) (earned : Int) : Int :=
  if earned ≤ 0 || earned > 32900 then 0 else
  let (inB, eB, inO, outO, eO) : Int × Int × Int × Int × Int := match nKids with
    | 0 => (765, 4661, 543, 108, 5448)
    | 1 => (3400, 6998, 633, 354, 11798)
    | 2 => (4000, 9823, 420, 494, 17779)
    | _ => (4500, 9823, 415, 501, 17987)
  let rawB := pos (inB * min earned eB - inB * pos (earned - eB))
  let rawO := if earned ≥ eO then pos (inO * min earned eO - outO * pos (earned - eO)) else 0
  divR .halfUp (85 * max rawB rawO) 1000000

/-- § 17052.1 (a)-(c) (YCTC) and § 17052.2 (a) (2) (foster youth credit): $1,189, reduced $21.71 per $100 or fraction of
earned income over $27,425, nil above the CalEITC maximum earned income (2025 Form FTB 3514). -/
def caYctc2025 (eligible : Bool) (earned : Int) : Int :=
  if !eligible || earned < 0 || earned > 32900 then 0 else
  let steps := (pos (earned - 27425) + 99) / 100
  divR .halfUp (pos (118900 - 2171 * steps)) 100

/-- IRC § 21 (a) (2) as applicable for the taxable year (§ 17052.6 (a) (1)). 2025: 35 % less 1 point per $2,000 or fraction
of AGI over $15,000, not below 20 %. From 2026 (Pub. L. 119-21 § 70405 (b)): 50 % less 1 point per $2,000 over $15,000,
not below 35 %, then less 1 point per $2,000 ($4,000 joint) over $75,000 ($150,000 joint), not below 20 %. -/
def fedCarePct (y : Nat) (married : Bool) (agi : Int) : Int :=
  let s1 := (pos (agi - 15000) + 1999) / 2000
  if y ≥ 2026 then
    let p1 := max 35 (50 - s1)
    let thr : Int := if married then 150000 else 75000
    let w : Int := if married then 4000 else 2000
    let s2 := (pos (agi - thr) + w - 1) / w
    max 20 (p1 - s2)
  else max 20 (35 - s1)

/-- § 17052.6 (b) (2): share of the federal credit by adjusted gross income. -/
def caCarePct (agi : Int) : Int :=
  if agi ≤ 40000 then 50 else if agi ≤ 70000 then 43 else if agi ≤ 100000 then 34 else 0

/-- § 17054 (e): blind taxpayer; (b), (e) for the spouse on a joint return. -/
def blindCount (g : CanonGlobal) (married : Bool) : Int :=
  let h := hr g
  let ads : List Json := match h.getObjValD TaxKernel.K.«adults».name with | .arr a => a.toList | _ => []
  let b0 := TaxKernel.K.«blind».bool h || TaxKernel.K.«blind».bool (ads.headD Json.null)
  let b1 := married && (TaxKernel.K.«spouseBlind».bool h || boolField ((ads.drop 1).headD Json.null) "blind")
  (if b0 then 1 else 0) + (if b1 then 1 else 0)

def charges (g : CanonGlobal) (caBase : Int) : List Charge :=
  let h := hr g
  let hh := g.household
  let y := g.year
  -- § 17021.7 (b): a registered domestic partner is a spouse (joint return with both partners, else a separate return)
  let rdp := TaxKernel.K.«rdp».bool h
  let mfs : Bool := TaxKernel.K.«filingStatus».str h == "MFS" || ((hh.married || rdp) && hh.adults.length < 2)
  let married : Bool := !mfs && (hh.married || (rdp && hh.adults.length ≥ 2))
  let dep := TaxKernel.K.«claimedAsDependent».bool h
  let jointCustody := TaxKernel.K.«jointCustodyHoh».bool h || TaxKernel.K.«dependentParent».bool h
  -- § 17042 head of household; § 17054.5 (c) (4), (e) (5): a joint custody / dependent parent claimant is not one
  let hoh : Bool := !married && !mfs && !dep && !jointCustody && !hh.children.isEmpty
  let filers := if married then hh.adults.take 2 else hh.adults.take 1
  -- § 17085 (c), §§ 17131.4, 17215.4, § 17276.24
  let early := pos (TaxKernel.K.«earlyIraDistribution».int h)
  let hsaE := pos (TaxKernel.K.«hsaEarnings».int h)
  -- § 17071 / § 17501 (IRC §§ 408 (d) (1), 72 as conformed): adults[] `iraDistributions` are in gross income (usbaws7, 30 Nov 2026)
  let adultsJ : List Json := match h.getObjValD TaxKernel.K.«adults».name with | .arr a => a.toList | _ => []
  let ira : Int := isum (adultsJ.map (fun a => pos (TaxKernel.K.«iraDistributions».int a)))
  let iraEarly : Int := isum ((adultsJ.filter (fun a => TaxKernel.K.«age».int a 40 < 60)).map (fun a => pos (TaxKernel.K.«iraDistributions».int a)))
  let fedAgi := caBase + early + ira
  let magi := fedAgi + hsaE
  let earned : Int := isum (hh.adults.map (fun a => a.wages + a.selfEmployment))
  let bizInc : Int := isum (hh.adults.map (·.selfEmployment)) + hh.rentalIncome
  let nol := pos (TaxKernel.K.«nolCarryforward».int h)
  let nolSuspended : Bool := (y == 2024 || y == 2025 || y == 2026) && bizInc ≥ 1000000 && magi ≥ 1000000
  let nolDed := if nolSuspended then 0 else min nol (pos magi)
  let agi := magi - nolDed
  -- § 17073.5 (a), (d); (c) (2) dependents
  let stdReg : Int := if married || hoh then 2 * idx y 5706 else idx y 5706
  let stdDed : Int := if dep then min stdReg (max 1350 (earned + 450)) else stdReg
  -- itemized: §§ 17201 (IRC § 163 (h) $1,000,000 acquisition debt, $500,000 separate), 17220 (no state income tax), 17077
  let mortInt := pos (TaxKernel.K.«mortgageInterest».int h)
  let debt := pos (TaxKernel.K.«mortgageDebt».int h)
  let debtCap : Int := if mfs then 500000 else 1000000
  let mortDed : Int := if debt > debtCap then divR .down (mortInt * debtCap) debt else mortInt
  let itemRaw : Int := pos (TaxKernel.K.«propertyTax».int h) + mortDed + pos hh.charitable + pos (TaxKernel.K.«otherItemizedDeductions».int h)
  -- §§ 17077 (b), (c) and 17054.1 (b), (f): applicable / threshold amounts (2025: 252,203 / 378,310 / 504,411)
  let thr : Int := idx y (if married then 504411 else if hoh then 378310 else 252203)
  let itemCut : Int := min (bp (pos (agi - thr)) 600) (divR .down (itemRaw * 80) 100)
  let ded : Int := max stdDed (itemRaw - itemCut)
  let taxable := pos (agi - ded)
  let grossTax := caTaxYear y married hoh taxable
  -- §§ 17062, 17063 (IRC §§ 55-56 as modified): tentative minimum tax 7 % of AMTI less the exemption; 2025 exemption
  -- 92,749 / 123,667 joint / 61,830 separate, less 25 % of AMTI over 347,808 / 463,745 / 231,868 (FTB 2025 Schedule P
  -- (540) Exemption Worksheet); AMTI adds back the standard deduction, taxes and the § 17077 limitation (IRC § 56 (b) (1))
  -- and the ISO bargain element `isoSpread` (IRC § 56 (b) (3)). The minimum tax is the excess over the regular tax.
  let iso := pos (TaxKernel.K.«isoSpread».int h)
  let itemizing : Bool := itemRaw - itemCut > stdDed
  let amti : Int := agi + iso - (if itemizing then itemRaw - pos (TaxKernel.K.«propertyTax».int h) else 0)
  let amtExMax : Int := idx y (if married then 123667 else if mfs then 61830 else 92749)
  let amtPhase : Int := idx y (if married then 463745 else if mfs then 231868 else 347808)
  let amtEx : Int := pos (amtExMax - divR .down (pos (amti - amtPhase)) 4)
  let amt : Int := pos (bp (pos (amti - amtEx)) 700 - grossTax)
  -- § 17054 (a)-(e), (h); § 17054.1 ($6 per $2,500, $1,250 for a separate return, of federal AGI over the threshold)
  let nPers : Int := if dep then 0 else if married then 2 else 1
  let nSen : Int := if dep then 0 else (filers.filter (fun a => a.age ≥ 65)).length
  let nBlind : Int := if dep then 0 else blindCount g married
  let nDep : Int := hh.children.length
  let nP := nPers + nSen + nBlind
  let unitCr : Int := idx y 153
  let depUnitCr : Int := idx y 475
  let stepW : Int := if mfs then 1250 else 2500
  let steps : Int := (pos (fedAgi - thr) + stepW - 1) / stepW
  let exemptCr : Int := pos (nP * unitCr - nP * 6 * steps) + pos (nDep * depUnitCr - nDep * 6 * steps)
  let netTax := pos (grossTax - exemptCr)
  -- § 17053.5: AGI limits 2025 $53,994 / $107,988
  let renterLim : Int := if married || hoh then idx y 107988 else idx y 53994
  let renterCr : Int := if TaxKernel.K.«renter».bool h && !dep && agi ≤ renterLim then (if married || hoh then 120 else 60) else 0
  -- § 17054.5: 30 % of net tax, at most $610 (2025)
  let jcOk : Bool := (TaxKernel.K.«jointCustodyHoh».bool h && !married) || (TaxKernel.K.«dependentParent».bool h && mfs)
  let jcCr : Int := if jcOk then min (idx y 610) (divR .down (netTax * 30) 100) else 0
  -- § 17054.7: 2 % of taxable income, AGI at most $98,652 (2025), age 65 or over
  let shCr : Int := if TaxKernel.K.«seniorHoh».bool h && !married && filers.any (fun a => a.age ≥ 65) && agi ≤ idx y 98652
    then divR .halfUp (taxable * 2) 100 else 0
  -- § 17052.6 with IRC § 21 (b) (1) (A) (under 13), (c) ($3,000 / $6,000), (d) (lower earned income), (e) (2) (no separate return)
  let nQual : Nat := (hh.children.filter (fun c => c.age < 13)).length
  let earns : List Int := filers.map (fun a => pos (a.wages + a.selfEmployment))
  let lowEarn : Int := earns.foldl min (earns.headD 0)
  let careCap : Int := if nQual ≥ 2 then 6000 else if nQual == 1 then 3000 else 0
  let careBase : Int := if mfs then 0 else min (pos (TaxKernel.K.«childCareExpenses».int h)) (min careCap lowEarn)
  let careCr : Int := divR .down (careBase * fedCarePct y married fedAgi * caCarePct agi) 10000
  -- § 17052.25
  let adoptCr : Int := min (divR .down (pos (TaxKernel.K.«adoptionCosts».int h) * 50) 100) (2500 * max 1 (TaxKernel.K.«adoptedChildren».int h 1))
  -- Cal. R&TC §§ 17052.10(e)(2), 17052.11 (PTET credit ordering), 18001(a)(3), 18006(b)(2) (resident Schedule S credit
  -- for pro rata share of another state's PTET; reverse-credit states AZ, OR, VA excluded per FTB Schedule S):
  -- For 2026+, `otherStateSourceIncome` supplies doubly-taxed out-of-state income when `otherStateIncome` is omitted;
  -- `otherStatePtetShare` adds the partner/shareholder's pro rata share of another non-reverse-credit state's PTET;
  -- net tax payable for OSTC is increased by (computed before reducing by) `caPtetCreditShare` (§ 17052.10(e)(2)).
  let ostInc : Int :=
    if y ≥ 2026 && (h.getObjVal? TaxKernel.K.«otherStateSourceIncome».name).toOption.isSome && (h.getObjVal? TaxKernel.K.«otherStateIncome».name).toOption.isNone
    then min (pos (TaxKernel.K.«otherStateSourceIncome».int h)) (pos agi)
    else min (pos (TaxKernel.K.«otherStateIncome».int h agi)) (pos agi)
  let otherSt : String := (TaxKernel.K.«otherState».str h).toUpper
  let ostPtet : Int :=
    if y ≥ 2026 && !(["AZ", "OR", "VA"].contains otherSt) then pos (TaxKernel.K.«otherStatePtetShare».int h) else 0
  let ostPaid : Int := pos (TaxKernel.K.«otherStateTaxPaid».int h) + ostPtet
  let caPtetCr : Int := if y ≥ 2026 then pos (TaxKernel.K.«caPtetCreditShare».int h) else 0
  -- Cal. Rev. & Tax. Code § 18001(b) & FTB Schedule S Instructions (fetched 2026-12-04):
  -- California residents are barred from claiming the OSTC on income taxed by reverse-credit
  -- jurisdictions (AZ, GU, OR, VA; Indiana ceased to be a reverse-credit state for tax years >= 2017),
  -- unless the taxpayer is a dual resident (dualResident = true). Guarded to tax year 2026+.
  let revCrState : Bool := y ≥ 2026 && ["AZ", "GU", "OR", "VA"].contains otherSt && !TaxKernel.K.«dualResident».bool h
  let ostCr : Int := if agi ≤ 0 || revCrState then 0 else min ostPaid (divR .down (netTax * ostInc) agi)
  let nonref : Int := min netTax (renterCr + jcCr + shCr + careCr + adoptCr + ostCr + caPtetCr)
  -- refundable: §§ 17052, 17052.1, 17052.2
  let invInc : Int := pos hh.interest + pos hh.dividends + pos hh.capitalGains + pos hh.rentalIncome + pos (isum (g.incomes.map (·.amount)))
  let ageOk : Bool := !hh.children.isEmpty || filers.any (fun a => a.age ≥ 18)
  let eitcElig : Bool := invInc ≤ 4814 && agi ≤ 32900 && earned ≤ 32900
  let calEitc : Int := if eitcElig && ageOk && earned > 0 then caCalEitc2025 hh.children.length earned else 0
  let yctc : Int := if eitcElig && agi ≥ -35640 then caYctc2025 (hh.children.any (fun c => c.age < 6)) earned else 0
  let youth (a : Adult) : Bool := a.age ≥ 18 && a.age ≤ 25
  let nFoster : Int := (if TaxKernel.K.«formerFosterYouth».bool h && youth (filers.headD {}) then 1 else 0)
    + (if married && TaxKernel.K.«spouseFormerFosterYouth».bool h && youth ((filers.drop 1).headD {}) then 1 else 0)
  let fytc : Int := if calEitc > 0 then nFoster * caYctc2025 true earned else 0
  -- § 17085 (c): additional tax on an early distribution (age under 59 1/2)
  let under : Bool := TaxKernel.K.«under59Half».bool h || (hh.adults.headD {}).age < 59
  let edTax : Int := (if early > 0 && under then bp early (if TaxKernel.K.«simpleIraWithin2Years».bool h then 600 else 250) else 0)
    -- § 17085 (c) on adults[] `iraDistributions` of an adult under 59 1/2 (age under 60 at year end, as the federal 72 (t) rule here)
    + bp iraEarly 250
  -- § 17041 (b), (d), (i) (held text, CA law repository 2026-11-13): a nonresident's tax is the "taxable income of a
  -- nonresident" (gross income and deductions derived from sources within this state) times the rate "equal to the tax
  -- computed under subdivision (a) [(c)] on the entire taxable income ... as if ... a resident ..., divided by the amount
  -- of that income". Source income: `caSourceIncome` / `caSourceWages`, else wages and self-employment (input assumption:
  -- the work is done in California); deductions are allocated by the share of source income in AGI (not read: §§ 17301,
  -- 17951 not held). Credits are prorated by the same share (§ 17055 not held, leginfo 403; not read).
  let a0j := (match h.getObjValD TaxKernel.K.«adults».name with | Json.arr xs => xs.toList | _ => []).head?.getD Json.null
  -- Cal. Rev. & Tax. Code § 17041(b), (i) & FTB Pub. 1031 / Form 540NR Instructions (fetched 2026-12-04):
  -- Part-year residents compute tax on worldwide taxable income and prorate by CA-source share (partYearMonths in 1..11).
  let pyMonths : Int := TaxKernel.K.«partYearMonths».int h
  let partYear : Bool := y ≥ 2026 && pyMonths > 0 && pyMonths < 12
  let nonres : Bool := h.getObjValD TaxKernel.K.«resident».name == Json.bool false || TaxKernel.K.«nonresident».bool h
    || a0j.getObjValD TaxKernel.K.«resident».name == Json.bool false || a0j.getObjValD TaxKernel.K.«taxResident».name == Json.bool false
    || partYear
  let srcGiven : Bool := (h.getObjVal? TaxKernel.K.«caSourceIncome».name).toOption.isSome || (h.getObjVal? TaxKernel.K.«caSourceWages».name).toOption.isSome
  let src : Int :=
    if srcGiven then pos (TaxKernel.K.«caSourceIncome».int h) + pos (TaxKernel.K.«caSourceWages».int h)
    else if partYear then divR .down (pos agi * pyMonths) 12
    else pos earned
  let share (x : Int) : Int := if !nonres then x else if agi ≤ 0 then 0 else divR .down (x * max 0 (min src agi)) agi
  let nrTaxable : Int := share taxable
  let resTax : Int := grossTax + edTax + amt
  let taxDue : Int := if !nonres then resTax else if taxable ≤ 0 then 0 else divR .down (nrTaxable * resTax) taxable
  let creditDue : Int := share (min grossTax exemptCr + nonref + calEitc + yctc + fytc)
  let pitCharge := charge .pit "California personal income tax" (chargeId := some (UsGlobal.ChargeIds.statePit .CA)) agi (fun _ => if nonres then nrTaxable else taxable) (fun _ => taxDue)
    (credit := creditDue) (refundable := true) (level := .state)
    (statute := "R&TC §§ 17041(a),(c),(h) (1-12.3 %; 2026 amounts by the § 17041 (h) factor 1.034), 17042 (HOH), 17043 (1 % above $1M), 17021.7 (b) (domestic partners), 17073.5 (standard deduction; (c) (2) dependents), 17077, 17201, 17220 (itemized, 6 % limitation), 17054(a)-(e),(h) and 17054.1 (exemption credits and phaseout), 17053.5 (renter's credit), 17054.5 (joint custody / dependent parent), 17054.7 (senior head of household), 17052.6 (dependent care, IRC § 21), 17052.25 (adoption), 18001 (other state tax credit), 17052, 17052.1, 17052.2 (refundable CalEITC, YCTC, foster youth credit, 2025 Form 3514), 17085 (c) (2.5 % early distributions), 17062, 17063 (7 % minimum tax), 17131.4, 17215.4 (HSA), 17276.24 (NOL suspension 2024-2026), 17014, 17082; nonresident: § 17041 (b), (d), (i) (source share; credit proration by the same share not read, § 17055 not held)")
  -- Cal. R&TC § 19136 (FTB 2026 Form 540-ES Instructions, FTB 2025 Form 5805 Instructions, FTB Interest & Estimate Penalty Rates
  -- fetched 2026-12-04): estimated tax payments required if 2026 tax after withholding and credits is >= $500 ($250 MFS/RDP separate)
  -- and prior-year tax liability (when provided) was not < $500 ($250 MFS). Required annual payment is the lesser of 90 % of current-year
  -- tax or 100 % of prior-year tax (110 % if prior-year CA AGI > $150,000 / $75,000 MFS), except taxpayers with current-year CA AGI
  -- >= $1,000,000 ($500,000 MFS) must use 90 % of current-year tax (barred from prior-year safe harbor). Installment schedule is
  -- 30 % Apr 15 (365 d), 40 % Jun 15 (304 d), 0 % Sep 15, 30 % Jan 15 (90 d) => weighted average 258.1 days; 2026 estimate penalty rate
  -- is 7 % per annum (07/01/2025-12/31/2026), giving Short Method factor (2581 * 7) / (10 * 100 * 365) = 18067 / 365000.
  -- Guarded to 2026+ and inputs explicitly supplying estimated-tax fields so existing rows are unaffected.
  let uDays : Int := pos (TaxKernel.K.«underpaymentDays».int h)
  let estActive : Bool := y ≥ 2026 && ((h.getObjVal? TaxKernel.K.«estimatedTaxPaid».name).toOption.isSome
    || TaxKernel.K.«computeUnderpaymentPenalty».bool h || uDays > 0)
  let curNetTax : Int := pos (taxDue - creditDue)
  let caWh : Int := pos (TaxKernel.K.«caWithholding».int h (TaxKernel.K.«stateWithholding».int h (TaxKernel.K.«withholding@amount».int h)))
  let estPaid : Int := pos (TaxKernel.K.«estimatedTaxPaid».int h)
  let fsLower : String := (TaxKernel.K.«filingStatus».str h).toLower
  let estMfs : Bool := mfs || fsLower == "married_separately" || fsLower == "mfs" || fsLower == "married_filing_separately"
  let minThr : Int := if estMfs then 250 else 500
  let owedAfterWh : Int := pos (curNetTax - caWh)
  let hasPriorTax : Bool := (h.getObjVal? TaxKernel.K.«priorYearTax».name).toOption.isSome
  let priorTax : Int := pos (TaxKernel.K.«priorYearTax».int h)
  let priorAgi : Int := pos (TaxKernel.K.«priorYearAgi».int h)
  let priorExempt : Bool := hasPriorTax && priorTax < minThr
  let highAgiBar : Bool := agi ≥ (if estMfs then 500000 else 1000000)
  let req90 : Int := divR .halfUp (curNetTax * 90) 100
  let priorPct : Int := if priorAgi > (if estMfs then 75000 else 150000) then 110 else 100
  let reqAnnual : Int :=
    if owedAfterWh < minThr || priorExempt then 0
    else if highAgiBar || !hasPriorTax then req90
    else min req90 (divR .halfUp (priorTax * priorPct) 100)
  let underpay : Int := pos (reqAnnual - caWh - estPaid)
  let estPen : Int :=
    if !estActive || underpay ≤ 0 then 0
    else if uDays > 0 then divR .halfUp (underpay * 7 * uDays) (100 * 365)
    else divR .halfUp (underpay * 18067) 365000
  let estCharges : List Charge :=
    if estPen > 0 then
      [charge .pit "California estimated tax underpayment penalty" underpay id (fun _ => estPen)
        (level := .state)
        (statute := "Cal. R&TC § 19136; FTB 2026 Form 540-ES & FTB 5805 (7 % rate, 30/40/0/30 % installments, $500/$250 MFS floor, $1M/$500k MFS prior-year safe-harbor bar)")]
    else []
  pitCharge :: estCharges

end UsGlobal.CaPit
