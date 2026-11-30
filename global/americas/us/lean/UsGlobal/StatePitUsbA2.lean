import UsGlobal.StatePitUsb2c

/-!
# United States: Maryland state income tax (resident, tax years 2025 and 2026)

. `States.statePit` dispatches here for `usState` = "MD". Text read: Md. Code,
Tax-General (mgaleg.maryland.gov statute text, fetched 2026-11-30): 10-105 (as amended by 2025 Ch. 604),
10-207 (c), (j), 10-211, 10-217, 10-218, 10-704 (c), 10-751, 10-754. The county income tax is in
`UsGlobal.MdCountyTaxes` and is not repeated here.

Household keys used (all optional): adults[] `socialSecurity`, `usTreasuryInterest` / `usBondInterest`,
`itemizedDeductions`, `federalItemized`, `stateIncomeTaxDeducted` / `stateIncomeTaxPaid`, `blind` (adults[] or
household for the first adult), `marriedFilingSeparately`, children[] `disabled`, `mdExcludedCapitalGain`,
`mdSeniorCreditReduced` (10-754 (c) revenue-estimate condition, a fact of the year declared by the user).
-/

namespace UsGlobal.StatePitA2
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean
open UsGlobal.StatePitB (arr hr setKey onLine mapAdults srcOrWages)
open UsGlobal.StatePitB2 (hasKey zeroKeys)
open UsGlobal.StatePitB3 (fed? adultBool nonresident wagesSeAll)

def bpD (x r : Int) : Int := divR .down (x * r) 10000

/-- 10-105 (a) (1): "2% of Maryland taxable income of $1 through $1,000" ... "6.5% of Maryland taxable income in
excess of $1,000,000" (individuals other than (a) (2)). -/
def rateSingle : Schedule := Schedule.ofList
  [(0, 200), (1000, 300), (2000, 400), (3000, 475), (100000, 500),
   (125000, 525), (150000, 550), (250000, 575), (500000, 625), (1000000, 650)]

/-- 10-105 (a) (2): spouses on a joint return, surviving spouse, head of household: same rates, bands at
$150,000 / $175,000 / $225,000 / $300,000 / $600,000 / $1,200,000. -/
def rateJoint : Schedule := Schedule.ofList
  [(0, 200), (1000, 300), (2000, 400), (3000, 475), (150000, 500),
   (175000, 525), (225000, 550), (300000, 575), (600000, 625), (1200000, 650)]

/-- 10-211 (c): the (b) (1)-(2) exemption amount of $3,200 for federal AGI above $100,000 / $150,000. -/
def exemptionEach (jointLike : Bool) (agi : Int) : Int :=
  if jointLike then
    (if agi > 200000 then 0 else if agi > 175000 then 800 else if agi > 150000 then 1600 else 3200)
  else
    (if agi > 150000 then 0 else if agi > 125000 then 800 else if agi > 100000 then 1600 else 3200)

/-- 10-704 (c) (3) (i) 1: the federal credit without the minimum age of IRC 32 (c) (1) (A) (ii) (II). -/
def noMinAge (j : Json) : Json :=
  onLine (mapAdults fun a =>
    let age := intField a "age" 40
    if age < 25 && age ≥ 18 then setKey a "age" (toJson (25 : Nat)) else a) j

structure MdR where
  agi : Int
  mdagi : Int
  taxable : Int
  tax : Int
  nonref : Int
  refund : Int
  how : String
  nr : Bool := false
  src : Int := 0
  fullTaxable : Int := 0
  deriving Inhabited

def compute (g : CanonGlobal) : Option MdR := do
  let h := hr g
  guard (g.year == 2025 || g.year == 2026)
  let nr := nonresident h
  let f ← fed? g g.raw
  let fNoSs ← fed? g (zeroKeys ["socialSecurity"] g.raw)
  let agi := f.agi
  let married := g.household.married
  let mfs := married && boolField h "marriedFilingSeparately"
  let kids := g.household.children
  let joint := married && !mfs
  let hoh := !married && !kids.isEmpty
  let jointLike := joint || hoh
  let adults := g.household.adults
  let nFilers : Nat := if joint then min 2 adults.length else min 1 adults.length
  let idx := List.range nFilers
  let ageOf := fun (i : Nat) => (((adults.drop i).head?).map (fun a => (a.age : Int))).getD 0
  -- 10-207 (j) social security / railroad retirement benefits; (c) US obligation interest
  let ss := pos (agi - fNoSs.agi)
  let usOblig := min (pos (intField h "usTreasuryInterest") + pos (intField h "usBondInterest"))
    (pos (g.household.interest + (routedAdd g).interest))
  let mdagi := agi - ss - usOblig
  -- 10-217 (b): $3,350 / $6,700 (HoH, surviving spouse) / $6,700 (joint), 2025; 10-218: itemized only if itemized
  -- federally, less state and local income taxes, less 7.5 % of federal AGI over $200,000 ($100,000 MFS)
  -- 10-217 (c) (1)-(3), taxable years after 2025: (b) amount times the IRC 1 (f) (3) cost-of-living adjustment with
  -- calendar year 2024 as base, increase rounded down to a multiple of $50. 2026: C-CPI-U (BLS series SUUR0000SA0)
  -- average Sep 2024-Aug 2025 177.2058 / Sep 2023-Aug 2024 173.0158 = 1.024217; 3,350 + 50 = 3,400; 6,700 + 150 = 6,850.
  let std : Int := if g.year == 2026 then (if jointLike then 6850 else 3400) else (if jointLike then 6700 else 3350)
  let fedItemizes := if hasKey h "itemizedDeductions" then boolField h "federalItemized" || intField h "itemizedDeductions" > f.std
    else f.itemized > f.std
  let itemAmt := if hasKey h "itemizedDeductions" then pos (intField h "itemizedDeductions") else f.itemized
  let incomeTaxes := if hasKey h "stateIncomeTaxDeducted" then pos (intField h "stateIncomeTaxDeducted") else pos (intField h "stateIncomeTaxPaid")
  let item := pos (itemAmt - min incomeTaxes itemAmt - bpD (pos (agi - (if mfs then 100000 else 200000))) 750)
  let ded := if fedItemizes then item else std
  -- 10-211 (b) (1): $3,200 each exemption (taxpayer, spouse, IRC 152 dependents), phased under (c);
  -- (b) (3) $1,000 if 65 or older, (b) (4) $1,000 if blind
  -- 10-211 (b) (2): an additional $3,200 for each IRC 152 dependent at least 65 years old on the last day of the
  -- taxable year, phased under (c). Input: household key dependentsAge65 (count of such dependents not listed in
  -- children) or dependentAge (one such dependent); listed children aged 65 or older also count.
  let nDepExtra : Int := if hasKey h "dependentsAge65" then pos (intField h "dependentsAge65")
    else if hasKey h "dependentAge" && intField h "dependentAge" ≥ 65 then 1 else 0
  let nKid65 : Int := (kids.filter (fun c => (c.age : Int) ≥ 65)).length
  let nEx : Int := (nFilers : Int) + kids.length + nDepExtra
  let nAged : Int := (idx.filter (fun i => ageOf i ≥ 65)).length
  let nBlind : Int := (idx.filter (fun i => adultBool h i "blind")).length
  let exemptions := (nEx + nDepExtra + nKid65) * exemptionEach jointLike agi + 1000 * (nAged + nBlind)
  let sched := if jointLike then rateJoint else rateSingle
  -- Nonresident (usbaws7, 30 Nov 2026; mgaleg.maryland.gov StatuteText gtg 10-210, 10-219, 10-105, fetched
  -- 2026-11-30; 10-105 sha256 41133489448279dc):
  -- 10-210 (b): subtract "all income other than" Maryland-source income (input mdSourceIncome / mdSourceWages,
  -- default wages and self-employment income), capped at the Maryland AGI computed as for a resident.
  -- 10-219 (a)-(b): the deduction and exemptions "include only the part attributable to Maryland", the fraction
  -- "Maryland adjusted gross income of the nonresident" over "federal adjusted gross income of the nonresident".
  -- 10-105 (d) (1): rates applied to Maryland taxable income "calculated without regard to the subtractions under
  -- 10-210(b), (e), and (f)"; (2) times the fraction taxable income with those subtractions over taxable income
  -- without them. Not modelled: 10-210 (e), (f) (reciprocal and emergency wages), 10-401 allocation.
  let src := min (pos mdagi) (srcOrWages h ["mdSourceIncome", "mdSourceWages"] (wagesSeAll g))
  let prorate : Int → Int → Int := fun x num => if agi > 0 then divR .down (x * min num agi) agi else x
  let fullTi := pos (mdagi - prorate (ded + exemptions) (pos mdagi))
  let srcTi := pos (src - prorate (ded + exemptions) src)
  let taxable := if nr then srcTi else pos (mdagi - ded - exemptions)
  let tax := if nr then (if fullTi > 0 then divR .down (sched.tax {} fullTi * srcTi) fullTi else 0)
    else sched.tax {} taxable
  -- 10-704 (c) (1)-(2): with a qualifying child, nonrefundable lesser of 50 % of the federal EIC and the State tax;
  -- refund of the excess of 45 % of the federal EIC over the State tax. (c) (3): without a qualifying child the
  -- federal credit without the minimum age, 100 %, excess refunded.
  let noChildEic := if kids.isEmpty then ((fed? g (noMinAge g.raw)).map (·.eitc)).getD f.eitc else 0
  let eicNon := if kids.isEmpty then 0 else min (bpD f.eitc 5000) tax
  let eicRef := if kids.isEmpty then noChildEic else pos (bpD f.eitc 4500 - tax)
  -- 10-754 (b), (c): 65 or older at year end; nonrefundable (d)
  let reduced := boolField h "mdSeniorCreditReduced"
  let senior : Int :=
    if nAged == 0 then 0
    else if jointLike then
      (if reduced then (if agi ≥ 100000 && agi ≤ 150000 then (if nAged ≥ 2 then 875 else 500) else 0)
       else if agi ≤ 150000 then (if joint && nAged ≥ 2 then 1750 else 1000) else 0)
    else
      (if reduced then (if agi ≥ 50000 && agi ≤ 100000 then 500 else 0)
       else if agi ≤ 100000 then 1000 else 0)
  -- 10-751 (b), (d): federal AGI lower than $15,000: $500 per dependent under 6, or under 17 with a disability;
  -- excess refunded
  let kj := arr (h.getObjValD "children")
  let nQual : Int := ((List.range kids.length).filter (fun i =>
    let c := (kids.drop i).head?.map (fun c => (c.age : Int)) |>.getD 99
    let dis := boolField ((kj.drop i).head?.getD Json.null) "disabled"
    c < 6 || (c < 17 && dis))).length
  let childCr := if agi < 15000 then 500 * nQual else 0
  -- nonresident: the 10-704, 10-754 and 10-751 credits are not applied (their nonresident rules were not read)
  let nonref := if nr then 0 else min tax (eicNon + senior)
  let refund := if nr then 0 else eicRef + childCr
  pure { agi, mdagi := (if nr then src else mdagi), taxable, tax, nonref, refund, nr, src, fullTaxable := fullTi,
         how := s!"{if nr then s!"nonresident (10-210 (b) Maryland source {src}, 10-219 proration, 10-105 (d) tax on {fullTi} times {srcTi}/{fullTi}), " else ""}{if joint then "joint" else if hoh then "head of household" else if mfs then "married separate" else "single"}, {if fedItemizes then "itemized" else "standard"}" }

def mdCharges (g : CanonGlobal) : List Charge :=
  let h := hr g
  let regular := match compute g with
    | none => []
    | some r =>
      [charge .pit "Maryland income tax" r.mdagi (fun _ => r.taxable) (fun _ => r.tax)
        (credit := r.nonref + r.refund) (refundable := decide (r.refund > 0)) (level := .state)
        (statute := s!"Md. Tax-General 10-105 (a) (1)-(2) (2025 Ch. 604), 10-207 (c), (j) (Maryland AGI {r.mdagi} from federal AGI {r.agi}), 10-211 (b) (1), (3), (4), (c) ($3,200 phased), 10-217 (b), (c) ({if g.year == 2026 then "$3,400 / $6,850 indexed" else "$3,350 / $6,700"}), 10-218 (b)-(c), taxable {r.taxable}; credits 10-704 (c), 10-754, 10-751 (nonrefundable {r.nonref}, refundable {r.refund}); {r.how}; tax year {g.year}; State part only")]
  -- 10-106.1 (a): a nonresident "subject to the State income tax under 10-105(a) ..., but not subject to the county
  -- income tax under 10-106" pays (b) "the lowest county income tax rate set by any Maryland county": 2.25 %
  -- (UsGlobal.MdCountyTaxes.lowestCountyBp, 2025 and 2026). A line with `county` set (10-103 (a) (4) employment
  -- in a county) is charged by UsGlobal.MdCountyTaxes instead; no second charge here.
  let nrLocal := match compute g with
    | some r => if r.nr && strField h "county" == "" && r.taxable > 0 then
        [charge .pit "Maryland special nonresident income tax" r.taxable id (fun b => bpD b 225) (level := .state)
          (statute := s!"Md. Tax-General 10-106.1 (a)-(b): lowest county rate 2.25 % of the nonresident's Maryland taxable income {r.taxable}; tax year {g.year}")]
      else []
    | none => []
  let regular := regular ++ nrLocal
  if g.year != 2025 && g.year != 2026 then regular else
  let gain := pos g.household.capitalGains
  let agi := ((fed? g g.raw).map (·.agi)).getD g.household.gross
  regular ++ (if gain == 0 || nonresident h then [] else
    [charge .pit "Maryland net capital gain surtax" agi
      (fun _ => pos (gain - pos (intField h "mdExcludedCapitalGain")))
      (fun _ => if agi > 350000 then bpD (pos (gain - pos (intField h "mdExcludedCapitalGain"))) 200 else 0)
      (level := .state)
      (statute := "Md. Tax-General 10-105 (a) (3) (i)-(ii), (4) (2025 Ch. 604): additional 2% of net capital gain when federal AGI > $350,000; excluded statutory asset-class gain declared as mdExcludedCapitalGain; 2025 and 2026")])

def mdNotes (g : CanonGlobal) : List String :=
  let h := hr g
  if strField h "usState" != "MD" then [] else
  when (g.year == 2026 && !nonresident h) "1100 Maryland 2026 standard deduction $3,400 / $6,850 computed under Tax-General 10-217 (c) from the published C-CPI-U; the Comptroller's published 2026 amount was not read" ++
  when (nonresident h) "1100 Maryland nonresident: 10-210 (b) Maryland source from mdSourceIncome / mdSourceWages (default wages and self-employment income); 10-210 (e), (f), 10-401 allocation, nonresident credits and the capital gain surtax are not modelled" ++
  when (g.year != 2025 && g.year != 2026) "1100 incomplete: Maryland State income tax is read only for 2025 and 2026" ++
  when ((g.year == 2025 || g.year == 2026) && !nonresident h) "1100 Maryland income tax omits the 10-209 pension exclusion, dependent-65 exemptions not named in the input and other 10-207 subtractions not named in the input"

end UsGlobal.StatePitA2
