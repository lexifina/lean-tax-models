import UkGlobal.Y2026.Model
import UkGlobal.Periods

/-!
# United Kingdom: optional inputs read on top of the released model (2025-26 and 2026-27 keys)

Every rule below reads keys that are absent from every earlier input; without them the families return the released
families' charges and the PIT line is the released line, byte for byte (`wrap`, `Family.unless`). Keys: the input
registry (`loopholes/cover/registry/inputs.jsonl`).

Statute (legislation.gov.uk, text in force for each tax year):
* **Benefits in kind.** ITEPA 2003 ss. 114-148 (car: list price less capital contributions up to £5,000, s. 132; the
  appropriate percentage of s. 139: 2025-26 zero emission 3 %, 1-50 g/km by electric range 3/6/9/13/15 %, 51-54 g/km
  16 % plus one point per 5 g/km, from 75 g/km 21 % plus one point per 5 g/km, at most 37 %; 2026-27 one point more
  below 75 g/km (S. 139 as substituted for 2026-27); diesel supplement 4 points, s. 141; unavailable days, s. 143;
  payments for private use, s. 144), ss. 149-153 (car fuel: the appropriate percentage of £28,200 in 2025-26, £29,200 in
  2026-27, S.I. 2025/1254 art. 2 (2)), s. 155 (van £4,020 / £4,170; nil for a van that cannot emit CO2, s. 155 (1B)
  (aa); nil under the restricted private use condition, s. 155 (1A)), s. 161 (van fuel £769 / £798), s. 115 (a
  double-cab pick-up is a car from 6 April 2025 unless acquired before that date). Class 1A contributions 15 % on
  the cash equivalent (SSCBA 1992 s. 10).
* **Investment reliefs.** ITA 2007 s. 158 (EIS 30 %, £1,000,000, £2,000,000 when the excess is in knowledge-intensive
  companies), s. 257AB (SEIS 50 %, £200,000), ss. 262-263 (VCT £200,000; 30 % in 2025-26, 20 % from 6 April 2026,
  FA 2026), s. 264A (linked sales of shares in the same VCT reduce the amount), s. 27 (reductions limited to the
  liability); ITTOIA 2005 s. 709 (VCT dividends exempt).
* **Pensions.** FA 2004 s. 227 (annual allowance charge at the person's rates on the excess), s. 228 (£60,000),
  s. 228ZA (taper: threshold income above £200,000, adjusted income above £260,000, £1 for every £2, at least
  £10,000), s. 227ZA (money purchase annual allowance £10,000), s. 228A (unused allowance of the three previous years);
  Sch. 29 para. 3A (a lump sum over £7,500 recycled into contributions of more than 30 % of it is an unauthorised
  payment), ss. 208-209 (unauthorised payments charge 40 %, surcharge 15 % at 25 % of the fund); lump sum allowance
  £268,275 (FA 2004 s. 637S as inserted by FA 2024).
* **Foreign income and gains of new residents.** ITTOIA 2005 ss. 845A-845F and TCGA 1992 ss. 16ZA-16ZD (inserted by
  FA 2025 Sch. 9): a claim in one of the first four tax years of UK residence after ten years of non-residence makes
  foreign income and gains not taxable; a claimant has no personal allowance and no annual exempt amount. Without a
  claim foreign income is taxed on the arising basis with credit for foreign tax (TIOPA 2010 s. 18), the credit
  limited to the UK tax on that income.
* **Capital gains.** TCGA 1992 ss. 169H-169S (business asset disposal relief: 14 % in 2025-26, 18 % from 2026-27,
  £1,000,000 lifetime), s. 236H (disposal to an employee-ownership trust: no gain, no loss; for disposals from
  26 November 2025 half the gain is chargeable and the disposal is not a qualifying business disposal, FA 2026 s. 35),
  ss. 222-223 (private residence: months of residence plus the final 9 months over the period of ownership), s. 51 (1)
  (winnings from betting are not chargeable gains); ITTOIA 2005 s. 396B (a distribution in a winding up is a dividend
  when conditions A-D hold: a 5 % interest, a close company in the two years before, a similar trade or activity
  within two years after, and a main purpose of reducing income tax).
* **Benefits.** Universal Credit Regulations 2013 regs. 22 (work allowance, 55 % taper), 36 (standard allowance), 24
  and 24A (child element; two-child limit, revoked from 6 April 2026 by the Universal Credit (Removal of Two Child
  Limit) Act 2026), 72 (tariff income: £4.35 a month per £250 above £6,000; no award above £16,000), 79-83 (benefit
  cap £22,020 / £14,753 a year, London £25,323 / £16,967; not applied when earnings reach 16 hours at the national
  living wage); amounts 2025-26 and 2026-27 from DWP "Benefit and pension rates 2026 to 2027". Carer's Allowance:
  SSCBA 1992 s. 70, Social Security (Invalid Care Allowance) Regulations 1976 reg. 8 (£83.30 / £86.45 a week; nil when
  weekly earnings net of tax, contributions and half the pension contributions exceed £196 / £204); taxable, ITEPA
  2003 s. 660. Tax-Free Childcare: Childcare Payments Act 2014 and Childcare Payments Regulations 2015 reg. 9 (20 % of
  childcare payments, £2,000 a child under 12 a year); funded hours for working parents (Childcare Act 2016 s. 1;
  Childcare (Free of Charge for Working Parents) (England) Regulations 2022: 30 hours for 38 weeks from 9 months to
  school age, 15 more hours at 3); both need each parent to expect earnings of 16 hours a week at the national minimum
  wage (£12.21 / £12.71) and adjusted net income not above £100,000 (Childcare Payments (Eligibility) Regulations 2015
  regs. 9, 15).
-/

namespace UkGlobal.Cover
open TaxKernel TaxKernel.Global Lean

/-! ## JSON helpers -/
def jv (j : Json) (k : String) : Json := j.getObjValD k
def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok Json.null => false | .ok _ => true | .error _ => false
def num (j : Json) (k : String) : Int := intField j k
def flag (j : Json) (k : String) : Bool := boolField j k
def str (j : Json) (k : String) : String := strField j k
def arr (j : Json) (k : String) : List Json := (arrField j k).toList
def setI (j : Json) (k : String) (v : Int) : Json := j.setObjVal! k (toJson v)
def addI (j : Json) (k : String) (d : Int) : Json := if d == 0 then j else setI j k (num j k + d)
def mapAdults (h : Json) (f : Nat → Json → Json) : Json :=
  h.setObjVal! "adults" (Json.arr ((arr h "adults").zipIdx.map (fun (a, i) => f i a)).toArray)
def bp (x r : Int) : Int := x * r / 10000
def anyKey (j : Json) (ks : List String) : Bool := ks.any (has j)
/-- pence of a JSON number (two decimals, half up) -/
def pence (j : Json) (k : String) : Int :=
  match j.getObjVal? k with
  | .ok (.num n) => let d : Int := (10 : Int) ^ n.exponent; (2 * n.mantissa * 100 + d) / (2 * d)
  | _ => 0
def penceJson (p : Int) : Json := Json.num { mantissa := p, exponent := 2 }

abbrev Line := List String → Json → Json

/-- The household object a line carries (a 1.x line is its own household). -/
def hh (g : CanonGlobal) : Json := g.household.raw
def adults (g : CanonGlobal) : List Json := arr (hh g) "adults"
def it (pj : Json) : Int := num pj "incomeTax"
def persons (pj : Json) : List Json := arr (jv pj "detail") "persons"
def person (pj : Json) (i : Nat) : Json := (persons pj).getD i Json.null

/-- Change in the 1.x income tax when the household line is changed. -/
def dIt (pit : Line) (args : List String) (h h' : Json) : Int := jsonIncomeTax (pit args h') - jsonIncomeTax (pit args h)

/-- Add an amount to adult `i`'s `pension` field: non-savings income without Class 1 contributions. -/
def addPension (h : Json) (i : Nat) (x : Int) : Json :=
  mapAdults h (fun k a => if k == i then addI a "pension" x else a)

/-! ## Year parameters -/
/-- FA 2004 s. 227(4)-(5) (2025-26): annual allowance charge stacked on Step 3 reduced net income (s. 227(4B))
using rate limits increased under FA 2004 s. 192(4)/(4A)/(4B) and ITA 2007 s. 414(2) (s. 227(4C)); under s. 227(5),
"The chargeable amount is not to be treated as income for any purpose of the Tax Acts." -/
def aaCharge25 (args : List String) (j : Json) (i : Nat) (excess : Int) : Int :=
  let hh := _root_.parseHousehold j
  let p := UkTax.paramsFor hh.year
  let o := UkTax.householdCalc p (UkGlobal.readingOf args) hh
  match o.results[i]? with
  | none => 0
  | some r =>
    let lo := r.t
    let hi := r.t + UkTax.gbp excess
    let ticks := match r.scot with
      | some s =>
        p.scotBasicRate * UkTax.overlap lo hi 0 s.basic
        + p.scotIntermediateRate * UkTax.overlap lo hi s.basic s.intermediate
        + p.scotHigherRate * UkTax.overlap lo hi s.intermediate s.higher
        + p.scotAdvancedRate * UkTax.overlap lo hi s.higher s.advanced
        + p.scotTopRate * UkTax.above lo hi s.advanced
      | none =>
        p.basicRate * UkTax.overlap lo hi 0 r.limits.brl
        + p.higherRate * UkTax.overlap lo hi r.limits.brl r.limits.hrl
        + p.additionalRate * UkTax.above lo hi r.limits.hrl
    let pence := UkTax.ticksToPence ticks
    (2 * pence + 100) / 200

/-- FA 2004 s. 227(4)-(5) (2026-27): same statutory stacking on `UkTax26.p2026` (`pitLine26`). -/
def aaCharge26 (args : List String) (j : Json) (i : Nat) (excess : Int) : Int :=
  let hh := { UkTax26R.parseHousehold j with year := 2026 }
  let p := UkTax26.p2026
  let o := UkTax26.householdCalc p (UkGlobal.Y2026.readingOf args) hh
  match o.results[i]? with
  | none => 0
  | some r =>
    let lo := r.t
    let hi := r.t + UkTax26.gbp excess
    let ticks := match r.scot with
      | some s =>
        p.scotBasicRate * UkTax26.overlap lo hi 0 s.basic
        + p.scotIntermediateRate * UkTax26.overlap lo hi s.basic s.intermediate
        + p.scotHigherRate * UkTax26.overlap lo hi s.intermediate s.higher
        + p.scotAdvancedRate * UkTax26.overlap lo hi s.higher s.advanced
        + p.scotTopRate * UkTax26.above lo hi s.advanced
      | none =>
        p.basicRate * UkTax26.overlap lo hi 0 r.limits.brl
        + p.higherRate * UkTax26.overlap lo hi r.limits.brl r.limits.hrl
        + p.additionalRate * UkTax26.above lo hi r.limits.hrl
    let pence := UkTax26.ticksToPence ticks
    (2 * pence + 100) / 200

structure Yr where
  y : Nat
  pit : Line
  aaCharge : List String → Json → Nat → Int → Int
  lowAdd : Int
  fuelMult : Int
  van : Int
  vanFuel : Int
  vctBp : Int
  badrBp : Int
  /-- monthly pence: single < 25, single 25+, joint both < 25, joint 25+ -/
  saS0 : Int
  saS1 : Int
  saJ0 : Int
  saJ1 : Int
  child1 : Int
  child : Int
  waLow : Int
  waHigh : Int
  twoChildLimit : Bool
  carerWeek : Int
  carerLimit : Int
  nmw : Int

def y25 : Yr where
  y := 2025
  pit := UkGlobal.pitLine
  aaCharge := aaCharge25
  lowAdd := 0
  fuelMult := 28200
  van := 4020
  vanFuel := 769
  vctBp := 3000
  badrBp := 1400
  saS0 := 31698
  saS1 := 40014
  saJ0 := 49755
  saJ1 := 62810
  child1 := 33900
  child := 29281
  waLow := 41100
  waHigh := 68400
  twoChildLimit := true
  carerWeek := 8330
  carerLimit := 19600
  nmw := 1221

def y26 : Yr where
  y := 2026
  pit := UkGlobal.Y2026.pitLine26
  aaCharge := aaCharge26
  lowAdd := 1
  fuelMult := 29200
  van := 4170
  vanFuel := 798
  vctBp := 2000
  badrBp := 1800
  saS0 := 33858
  saS1 := 42490
  saJ0 := 52834
  saJ1 := 66697
  child1 := 35188
  child := 30394
  waLow := 42700
  waHigh := 71000
  twoChildLimit := false
  carerWeek := 8645
  carerLimit := 20400
  nmw := 1271


/-! ## Benefits in kind (ITEPA 2003 Part 3 Chs. 6-7) -/

/-- s. 139 appropriate percentage (whole points), before the diesel supplement. -/
def carPct (lowAdd co2 rangeMiles : Int) : Int :=
  if co2 ≤ 0 then 3 + lowAdd
  else if co2 ≤ 50 then
    (if rangeMiles ≥ 130 then 3 else if rangeMiles ≥ 70 then 6 else if rangeMiles ≥ 40 then 9
     else if rangeMiles ≥ 30 then 13 else 15) + lowAdd
  else if co2 < 75 then min 37 (16 + (co2 - 50) / 5 + lowAdd)
  else min 37 (21 + (co2 - 75) / 5)

/-- s. 115: a vehicle given as a van is taxed as one (a double-cab pick-up only if acquired before 6 April 2025). -/
def vanTreated (a : Json) : Bool :=
  flag a "vanProvided" && (!flag a "vanDoubleCabPickup" || (has a "vanAcquiredDate" && decide (str a "vanAcquiredDate" < "2025-04-06")))

def carPctOf (Y : Yr) (a : Json) : Int :=
  let miles := (num a "carElectricRangeKm" * 1000 + 1608) / 1609
  let fuel := str a "carFuelType"
  min 37 (carPct Y.lowAdd (num a "carCo2") miles + (if fuel == "diesel" && !flag a "carRde2" then 4 else 0))

/-- Cash equivalent of the car and car fuel benefits (ss. 120-153). -/
def carBenefit (Y : Yr) (a : Json) : Int :=
  let lp := num a "carListPrice"
  if lp ≤ 0 || vanTreated a then 0 else
  let p := carPctOf Y a
  let price := pos (lp - min 5000 (pos (num a "carCapitalContribution")))
  let days := min 365 (pos (num a "carDaysUnavailable"))
  let full := price * p / 100
  let car := pos (full - full * days / 365 - pos (num a "carEmployeeContribution"))
  let fuel := if flag a "carFuelProvided" && str a "carFuelType" != "electric" then
      let f := Y.fuelMult * p / 100; f - f * days / 365 else 0
  car + fuel

/-- Van and van fuel benefits (ss. 154-164). -/
def vanBenefit (Y : Yr) (a : Json) : Int :=
  if !vanTreated a || flag a "vanRestrictedPrivateUse" || flag a "vanZeroEmission" then 0
  else Y.van + (if flag a "vanFuelProvided" then Y.vanFuel else 0)

def bik (Y : Yr) (a : Json) : Int := carBenefit Y a + vanBenefit Y a

def bikKeys : List String := ["carListPrice", "vanProvided"]

/-- ITEPA 2003 ss. 120, 149, 154(1), 155(1B)(b), 160(1), 161(b): car, van and fuel cash equivalents are treated as
earnings from the employment for the tax year ("the cash equivalent of the benefit of the van is to be treated as
earnings from the employment for that year", s. 154(1); s. 160(1)) and therefore enter total income, net income and
ITA 2007 ss. 10, 12A-12B, 23, 35(2)-(3), 58 adjusted net income in the annual progressive income tax computation. -/
def hAfterBik (Y : Yr) (h : Json) : Json :=
  let xs := (arr h "adults").zipIdx.filter (fun (a, _) => anyKey a bikKeys)
  xs.foldl (fun acc (a, i) => addPension acc i (bik Y a)) h

def bikCharges (Y : Yr) (args : List String) (g : CanonGlobal) : List Charge :=
  let h := hh g
  let xs := (adults g).zipIdx.filter (fun (a, _) => anyKey a bikKeys)
  if xs.isEmpty then [] else
  let h' := hAfterBik Y h
  let tot := isum (xs.map (fun (a, _) => bik Y a))
  [flatCharge .pit "Income tax on car, van and fuel benefits" (dIt Y.pit args h h') (base := tot)
     (statute := "ITEPA 2003 ss. 114-164 (cash equivalents added to employment income; no Class 1 contributions)"),
   flatCharge .sscEmployer "Class 1A contributions on benefits" (bp tot 1500) (base := tot) (level := .social)
     (bearer := .employer) (statute := "SSCBA 1992 s. 10 (15 % of the cash equivalents)")]

/-! ## Foreign income and gains (FA 2025 Sch. 9; ITTOIA 2005 Parts 4-5; ITA 2007 ss. 10, 12A-12B, 23, 35(2)-(3), 58) -/
def figKeys : List String := ["foreignInterest", "foreignDividends", "foreignGains", "figClaim"]

def figQualifies (a : Json) : Bool :=
  flag a "figClaim" && 1 ≤ num a "ukResidenceYear" && num a "ukResidenceYear" ≤ 4 && num a "yearsNonResidentBefore" ≥ 10

/-- Stack foreign income and gains (or loss of personal allowance / annual exempt amount on a FIG claim) on top of
`h0` (which already includes BIK earnings under ITEPA 2003 ss. 120-164), so arising foreign savings/dividends and
employment benefits combine in net income and ITA 2007 s. 58 adjusted net income (ITA 2007 ss. 10, 12A-12B, 35(2)-(3)). -/
def figStep (Y : Yr) (args : List String) (h0 : Json) : Json × List Charge :=
  let xs := (arr h0 "adults").zipIdx.filter (fun (a, _) => anyKey a figKeys)
  xs.foldl (fun (accH, accCs) (a, i) =>
    if figQualifies a then
      let pj := Y.pit args accH
      let pa := num (person pj i) "personalAllowance"
      let hPa := if pa > 0 then addPension accH i pa else accH
      let lostPa := if pa > 0 then dIt Y.pit args accH hPa else 0
      let cg := num hPa "capitalGains"
      let hNext := if cg > 0 then addI hPa "capitalGains" (min 3000 cg) else hPa
      let lostAea := if cg > 0 then dIt Y.pit args hPa hNext else 0
      (hNext, accCs ++ [flatCharge .pit "Foreign income and gains of a new resident (claim)" (lostPa + lostAea)
         (base := num a "foreignInterest" + num a "foreignDividends" + num a "foreignGains") (event := s!"adult {i + 1}")
         (statute := "ITTOIA 2005 ss. 845A-845F, TCGA 1992 ss. 16ZA-16ZD (FA 2025 Sch. 9): foreign income and gains not taxable; no personal allowance, no annual exempt amount")])
    else
      let hNext := addI (addI (addI accH "interest" (num a "foreignInterest")) "dividends" (num a "foreignDividends"))
        "capitalGains" (num a "foreignGains")
      let t := dIt Y.pit args accH hNext
      let cr := min (pos t) (pos (num a "foreignTaxPaid"))
      (hNext, accCs ++ [charge .pit "Income tax on foreign income and gains (arising basis)"
         (num a "foreignInterest" + num a "foreignDividends" + num a "foreignGains") id (fun _ => t) (credit := cr)
         (event := s!"adult {i + 1}")
         (statute := "ITTOIA 2005 Parts 4-5, TCGA 1992 s. 2 (arising basis); TIOPA 2010 s. 18 (credit up to the UK tax)")]))
    (h0, [])

def figCharges (Y : Yr) (args : List String) (g : CanonGlobal) : List Charge :=
  let xs := (adults g).zipIdx.filter (fun (a, _) => anyKey a figKeys)
  if xs.isEmpty then [] else (figStep Y args (hAfterBik Y (hh g))).2

def hAfterBikFig (Y : Yr) (args : List String) (h : Json) : Json :=
  let h1 := hAfterBik Y h
  if ((arr h "adults").zipIdx.filter (fun (a, _) => anyKey a figKeys)).isEmpty then h1
  else (figStep Y args h1).1

/-! ## Carer's Allowance (taxable, ITEPA 2003 ss. 660-661) -/
/-- SSCBA 1992 s. 70(1)(b), SI 1976/409 reg. 8(1), (3): estimate the tax and contributions
on employment and self-employment earnings only, not the liability on other income. -/
def carerEarningsPit (Y : Yr) (args : List String) (h : Json) : Json :=
  let earnings := mapAdults h (fun _ adult => setI adult "pension" 0)
  Y.pit args (["interest", "dividends", "capitalGains", "rentalIncome"].foldl
    (fun income field => setI income field 0) earnings)

def carerPaid (Y : Yr) (pj : Json) (h : Json) (a : Json) (i : Nat) : Int :=
  let p := person pj i
  let gross := (num a "wages" + num a "selfEmployment") * 100
  let ded := pence p "liability" + pence p "class1" + pence p "class4"
    + (if i == 0 then num h "pensionContributions" * 50 else 0)
  if pos (gross - ded) ≤ Y.carerLimit * 52 then Y.carerWeek * 52 / 100 else 0

def carerAwards (Y : Yr) (args : List String) (h : Json) : List (Nat × Int) :=
  let claimants := (arr h "adults").zipIdx.filter (fun (a, _) => flag a "carersAllowanceClaim")
  if claimants.isEmpty then [] else
  let earnedPit := carerEarningsPit Y args h
  claimants.map (fun (a, i) => (i, carerPaid Y earnedPit h a i))

def hAfterCarer (Y : Yr) (args : List String) (h : Json) : Json :=
  (carerAwards Y args h).foldl (fun acc (i, amount) => addPension acc i amount) (hAfterBikFig Y args h)

def carerCharges (Y : Yr) (args : List String) (g : CanonGlobal) : List Charge :=
  let h := hh g
  let awards := carerAwards Y args h
  if awards.isEmpty then [] else
  let hBase := hAfterBikFig Y args h
  let h' := awards.foldl (fun acc (i, amount) => addPension acc i amount) hBase
  [flatCharge .pit "Income tax on Carer's Allowance" (dIt Y.pit args hBase h')
     (base := isum (awards.map (·.2))) (statute := "ITEPA 2003 ss. 660-661 (taxable)")]

/-! ## Pensions (FA 2004 Part 4) -/
def penKeys : List String :=
  ["employerPlanContributions", "unusedAnnualAllowance", "pensionLumpSum", "moneyPurchaseAccessed"]

def pclsTaxable (a : Json) : Int :=
  let lump := pos (num a "pensionLumpSum")
  let recyc := pos (num a "pensionLumpSumRecycled")
  let unauth := lump > 7500 && recyc * 10 > lump * 3
  if lump == 0 || unauth then 0 else pos (lump - 268275)

def hAfterOptionalIncome (Y : Yr) (args : List String) (h : Json) : Json :=
  let h3 := hAfterCarer Y args h
  let xs := (arr h "adults").zipIdx.filter (fun (a, _) => pclsTaxable a > 0)
  xs.foldl (fun acc (a, i) => addPension acc i (pclsTaxable a)) h3

def penCharges (Y : Yr) (args : List String) (g : CanonGlobal) : List Charge :=
  let h := hh g
  let xs := (adults g).zipIdx.filter (fun (a, _) => anyKey a penKeys)
  if xs.isEmpty then [] else
  let h3 := hAfterCarer Y args h
  let h4 := hAfterOptionalIncome Y args h
  let pj := Y.pit args h4
  let (_, pclsMap) := (xs.filter (fun (a, _) => pclsTaxable a > 0)).foldl (fun (accH, accM) (a, i) =>
    let over := pclsTaxable a
    let hNext := addPension accH i over
    (hNext, accM ++ [(i, dIt Y.pit args accH hNext)])) (h3, ([] : List (Nat × Int)))
  xs.flatMap fun (a, i) =>
    let emp := pos (num a "employerPlanContributions")
    let own := if i == 0 then pos (num h "pensionContributions") else 0
    let input := emp + own
    let net := num (person pj i) "netIncome"
    let adj := net + emp
    let aa0 : Int := if net > 200000 && adj > 260000 then max 10000 (60000 - (adj - 260000) / 2) else 60000
    let mpaa := flag a "moneyPurchaseAccessed"
    let aa := if mpaa then min aa0 10000 else aa0 + pos (num a "unusedAnnualAllowance")
    let excess := pos (input - aa)
    let aaCh := if excess > 0 then
        [flatCharge .pit "Annual allowance charge" (Y.aaCharge args h4 i excess) (base := excess)
          (event := s!"adult {i + 1}")
          (statute := "FA 2004 s. 227(4)-(5) (stacked on Step 3 reduced net income, s. 227(4B), with s. 192(4)/s. 414(2) extended limits, s. 227(4C); chargeable amount not treated as income, s. 227(5)), ss. 227ZA, 227B, 228, 228ZA, 228A")]
      else [flatCharge .pit "Annual allowance charge" 0 (base := input) (event := s!"adult {i + 1}")
          (statute := "FA 2004 ss. 227-228A (input within the annual allowance and carried-forward allowance)")]
    let lump := pos (num a "pensionLumpSum")
    let recyc := pos (num a "pensionLumpSumRecycled")
    let unauth := lump > 7500 && recyc * 10 > lump * 3
    let fund := num a "pensionFundValue"
    let lumpCh := if lump = 0 then [] else
      if unauth then
        [flatCharge .pit "Unauthorised payments charge (recycled lump sum)"
           (bp lump 4000 + (if fund > 0 && lump * 4 ≥ fund then bp lump 1500 else 0)) (base := lump)
           (event := s!"adult {i + 1}")
           (statute := "FA 2004 Sch. 29 para. 3A, s. 208 (40 %), s. 209 (15 % surcharge at 25 % of the fund)")]
      else
        let overTax := match pclsMap.find? (fun (k, _) => k == i) with | some (_, t) => t | none => 0
        [flatCharge .pit "Income tax on pension commencement lump sum" overTax
           (base := lump) (event := s!"adult {i + 1}")
           (statute := "FA 2004 Sch. 29 para. 1 (tax-free up to the lump sum allowance, £268,275); excess taxed as pension income")]
    aaCh ++ lumpCh

/-! ## Income tax reductions for investment (ITA 2007 Parts 5, 5A, 6) -/
def invKeys : List String := ["vctSubscription", "eisSubscription", "seisSubscription", "vctDividends"]

def invRelief (Y : Yr) (a : Json) : Int :=
  let vct := bp (min 200000 (pos (num a "vctSubscription" - num a "vctSaleProceedsLinked"))) Y.vctBp
  let eisAmt := pos (num a "eisSubscription")
  let kic := pos (num a "eisKnowledgeIntensiveSubscription")
  let eisCap := if eisAmt > 1000000 && kic > 0 then min 2000000 (1000000 + kic) else 1000000
  let eis := bp (min eisCap eisAmt) 3000
  let seis := bp (min 200000 (pos (num a "seisSubscription"))) 5000
  vct + eis + seis

def invCharges (Y : Yr) (args : List String) (g : CanonGlobal) : List Charge :=
  let xs := (adults g).zipIdx.filter (fun (a, _) => anyKey a invKeys)
  if xs.isEmpty then [] else
  let pj := Y.pit args (hAfterOptionalIncome Y args (hh g))
  xs.flatMap fun (a, i) =>
    let liab := pos (num (person pj i) "liability")
    let r := min liab (invRelief Y a)
    [charge .pit "Income tax reductions (VCT, EIS, SEIS)"
       (num a "vctSubscription" + num a "eisSubscription" + num a "seisSubscription") id (fun _ => 0)
       (credit := r) (refundable := true) (event := s!"adult {i + 1}")
       (statute := "ITA 2007 ss. 158, 257AB, 262-264A (relief limited to the liability, s. 27); ITTOIA 2005 s. 709 (VCT dividends exempt)")]
    ++ (if num a "vctDividends" > 0 then
          [flatCharge .pit "Income tax on VCT dividends" 0 (base := num a "vctDividends") (event := s!"adult {i + 1}")
            (statute := "ITTOIA 2005 s. 709 (exempt)")] else [])

/-! ## Universal Credit, Tax-Free Childcare and funded hours (added to the PIT line's `benefits`) -/

def ucMonthly (Y : Yr) (pj : Json) (h : Json) (carerPence : Int) : Int :=
  let as := arr h "adults"
  let couple := as.length ≥ 2
  let young := as.all (fun a => num a "age" < 25)
  let sa := if couple then (if young then Y.saJ0 else Y.saJ1) else (if young then Y.saS0 else Y.saS1)
  let kids := (arr h "children").map (fun c => num c "age")
  let old : Int := if Y.y == 2025 then 9 else 10
  let nOld := (kids.filter (· ≥ old)).length
  let n := kids.length
  let nElem : Nat := if Y.twoChildLimit then max nOld (min n 2) else n
  let childEl : Int := if nElem == 0 then 0 else (if nOld > 0 then Y.child1 else Y.child) + ((nElem - 1 : Nat) : Int) * Y.child
  let housing := num h "ucHousingCosts" * 100 / 12
  let maxUc := sa + childEl + housing
  let earn := isum (as.map (fun a => num a "wages" + num a "selfEmployment"))
  let earnNet := pos (earn - it pj - pence pj "employeeSocial" / 100 - num h "pensionContributions") * 100 / 12
  let wa := if n > 0 then (if housing > 0 then Y.waLow else Y.waHigh) else 0
  let unearned := isum (as.map (fun a => num a "pension")) * 100 / 12
    + carerPence / 12
  let cap := num h "ucCapital"
  let tariff := if cap > 6000 then ((cap - 6000 + 249) / 250) * 435 else 0
  if cap > 16000 then 0 else
  let award := pos (maxUc - bp (pos (earnNet - wa)) 5500 - unearned - tariff)
  let capThreshold := Y.nmw * 16 * 52 / 12
  let london := flag h "ucLondon"
  let bcap : Int := if couple || n > 0 then (if london then 211025 else 183500) else (if london then 141392 else 122942)
  if earnNet ≥ capThreshold then award else min award bcap

def childcare (Y : Yr) (pj : Json) (h : Json) : Int × Int :=
  let as := (arr h "adults").zipIdx
  let minEarn := Y.nmw * 16 * 52 / 100
  let ok := !as.isEmpty && as.all (fun (a, i) =>
    num a "wages" + num a "selfEmployment" ≥ minEarn && num (person pj i) "adjustedNetIncome" ≤ 100000)
  if !ok then (0, 0) else
  let kids := (arr h "children").map (fun c => num c "age")
  let under12 := (kids.filter (· ≤ 11)).length
  let tfc := min (bp (pos (num h "childCareExpenses")) 2000) (2000 * under12)
  let hours := isum (kids.map (fun k => if 1 ≤ k && k ≤ 2 then 1140 else if k == 3 then 570 else 0))
  (tfc, hours * pos (num h "childcareHourlyCost"))

/-- Scottish Child Payment Regulations 2020 (SSI 2020/351): £27.15 (2025-26) or £28.20 (2026-27) a week for each child
under 16 while the claimant gets a qualifying benefit; Universal Credit is the one computed here, so the payment stops
with the last penny of UC. Household `"region": "scotland"` (Scottish Government, up-rating for inflation 2026-27). -/
def scottishChildPayment (Y : Yr) (h : Json) (ucPence : Int) : Int :=
  if (str h "region").toLower != "scotland" || ucPence ≤ 0 then 0 else
  let weekly : Int := if Y.y == 2025 then 2715 else 2820
  let kids : Int := ((arr h "children").filter (fun c => num c "age" < 16)).length
  weekly * 52 * kids

def benefitKeys : List String := ["universalCreditClaim", "childCareExpenses", "childcareHourlyCost"]

def withBenefits (Y : Yr) (args : List String) (pj : Json) (h : Json) : Json :=
  let carer := (arr h "adults").zipIdx.any (fun (a, _) => flag a "carersAllowanceClaim")
  if !anyKey h benefitKeys && !carer then pj else
  let ca := isum ((carerAwards Y args h).map (·.2)) * 100
  let uc := if flag h "universalCreditClaim" then ucMonthly Y pj h ca * 12 else 0
  let (tfc, hrs) := if has h "childCareExpenses" || has h "childcareHourlyCost" then childcare Y pj h else (0, 0)
  let scp := scottishChildPayment Y h uc
  let add := uc + (tfc + hrs) * 100 + ca + scp
  (pj.setObjVal! "benefits" (penceJson (pence pj "benefits" + add))).setObjVal! "benefitsAdded"
    (Json.mkObj [("universalCredit", penceJson uc), ("taxFreeChildcare", penceJson (tfc * 100)),
                 ("fundedChildcareHours", penceJson (hrs * 100)), ("carersAllowance", penceJson ca),
                 ("scottishChildPayment", penceJson scp),
                 ("statute", Json.str "UC Regs 2013 regs. 22, 24, 24A, 36, 72, 79-83; SSCBA 1992 s. 70; Childcare Payments Act 2014; Childcare Act 2016 s. 1; Scottish Child Payment Regulations 2020")])

/-! ## Capital gains (TCGA 1992) -/
def dispKeys : List String :=
  ["businessAssetDisposal", "toEmployeeOwnershipTrust", "mainResidenceMonths", "spreadBet", "windingUpDistribution",
   "shareLossReliefClaim", "deeplyDiscountedSecurity", "replacementWithinDays"]

def rawDisposals (g : CanonGlobal) : List (Disposal × Json) :=
  let rs := arr g.raw "disposals"
  g.disposals.zipIdx.map (fun (d, i) => (d, rs.getD i Json.null))

def coverDisposals (g : CanonGlobal) : Bool := (rawDisposals g).any (fun (_, r) => anyKey r dispKeys)

/-- s. 396B conditions A-D. -/
def taar (d : Disposal) (r : Json) : Bool :=
  flag r "windingUpDistribution" && d.stakeBp ≥ 500 && flag r "closeCompany" && flag r "similarActivityWithinTwoYears"
    && flag r "mainPurposeIncomeTax"

/-- Gain left chargeable at the main rates (private residence, betting, EOT), before BADR. -/
def chargeableMain (Y : Yr) (d : Disposal) (r : Json) : Int :=
  if flag r "spreadBet" || (flag r "shareLossReliefClaim" && d.gain < 0) || flag r "deeplyDiscountedSecurity" then 0
  else if taar d r then 0
  -- TCGA 1992 s. 105 (1) (b) (same day) and s. 106A (5) (the 30 days after): shares disposed of are identified with
  -- shares of the same class acquired then (`replacementWithinDays`, 0 = same day), at the price of the new shares
  -- (taken as the proceeds): no gain or loss on them, the earlier holding stays in the s. 104 pool
  else if (d.kind == .listedShares || d.kind == .unlistedShares) && has r "replacementWithinDays"
      && 0 ≤ num r "replacementWithinDays" && num r "replacementWithinDays" ≤ 30 then 0
  else if flag r "toEmployeeOwnershipTrust" then
    (if Y.y == 2025 && !(has r "date" && !decide (str r "date" < "2025-11-26")) then 0 else bp (pos d.gain) 5000)
  else if d.kind.isRealEstate && has r "mainResidenceMonths" && d.heldMonths > 0 then
    let own : Int := d.heldMonths
    let res : Int := min own (num r "mainResidenceMonths" + (if num r "mainResidenceMonths" > 0 then 9 else 0))
    pos d.gain - pos d.gain * res / own
  else if d.kind.isRealEstate && d.mainHome then 0
  else d.gain

def badrGain (r : Json) (d : Disposal) : Bool :=
  flag r "businessAssetDisposal" && !flag r "toEmployeeOwnershipTrust" && !taar d r

def cgtCharges (Y : Yr) (args : List String) (g : CanonGlobal) : List Charge :=
  let ds := rawDisposals g
  let used := isum ((adults g).map (fun a => num a "businessAssetDisposalReliefUsed"))
  let bGross := pos (isum ((ds.filter (fun (d, r) => badrGain r d)).map (fun (d, r) => chargeableMain Y d r)))
  let b := min bGross (pos (1000000 - used))
  let other := isum ((ds.filter (fun (d, r) => !badrGain r d)).map (fun (d, r) => chargeableMain Y d r)) + (bGross - b)
  let h := hh g
  let pit := fun (x : Int) => it (Y.pit args (addI h "capitalGains" x)) + num (jv (Y.pit args (addI h "capitalGains" x)) "surtaxes") "capitalGainsTax"
  let base := pit 0
  let withB := pit b
  let aeaLeft := pos (3000 - pos (num h "capitalGains"))
  let badrTax := bp (pos (b - aeaLeft)) Y.badrBp
  let otherTax := if other ≤ 0 then 0 else pit (b + pos other) - withB
  let _ := base
  let dist := isum ((ds.filter (fun (d, r) => taar d r)).map (fun (d, _) => pos d.gain))
  [flatCharge .pit "Capital gains tax (disposals)" (badrTax + otherTax) (base := isum (ds.map (fun (d, _) => d.gain)))
     (event := "disposals")
     (statute := s!"TCGA 1992 ss. 1H, 169H-169S (rate {Y.badrBp / 100} %, £1,000,000 lifetime), 222-223 (residence and final 9 months), 236H, 51 (1); annual exempt amount set first against the relieved gains")]
  ++ (if dist > 0 then
        [flatCharge .pit "Income tax on winding-up distributions treated as dividends"
           (dIt Y.pit args h (addI h "dividends" dist)) (base := dist) (event := "disposals")
           (statute := "ITTOIA 2005 s. 396B (conditions A-D)")] else [])

/-! ## Checks -/
#guard carPct 0 0 0 == 3
#guard carPct 1 0 0 == 4
#guard carPct 0 120 0 == 30
#guard carPct 0 170 0 == 37
#guard carPct 1 72 0 == 21
#guard carPct 0 72 0 == 20
#guard carPct 0 40 75 == 6
#guard carBenefit y25 (Json.mkObj [("carListPrice", toJson (40000 : Int)), ("carCo2", toJson (120 : Int)), ("carFuelType", Json.str "petrol")]) == 12000
#guard carBenefit y25 (Json.mkObj [("carListPrice", toJson (40000 : Int)), ("carCo2", toJson (0 : Int)), ("carFuelType", Json.str "electric")]) == 1200
#guard vanBenefit y26 (Json.mkObj [("vanProvided", Json.bool true), ("vanFuelProvided", Json.bool true)]) == 4968
-- FA 2004 s. 227(4)-(5), s. 227ZA(1)(b), s. 192(4): wages £55,982, RAS £219,960 (relieved £55,982), MPAA £10,000 ->
-- chargeable £209,960 stacked on Step 3 £43,412 with limits £93,682 / £181,122 -> £77,542.50 (£77,543 half-up).
#guard aaCharge25 [] (Json.mkObj [("adults", Json.arr #[Json.mkObj [("age", toJson (45 : Int)), ("wages", toJson (55982 : Int))]]), ("pensionContributions", toJson (219960 : Int)), ("year", toJson (2025 : Int))]) 0 209960 == 77543
#guard aaCharge26 [] (Json.mkObj [("adults", Json.arr #[Json.mkObj [("age", toJson (45 : Int)), ("wages", toJson (55982 : Int))]]), ("pensionContributions", toJson (219960 : Int)), ("year", toJson (2026 : Int))]) 0 209960 == 77543
-- ITEPA 2003 ss. 154(1), 155(1B)(b), 160(1), 161(b) & ITA 2007 ss. 10, 12A-12B, 23, 35(2)-(3), 58:
-- wages £55,982 + van/fuel (£4,020+£769=£4,789 in 2025-26; £4,170+£798=£4,968 in 2026-27) + foreign interest £43,798
-- -> ANI £104,569 (PA £10,286, IT £29,973) in 2025-26 and ANI £104,748 (PA £10,196, IT £30,081) in 2026-27.
#guard
  let h25 := Json.mkObj [("adults", Json.arr #[Json.mkObj [("age", toJson (45 : Int)), ("wages", toJson (55982 : Int)), ("vanProvided", Json.bool true), ("vanFuelProvided", Json.bool true), ("foreignInterest", toJson (43798 : Int))]]), ("year", toJson (2025 : Int))]
  jsonIncomeTax (y25.pit [] (hAfterBikFig y25 [] h25)) == 29973
#guard
  let h26 := Json.mkObj [("adults", Json.arr #[Json.mkObj [("age", toJson (45 : Int)), ("wages", toJson (55982 : Int)), ("vanProvided", Json.bool true), ("vanFuelProvided", Json.bool true), ("foreignInterest", toJson (43798 : Int))]]), ("year", toJson (2026 : Int))]
  jsonIncomeTax (y26.pit [] (hAfterBikFig y26 [] h26)) == 30081

end UkGlobal.Cover
