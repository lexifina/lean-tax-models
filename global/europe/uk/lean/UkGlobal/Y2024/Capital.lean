import UkGlobal.ChargeIds
import UkGlobal.Capital
import TaxKernel.Global2.Dated
import UkGlobal.FamilyIds

/-!
# United Kingdom 2024-25 (key 2024): 1100 CGT on disposals (builder 5, reviewer request 2026-11-22, kernel 2.13.1)

Kernel 2.13.1 answers a disposal from the key whose tax year holds its date: disposals dated 1.1-5.4.2025 (and the rest
of 2024-25) come here. Sources: lexifina `united-kingdom-law` (legislation.gov.uk texts).
* TCGA 1992 s. 1H (3) as in force before FA 2025: 10 % on gains within the unused basic rate band, 20 % above;
  s. 1H (1A): residential property gains 18 % / 24 % (from 6.4.2024).
* Finance Act 2025 (c. 8, enacted 20.3.2025) s. 7 (1) (b): in s. 1H (3) "for “10%” substitute “18%”" and "for “20%”
  substitute “24%”"; s. 7 (1) (a) omits s. 1H (1A) (one rate pair); s. 7 (3): "in relation to disposals made on or
  after 30 October 2024".
* s. 169N (3): business asset disposal relief (BADR) at 10 % (FA 2025 s. 8 (3): 14 % only from 6.4.2025); lifetime
  limit £1 million; s. 1I (4): BADR gains count first against the unused basic rate band.
* s. 1K: annual exempt amount £3,000 for 2024-25 (the 1.x Params value).

Computation: the 1.x model (`UkTax.householdCalc`) on a copy of its 2024-25 Params with the CGT rates of the regime and
no exempt amount; the exempt amount (£3,000 per adult: the 1.x splits a couple's gains in halves) is set against the
main-rate gains first, then BADR gains; BADR gains take the band first and pay 10 %. The regime is the line's event
date (all disposals of a line share it): before 30.10.2024 10 / 20 % (residential 18 / 24 %; a line mixing residential
and other gains before 30.10.2024 is grade C), from 30.10.2024 18 / 24 %. Assumptions (B): BADR for a business or an
unlisted holding of at least 5 % held 24 months (officer or employee condition taken as met), no earlier use of the
lifetime limit; most beneficial order of the exempt amount.
-/

namespace UkGlobal.Y2024.Capital
open TaxKernel TaxKernel.Global UkGlobal.Capital Lean

def cutover : String := "2024-10-30"

/-- the 1.x 2024-25 Params with the CGT rates `lo` / `hi` (1/100 %, as the 1.x `cgtLowerRate`) and no exempt amount -/
def params (lo hi : Int) : UkTax.Params :=
  { UkTax.paramsFor 2024 with cgtLowerRate := lo, cgtHigherRate := hi, cgtExemptAmount := 0 }

def lineWith (p : UkTax.Params) (args : List String) (j : Json) : Json :=
  let hh := _root_.parseHousehold j
  _root_.outputJson hh (UkTax.householdCalc p (UkGlobal.readingOf args) hh)

/-- the 1.x income tax and CGT with gains `x` added, less without them -/
def stacked (p : UkTax.Params) (args : List String) (c : HouseholdLine) (x : Int) : Int :=
  stackedTax (fun c => jsonIncomeTax (lineWith p args c.raw)) c { capitalGains := x }

def residential (d : Disposal) : Bool := (d.kind == .home || d.kind == .realEstate) && !d.mainHome

def badrQualifies (d : Disposal) : Bool :=
  decide (d.heldMonths ≥ 24) && (d.kind == .business || (d.kind == .unlistedShares && decide (d.stakeBp ≥ 500)))

def aea : Int := 3000
def badrLimit : Int := 1000000

/-- CGT 2024-25 with main rates `lo` / `hi` -/
def tax (lo hi : Int) (args : List String) (c : HouseholdLine) (ds : List Disposal) : Int :=
  let x := gains ds
  let b := min x (min badrLimit (pos (isum ((ds.filter badrQualifies).map chargeable))))
  let o := x - b
  let a := aea * (if c.adults.length ≥ 2 then 2 else 1)
  let o' := pos (o - a)
  let b' := pos (b - pos (a - o))
  stacked (params lo hi) args c (b' + o') - stacked (params lo hi) args c b' + b' * 10 / 100

/-- the main rates for disposals dated `date`; none: a line mixing residential and other gains before 30.10.2024 -/
def ratesOn (date : String) (ds : List Disposal) : Option (Int × Int) :=
  let res := ds.any (fun d => residential d && decide (chargeable d > 0))
  let oth := ds.any (fun d => !residential d && decide (chargeable d > 0))
  if decide (date < cutover) then
    (if res && oth then none else if res then some (1800, 2400) else some (1000, 2000))
  else some (1800, 2400)

def statuteOf (lo : Int) : String :=
  (if lo == 1000 then "TCGA 1992 s. 1H (3) as before FA 2025 s. 7 (10 % / 20 %, disposals before 30.10.2024)"
   else "TCGA 1992 s. 1H (3) as amended by FA 2025 s. 7 (18 % / 24 %, disposals from 30.10.2024; residential s. 1H (1A) 18 % / 24 %)")
  ++ "; s. 1K annual exempt amount £3,000; s. 169N (3) BADR 10 % (2024-25), s. 1I (4); ss. 222-223"

def charges (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company || g.disposals.isEmpty then [] else
  match ratesOn (eventDate g) g.disposals with
  | none => []
  | some (lo, hi) =>
    let x := gains g.disposals
    [charge .pit "Capital gains tax (disposals, 2024-25)" (isum (g.disposals.map (·.gain))) (fun _ => x)
       (fun _ => tax lo hi args g.household g.disposals) (event := "disposals") (onDisposal := true) (statute := statuteOf lo)
       (chargeId := some UkGlobal.ChargeIds.CapitalGainsTax)]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1100 CGT on disposals", id := some UkGlobal.FamilyIds.fam1100CgtOnDisposals, covers := [],
     run := fun args g prev => charges args g }]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity != .company && (ratesOn (eventDate g) g.disposals).isNone then
     ["1100 Capital gains tax 2024-25: residential and other gains on one line dated before 30.10.2024 (rates 18/24 % and 10/20 %, allocation of the band and exempt amount) not modelled (grade C)"] else [])
  ++ (if g.disposals.any badrQualifies then ["1100 Capital gains tax 2024-25: business asset disposal relief at 10 % assumed (officer or employee condition met, no earlier use of the £1 million lifetime limit) (grade B)"] else [])
  ++ UkGlobal.Capital.unsupported args g |>.filter (fun s => !s.startsWith "business asset disposal relief")

/-! ## guards (1.x 2024-25 income tax: personal allowance £12,570, basic rate band £37,700) -/

def hh (s : String) : HouseholdLine :=
  match Json.parse s with
  | .ok j => (match parseCanon j with | .ok c => c | .error _ => { id := "err" })
  | .error _ => { id := "err" }

def single : HouseholdLine := hh r#"{"id":"g","year":2024,"adults":[{"age":40,"wages":30000}]}"#
def shares (gain : Int) : Disposal := { kind := .listedShares, proceeds := gain + 10000, cost := 10000 }
def biz (gain : Int) : Disposal := { kind := .business, proceeds := gain + 10000, cost := 10000, heldMonths := 36 }
def flat (gain : Int) : Disposal := { kind := .realEstate, proceeds := gain + 10000, cost := 10000 }

-- the rates on both sides of 30.10.2024 (FA 2025 s. 7 (3)), residential 18/24 throughout, mixed lines before it C
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ratesOn "2024-10-29" [shares 20000] == some (1000, 2000)
#guard ratesOn "2024-10-30" [shares 20000] == some (1800, 2400)
#guard ratesOn "2025-02-01" [shares 20000] == some (1800, 2400)
#guard ratesOn "2024-10-29" [flat 20000] == some (1800, 2400)
#guard ratesOn "2024-10-29" [flat 20000, shares 5000] == none
#guard ratesOn "2025-02-01" [flat 20000, shares 5000] == some (1800, 2400)

-- £30,000 wages: taxable income 17,430, unused band 20,270. A £20,000 listed-shares gain: 17,000 after the exempt
-- amount, all in the band: 18 % = 3,060 (10 % before 30.10.2024 = 1,700). £40,000: 37,000 = 20,270 x 18 % + 16,730 x
-- 24 % = 7,663.80 (10/20 %: 2,027 + 3,346 = 5,373). BADR £100,000 + shares £20,000: BADR takes the band (s. 1I (4)),
-- 17,000 x 24 % = 4,080 + 10 % x 100,000 = 14,080 (20 %: 13,400). The exempt amount goes to the main-rate gains first,
-- the rest to BADR gains (£5,000 BADR alone: 10 % x 2,000 = 200).
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard tax 1800 2400 [] single [shares 20000] == 3060
#guard tax 1000 2000 [] single [shares 20000] == 1700
#guard tax 1800 2400 [] single [shares 40000] == 7664
#guard tax 1000 2000 [] single [shares 40000] == 5373
#guard tax 1800 2400 [] single [biz 100000, shares 20000] == 14080
#guard tax 1000 2000 [] single [biz 100000, shares 20000] == 13400
#guard tax 1800 2400 [] single [shares 2000] == 0
#guard tax 1800 2400 [] single [biz 5000] == 200

end UkGlobal.Y2024.Capital
