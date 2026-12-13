import CaGlobal.Y2026.Pit.Model
import CaTax.CwbStatus
import TaxKernel.Keys
import TaxKernel.KeyRead

-- Copied from the vendored 1.x `CaTax/Household.lean` by y2026/tools/pit_copy.py (namespace CaTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# The canonical household under Canadian (federal + Ontario) law, 2025

Mapping (conventions, stated once):
* Two adults are spouses when `married` is true or when the optional field `cohabiting` is true: ITA s. 248(1)
  "common-law partner" (a person who cohabits with the taxpayer in a conjugal relationship for a continuous
  12 months, or is a parent of the taxpayer's child and cohabits with the taxpayer) is treated as a spouse
  throughout the Act (s. 252(4) family terms; ss. 118, 122.5, 122.6, 122.7 "cohabiting spouse or common-law
  partner"); the Taxation Act, 2007 uses the federal definitions. Otherwise each adult is assessed alone and the first
  adult is the parent of the children.
* Investment income (interest, eligible dividends, capital gains, rent) is split equally between spouses (the
  contract's convention); pension contributions are RRSP contributions, split equally, each spouse deducting up to
  their own limit (earned income of the year stands in for the prior year's).
* `pension` is a life annuity from a registered pension plan: eligible pension income at any age (s. 118(7)) and
  eligible for splitting (s. 60.03, not applied by default: `--split-pension`).
* Gifts are claimed by the spouse with the higher taxable income (CRA allows either spouse to claim both).
* Benefits are those of the payment period whose base taxation year is the household's year (ITA s. 122.6: July of
  the next year to June of the year after; round 7: before, July of the same year was used, which pairs this year's
  income with the amounts of the period based on the previous year's income) with the household's income as the
  base-year income (`benefits` = CCB + Ontario child benefit + GST/HST credit + Ontario
  sales tax credit). The Canada workers benefit is a refundable federal credit for 2025 (in `incomeTax`).
* The Ontario Health Premium is reported as a surtax (`OntarioHealthPremium`); the OECD books it as an employee
  social contribution "payable on taxable income".
-/

namespace CaTax26
open TaxKernel Lean

/-- Children under 18 (CCB "qualified dependant", s. 122.6). -/
def kids (c : HouseholdLine) : List Nat := (c.children.map (·.age)).filter (· < 18)

/-- ITA s. 122.61(1): CCB for one year of the payment period, on adjusted family net income `afni`. -/
def ccb (ages : List Nat) (afni : Int) (y : YP := y2025) : Int :=
  let n := ages.length
  let e := y.ccbUnder6 * ((ages.filter (· < 6)).length : Int) + y.ccb6to17 * ((ages.filter (6 ≤ ·)).length : Int)
  let q := if afni ≤ y.ccbT1 then 0
    else if afni ≤ y.ccbT2 then pct (ccbRate1 n) (afni - y.ccbT1)
    else y.ccbFixed2 n + pct (ccbRate2 n) (afni - y.ccbT2)
  pos (e - q)

/-- OTA s. 104(5): Ontario child benefit, 12 months. -/
def ocb (n : Nat) (afni : Int) (y : YP := y2025) (annualPerChild : Option Int := none) : Int :=
  let total := pos (annualPerChild.getD (12 * y.ocbPerChildMonthly) * (n : Int) -
    pct ocbRate (pos (afni - y.ocbThreshold)))
  -- Ontario104(6.2): annual total "less than $2.01" is "deemed to be nil" (periods starting after2008).
  -- Nonindexed threshold; official URL/version/hash and scope in owners/CA/ocb_minimum.json.
  if total < 201 then 0 else total

/-- ITA s. 122.5(3)-shaped formula A − B for the GST/HST credit and its one-off variants, 12 months: adult amount
for the individual and the qualified relation or eligible dependant, `child` for each other dependant, `supp` for a
single parent, and for a single person without dependants the lesser of `supp` and `suppRate` of income over
`phaseIn`; reduced by `outRate` of adjusted income over `thr`. -/
def gstFormula (adult child supp phaseIn suppRate thr outRate : Int) (single : Bool) (n : Nat) (ownIncome afni : Int)
    (entitled1181b : Bool := false) : Int :=
  let a := adult
    + (if !single then adult else if n > 0 && entitled1181b then adult else 0)
    + child * ((if single && n > 0 && entitled1181b then n - 1 else n : Nat) : Int)
    + (if single && n > 0 then supp else 0)
    + (if single && n = 0 then min supp (pct suppRate (pos (ownIncome - phaseIn))) else 0)
  pos (a - pct outRate (pos (afni - thr)))

/-- ITA s. 122.5(3): GST/HST credit, 12 months (`single` = no qualified relation; `ownIncome` for the single
supplement); plus, for base taxation year 2024 (`y.gstTopUp`), the January 2026 one-time amount of s. 122.5(3.004)
(4.4): 0.25 × (A − B) − C with $1,047 / $552, 6 % over $11,337, 15 % over $45,521, C = the regular January payment
(one quarter of the year's s. 122.5(3) amount); a negative result is taken as nil. -/
def gstCredit (single : Bool) (n : Nat) (ownIncome afni : Int) (y : YP := y2025)
    (entitled1181b : Bool := false) : Int :=
  let reg := gstFormula y.gstAdult y.gstChild y.gstSingleSupp y.gstSuppPhaseIn gstSuppRate y.gstThreshold gstOutRate
    single n ownIncome afni entitled1181b
  let top := if y.gstTopUp then
      pos (divR .halfUp (gstFormula (dol 1047) (dol 552) (dol 552) (dol 11337) 600 (dol 45521) 1500 single n ownIncome afni entitled1181b) 4
        - divR .halfUp reg 4)
    else 0
  reg + top

/-- OTA s. 104.11: Ontario sales tax credit, 12 months. -/
def ostc (persons : Nat) (singleNoKids : Bool) (afni : Int) (y : YP := y2025) : Int :=
  pos (y.ostcPerPerson * (persons : Int) - pct ostcRate (pos (afni - (if singleNoKids then y.ostcThresholdSingle else y.ostcThresholdFamily))))

/-- ITA s. 122.7(2): Canada workers benefit of a family (`wi` working incomes, `ani` adjusted net incomes). Adults
under 19 qualify when they are a cohabiting spouse/common-law partner or a co-resident parent
(s. 122.7(1) "eligible individual", paragraphs (b)-(c)). -/
def cwb (family : Bool) (wi ani : List Int) (y : YP := y2025) : Int :=
  let wTot := sumInts wi
  let aTot := if family && wi.length = 2 then
      -- s. 122.7(1.3): the spouse with the lower working income deducts the lesser of it and $16,386
      let w1 := wi.headD 0
      let w2 := wi.getD 1 0
      let a1 := ani.headD 0
      let a2 := ani.getD 1 0
      if w1 < w2 then pos (a1 - min (pos w1) y.cwbSecondaryExemption) + a2
      else a1 + pos (a2 - min (pos w2) y.cwbSecondaryExemption)
    else sumInts ani
  let a := min (if family then y.cwbMaxFamily else y.cwbMaxSingle) (pct cwbInRate (pos (wTot - cwbWorkThreshold)))
  let b := pct cwbOutRate (pos (aTot - (if family then y.cwbOutFamily else y.cwbOutSingle)))
  pos (a - b)

/-- s. 60.03 pension income splitting: up to half of eligible pension income moved to the spouse. -/
structure Options where
  splitPension : Bool := false
  deriving Repr, Inhabited

structure PersonOut where
  p : Person
  inc : Income
  fed : FedResult
  on : OnResult
  deriving Inhabited

structure HouseholdOut where
  persons : List PersonOut
  fedTax : Int
  cwb : Int
  onTax : Int
  ohp : Int
  social : Int
  ccb : Int
  ocb : Int
  gst : Int
  ostc : Int
  afni : Int
  deriving Inhabited

/-- Optional extra input `wagesCents` (one number per adult): wages in cents, for the OECD check whose average wage
is not a whole number of dollars. -/
def wagesCents (c : HouseholdLine) : List (Option Int) :=
  match c.raw.getObjVal? TaxKernel.K.«wagesCents».name with
  | .ok (.arr a) => a.toList.map fun j => match j with
    | .num n => some (n.mantissa / ((10 : Int) ^ n.exponent))
    | _ => none
  | _ => []

/-- Optional extra inputs `investmentShare1` / `rrspShare1` (basis points, 0 to 10000): the share of the household's
investment income / RRSP contributions held by the first adult (default: equal split, the contract's convention).
Used by the allocation searches; the law attributes income to whoever owns the capital (ITA s. 74.1). -/
def share1 (c : HouseholdLine) (k : String) : Option Int := (c.int? k).map fun v => max 0 (min 10000 v)

/-- Spouses or common-law partners (ITA s. 248(1) "common-law partner"; kernel input field `cohabiting`). -/
def isSpouses (c : HouseholdLine) : Bool :=
  c.adults.length = 2 && (c.married || (c.bool? "cohabiting").getD false)

/-- CPP Act 12(1)(c), (1.1), (1.2), Regulations 83.1 (2025 and 2026):
"a retirement pension is payable" and "they make an election to exclude the income";
"shall commence to have effect on the first day of the month following" the election.
Official held C-8 FullText, current 2026-10-29, last amended 2024-12-17:
https://laws-lois.justice.gc.ca/eng/acts/C-8/FullText.html
SHA256 19976e7918bd111887e5262ccffe238064a282a93d5d742d5836238d572411c4.
Both dated provisions/hashes: jobs/owncab/cpp_election_sources.json.
`cppElectionValidFullYear` declares age at least 65 throughout the year, a valid
prescribed election supplied to every relevant employer, effective by January 1,
no effective revocation, compliance with the once-per-year restrictions, and no
separate 13(3) contribution election. It covers all represented earnings; partial
years and employer-specific mixtures require separate calculations.
`cppRetirementPensionPayable` separately declares CPP or provincial-plan pension
payable throughout that period; it does not add any pension receipt to income. -/
def cppElectionOf (raw : Json) : Bool :=
  (raw.getObjValAs? Bool "cppElectionValidFullYear").toOption.getD false &&
    (raw.getObjValAs? Bool "cppRetirementPensionPayable").toOption.getD false

def cppElectionNotes (c : HouseholdLine) : List String :=
  let adults := (c.raw.getObjValAs? (Array Json) "adults").toOption.getD #[]
  if adults.any (fun a => (a.getObjValAs? Bool "cppElectionValidFullYear").toOption.getD false) then
    ["CPP election: only declared valid full-year CPP Act 12(1)(c), (1.1), (1.2) conditions with pension payable exclude contributions. Midyear changes, employer-specific mixtures and section 13(3) contributions are not computed; pension receipts must be supplied separately."]
  else []

def toPersons (c : HouseholdLine) (o : Options) : List Person :=
  let n := c.adults.length
  let wc := wagesCents c
  let si := share1 c "investmentShare1"
  let sr := share1 c "rrspShare1"
  let split (s : Option Int) (x : Int) (i : Nat) : Int :=
    match s with
    | some b => let a := divR .halfUp (x * b) 10000; if i = 0 then a else x - a
    | none => if i = 0 then half1 x else half2 x
  let sh (x : Int) (i : Nat) : Int := if n = 2 then split si x i else x
  -- ITA s. 12(1)(c), 74.1(1) (2025 & 2026): interest is included in income of the taxpayer who receives it;
  -- two unmarried, non-cohabiting adults do not split undeclared deposit interest 50/50 by default.
  let shInterest (x : Int) (i : Nat) : Int :=
    if n = 2 then
      match si with
      | some _ => split si x i
      | none => if isSpouses c then split none x i else if i = 0 then x else 0
    else x
  let shr (x : Int) (i : Nat) : Int := if n = 2 then split sr x i else x
  let rawAdults := (c.raw.getObjValAs? (Array Json) "adults").toOption.getD #[]
  let ps := (c.adults.zipIdx).map fun (a, i) =>
    { cppElectionFullYear := cppElectionOf (rawAdults.getD i Json.null), age := a.age, wages := ((wc.getD i none).getD (dol a.wages)), se := dol a.selfEmployment, pension := dol a.pension,
      interest := dol (shInterest c.interest i), dividends := dol (sh c.dividends i),
      capitalGains := dol (sh c.capitalGains i), rent := dol (sh c.rentalIncome i),
      rrsp := dol (shr c.pensionContributions i) : Person }
  if o.splitPension && isSpouses c then
    match ps with
    | [a, b] =>
      -- move half of the larger pension to the spouse when it lowers the gap (s. 60.03(1) "split-pension amount")
      if a.pension > b.pension then
        let m := min (a.pension / 2) (pos ((a.pension - b.pension) / 2))
        [{ a with pension := a.pension - m }, { b with pension := b.pension + m }]
      else
        let m := min (b.pension / 2) (pos ((b.pension - a.pension) / 2))
        [{ a with pension := a.pension + m }, { b with pension := b.pension - m }]
    | l => l
  else ps

def household (c : HouseholdLine) (o : Options := {}) : HouseholdOut :=
  let y := ypFor c.year
  -- benefits: the payment period whose base taxation year is this income year (ITA s. 122.6)
  let yb := benefitParams c.year
  let ps := toPersons c o
  let incs := ps.map fun p => income p y
  let spouses := isSpouses c
  let ks := kids c
  let nk := ks.length
  let nets := incs.map (·.net)
  let familyNet := if spouses then sumInts nets else nets.headD 0
  -- who claims gifts and the Ontario dependant reduction: the spouse with the higher net income (s. 20(2))
  let hiIdx : Nat := if spouses && (nets.getD 1 0) > (nets.headD 0) then 1 else 0
  let fams : List Family := (List.range ps.length).map fun i =>
    { spouseNet := if spouses then some (nets.getD (1 - i) 0) else none
      eligibleDependant := !spouses && i = 0 && nk > 0
      onDependants := if i = hiIdx then nk else 0
      familyNet := if spouses then familyNet else nets.getD i 0
      gifts := if i = hiIdx then dol c.charitable else 0 }
  let rows := ((ps.zip incs).zip fams).map fun ((p, inc), f) =>
    ({ p, inc, fed := fedTax p inc f y, on := onTax p inc f y } : PersonOut)
  -- family benefits on adjusted family net income (s. 122.6 "adjusted income")
  let afni := if spouses then familyNet else nets.headD 0
  let ccbV := ccb ks afni yb
  -- Ontario104(5)/23(4), official Ministry2026: "up to $1,760 per child each year".
  -- Base2025 = July2026–June2027; use the annual cap, not twelve rounded monthly amounts.
  -- Income2026 needs July2027 figures, unread; existing carried reference unchanged.
  -- URL/version/hash/conditions: owners/CA/ocb_annual2026.json.
  let ocbAnnual := if c.year = 2025 then some 176000 else none
  let ocbV := if nk > 0 then ocb nk afni yb ocbAnnual else 0
  -- ITA s.122.5(3)(c), 2022-2026: the adult amount for a dependant requires
  -- entitlement to the s.118(1)(b) deduction; s.118(1)(b)(ii) requires actual
  -- support in a shared self-contained home and wholly dependent status.
  -- Declared false, the child amount in s.122.5(3)(d) applies.
  -- Official https://laws-lois.justice.gc.ca/eng/acts/I-3.3/FullText.html,
  -- current 2026-10-29, held ca/law/I-3.3.txt SHA256
  -- 23e41fca7534ba64748ba496b52eb4e2d280a379a8e551ed93a190efd2a73f0e.
  -- Undeclared, the s. 118(1)(b) entitlement is the one this model already grants in the credit above
  -- (`eligibleDependant`), so s. 122.5(3)(c) / (3.005)(c) read the same fact.
  let entitled1181b := (TaxKernel.K.«gstEligibleDependant1181b».optBool c.raw).getD (!spouses && nk > 0)
  let gstV := if spouses then gstCredit false nk 0 afni yb
    else sumInts ((List.range ps.length).map fun i =>
      gstCredit true (if i = 0 then nk else 0) (nets.getD i 0) (nets.getD i 0) yb (i == 0 && entitled1181b))
  let ostcV := if spouses then ostc (2 + nk) false afni yb
    else sumInts ((List.range ps.length).map fun i =>
      let k := if i = 0 then nk else 0
      ostc (1 + k) (k = 0) (nets.getD i 0) yb)
  -- ITA s. 122.7(1): working income includes "income ... from an office or employment", including s. 6 and s. 7 benefits.
  let wis := ps.map fun p => pos (p.wages + p.employmentBenefit) + p.se
  -- ITA122.7(1)(c): "parent of a child with whom the individual resides"; age19 is an alternative.
  -- Existing convention assigns resident children to first unpartnered adult; both dated keys.
  -- Official URL/version/hash and remaining conditions in owners/CA/cwb_parent_age.json.
  let elig : List Bool := ps.mapIdx fun i p =>
    decide (19 ≤ p.age) || (i == 0 && !c.children.isEmpty)
  let cwbOld := if spouses then cwb true wis nets y
    else sumInts ((List.range ps.length).map fun i =>
      if elig.getD i true then cwb (i = 0 && nk > 0) [wis.getD i 0] [nets.getD i 0] y else 0)
  -- ITA122.7(1)/(2)/(5)/(10): separate CWB status and under19 dependant facts, both native years.
  let cwbV := CaCwbStatus.calculate c spouses wis nets cwbOld (fun f w a => cwb f w a y)
  { persons := rows, fedTax := sumInts (rows.map (·.fed.tax)), cwb := cwbV,
    onTax := sumInts (rows.map (·.on.tax)), ohp := sumInts (rows.map (·.on.ohp)),
    social := sumInts (incs.map (·.social.total)), ccb := ccbV, ocb := ocbV, gst := gstV, ostc := ostcV, afni }

/-- Cents to whole dollars, half up (contract fields are whole units; `detail` keeps cents). -/
def toDollars (x : Int) : Int := divR .halfUp x 100

def personDetail (r : PersonOut) : Json :=
  Json.mkObj [
    ("age", Lean.toJson r.p.age),
    ("totalIncomeCents", Lean.toJson r.inc.total), ("netIncomeCents", Lean.toJson r.inc.net),
    ("taxableIncomeCents", Lean.toJson r.inc.taxable), ("grossUpCents", Lean.toJson r.inc.grossUp),
    ("taxableCapitalGainsCents", Lean.toJson r.inc.taxableGains), ("rrspDeductedCents", Lean.toJson r.inc.rrspDeducted),
    ("cppBaseCents", Lean.toJson r.inc.social.base), ("cppEnhancedCents", Lean.toJson r.inc.social.enhanced),
    ("cppSelfEmployedCents", Lean.toJson r.inc.social.seTotal), ("eiCents", Lean.toJson r.inc.social.ei),
    ("fedBasicTaxCents", Lean.toJson r.fed.basicTax), ("bpaCents", Lean.toJson r.fed.bpa),
    ("fedSpouseOrDependantAmountCents", Lean.toJson r.fed.spouseAmount), ("ceaCents", Lean.toJson r.fed.cea),
    ("fedCreditAmountsCents", Lean.toJson r.fed.creditAmounts), ("fedNrtcCents", Lean.toJson r.fed.nrtc),
    ("fedGiftCreditCents", Lean.toJson r.fed.giftCredit), ("fedDtcCents", Lean.toJson r.fed.dtc),
    ("fedTaxCents", Lean.toJson r.fed.tax),
    ("onBasicTaxCents", Lean.toJson r.on.basicTax), ("onNrtcCents", Lean.toJson r.on.nrtc),
    ("onSurtaxCents", Lean.toJson r.on.surtax), ("onDtcCents", Lean.toJson r.on.dtc),
    ("onTaxReductionCents", Lean.toJson r.on.reduction), ("onLiftCents", Lean.toJson r.on.lift),
    ("onTaxCents", Lean.toJson r.on.tax), ("onHealthPremiumCents", Lean.toJson r.on.ohp)]

def out (o : Options) (c : HouseholdLine) : Out :=
  let h := household c o
  let incomeTaxC := h.fedTax - h.cwb
  let benefitsC := h.ccb + h.ocb + h.gst + h.ostc
  let big := (c.capitalGains > 0 || c.dividends > 0) &&
    sumInts (h.persons.map (·.inc.taxable)) > dol 173205
  Out.make c "CA" "CAD" (toDollars incomeTaxC) (surtaxes := [("OntarioHealthPremium", toDollars h.ohp)])
    (localIncomeTax := toDollars h.onTax) (employeeSocial := toDollars h.social) (benefits := toDollars benefitsC)
    (detail := [Out.dStr "taxYear" s!"{(ypFor c.year).year} (calendar); benefits for July {(benefitParams c.year).year} to June {(benefitParams c.year).year + 1} (base taxation year {c.year})",
      Out.dStr "region" "Ontario",
      Out.d "fedTaxCents" h.fedTax, Out.d "cwbCents" h.cwb, Out.d "onTaxCents" h.onTax,
      Out.d "onHealthPremiumCents" h.ohp, Out.d "cppEiCents" h.social,
      Out.d "ccbCents" h.ccb, Out.d "ocbCents" h.ocb, Out.d "gstCreditCents" h.gst, Out.d "ostcCents" h.ostc,
      Out.d "afniCents" h.afni, Out.d "incomeTaxCents" incomeTaxC, Out.d "benefitsCents" benefitsC,
      Out.dBool "pensionSplit" o.splitPension,
      ("persons", Json.arr (h.persons.map personDetail).toArray)])
    (unsupported := ["alternative minimum tax (ITA Division E.1)" ++ (if big then ": may apply to this household" else ""),
      "Ontario energy and property tax credit (rent/property tax not in the household)",
      "Canada child benefit monthly rounding and the $20 lump-sum rule",
      "provinces other than Ontario"] ++ cppElectionNotes c
      ++ (if c.year < 2025 then ["RRSP dollar limit: the 2025 amount ($32,490) is used for this year"] else [])
      ++ (if c.year < 2022 || c.year > 2026 then [s!"tax year {c.year} not modelled: computed with the {(ypFor c.year).year} parameters"] else [])
      -- Y2026 (builder 2)
      ++ (if c.year = 2026 then ["tax year 2026: OCB/OSTC payment-year limitations remain"] else []))

def country : Country :=
  { code := "CA", name := "Canada (federal + Ontario)", currency := "CAD", year := "2025",
    compute := out {}, computeWith := fun args c => out { splitPension := args.contains "--split-pension" } c }

end CaTax26

namespace CaTax26
open TaxKernel

/-- Net income of the household in cents (contract: gross − taxes − contributions + benefits), unrounded. -/
def netCents (c : HouseholdLine) (o : Options := {}) : Int :=
  let h := household c o
  dol c.gross - (h.fedTax - h.cwb) - h.onTax - h.ohp - h.social + (h.ccb + h.ocb + h.gst + h.ostc)

end CaTax26

-- B2 statute tests: begin (2025 and benefit year July 2025 - June 2026, cents; expected values hand-computed from the amounts quoted in Params.lean; not the model's output)
-- provenance: statute (CPP Act ss. 8(1), 11.1, 19: 4,95 % + 1,00 % between the basic exemption $3,500 and the YMPE $71,300; s. 8(1.2): 4 % between the YMPE and the YAMPE $81,200; s. 12: contributions from 18 and before 70; EI Act s. 67: 1,64 % up to $65,700, quoted): wages $3,500 / $3,501 / $71,300 / $71,301 / $81,200 / $90,000; age 70; self-employed $71,300
#guard (CaTax26.social 40 350000 0).base == 0
#guard (CaTax26.social 40 350100 0).base == 5
#guard (CaTax26.social 40 350100 0).ei == 5742
#guard (CaTax26.social 40 7130000 0).base == 335610
#guard (CaTax26.social 40 7130000 0).enhanced == 67800
#guard (CaTax26.social 40 7130000 0).ei == 107748
#guard (CaTax26.social 40 7130100 0).enhanced == 67804
#guard (CaTax26.social 40 8120000 0).enhanced == 107400
#guard (CaTax26.social 40 9000000 0).enhanced == 107400
#guard (CaTax26.social 40 9000000 0).base == 335610
#guard (CaTax26.social 70 7130000 0).base == 0
#guard (CaTax26.social 70 7130000 0).ei == 107748
#guard (CaTax26.social 40 0 7130000).seTotal == 806820
#guard (CaTax26.social 40 0 7130000).seCreditPart == 335610
-- provenance: statute (ITA s. 118(1.1): $16,129, reduced to $14,538 between $177,882 and $253,414; s. 118(2): age amount $9,028 less 15 % of income over $45,522, quoted): net income $177,882 / $253,414 / $300,000; $45,522 / $55,522 / $200,000
#guard CaTax26.bpa (CaTax26.dol 177882) == 1612900
#guard CaTax26.bpa (CaTax26.dol 253414) == 1453800
#guard CaTax26.bpa (CaTax26.dol 300000) == 1453800
#guard CaTax26.ageTaper.amount (CaTax26.dol 45522) == 902800
#guard CaTax26.ageTaper.amount (CaTax26.dol 55522) == 752800
#guard CaTax26.ageTaper.amount (CaTax26.dol 200000) == 0
-- provenance: statute (ITA s. 122.61(1), July 2025 - June 2026: $7,997 per child under 6, $6,748 aged 6 to 17; reduction 7 / 13,5 % of AFNI over $37,487 to $81,222; above it $3,061 / $5,904 plus 3,2 / 5,7 %, quoted): one child aged 3 at AFNI $37,487 / $81,222 / $81,223; children 3 and 8 at $100,000
#guard CaTax26.ccb [3] (CaTax26.dol 37487) == 799700
#guard CaTax26.ccb [3] (CaTax26.dol 81222) == 493555
#guard CaTax26.ccb [3] (CaTax26.dol 81223) == 493597
#guard CaTax26.ccb [3, 8] (CaTax26.dol 100000) == 777065
-- provenance: statute (ITA s. 122.5(3), 2025-26: $349 per adult, $184 per child, single supplement $184 phased in at 2 % over $11,337, reduced by 5 % of income over $45,521, quoted): single at $0 and $20,537; couple with 2 children at $45,521 and $55,521
#guard CaTax26.gstFormula CaTax26.y2025.gstAdult CaTax26.y2025.gstChild CaTax26.y2025.gstSingleSupp CaTax26.y2025.gstSuppPhaseIn CaTax26.gstSuppRate CaTax26.y2025.gstThreshold CaTax26.gstOutRate true 0 0 0 == 34900
#guard CaTax26.gstFormula CaTax26.y2025.gstAdult CaTax26.y2025.gstChild CaTax26.y2025.gstSingleSupp CaTax26.y2025.gstSuppPhaseIn CaTax26.gstSuppRate CaTax26.y2025.gstThreshold CaTax26.gstOutRate true 0 2053700 2053700 == 53300
#guard CaTax26.gstFormula CaTax26.y2025.gstAdult CaTax26.y2025.gstChild CaTax26.y2025.gstSingleSupp CaTax26.y2025.gstSuppPhaseIn CaTax26.gstSuppRate CaTax26.y2025.gstThreshold CaTax26.gstOutRate false 2 0 4552100 == 106600
#guard CaTax26.gstFormula CaTax26.y2025.gstAdult CaTax26.y2025.gstChild CaTax26.y2025.gstSingleSupp CaTax26.y2025.gstSuppPhaseIn CaTax26.gstSuppRate CaTax26.y2025.gstThreshold CaTax26.gstOutRate false 2 0 5552100 == 56600
-- provenance: statute (ITA s. 122.7(2), 2025: 27 % of working income over $3,000 up to $1,633 (single), reduced by 15 % of adjusted net income over $26,855, quoted): single with working income $6,000 / $20,000 and net income equal; $20,000 working income with net income $36,855
#guard CaTax26.cwb false [600000] [600000] == 81000
#guard CaTax26.cwb false [2000000] [2000000] == 163300
#guard CaTax26.cwb false [2000000] [3685500] == 13300
-- provenance: statute (Taxation Act, 2007 (Ontario) s. 24(2) Ontario Health Premium: nil to $20,000; 6 % of the excess to $300 (to $36,000), $300 + 6 % to $450 (to $48,000), $450 + 25 % to $600 (to $72,000), $600 + 25 % to $750 (to $200,000), $750 + 25 % to $900, quoted in Params.lean): each step and its top
#guard CaTax26.ohp (CaTax26.dol 20000) == 0
#guard CaTax26.ohp (CaTax26.dol 25000) == 30000
#guard CaTax26.ohp (CaTax26.dol 36000) == 30000
#guard CaTax26.ohp (CaTax26.dol 38500) == 45000
#guard CaTax26.ohp (CaTax26.dol 48600) == 60000
#guard CaTax26.ohp (CaTax26.dol 72000) == 60000
#guard CaTax26.ohp (CaTax26.dol 72600) == 75000
#guard CaTax26.ohp (CaTax26.dol 200000) == 75000
#guard CaTax26.ohp (CaTax26.dol 200600) == 90000
-- B2 statute tests: end

-- B5 statute tests: begin (cents; expected values by arithmetic from the anchored amounts (Anchors.lean) and the quoted provisions; not the model's output)
-- provenance: statute (ITA s. 122.7(2) A: "27% of the amount ... by which the individual's working income ... exceeds $3,000", via anchor anchor_CaTax26_cwbWorkThreshold): single with working and net income $3,000 / $3,000.01 / $3,100
#guard CaTax26.cwb false [300000] [300000] == 0
#guard CaTax26.cwb false [300001] [300001] == 0
#guard CaTax26.cwb false [310000] [310000] == 2700
-- provenance: statute (ITA s. 122.61(1) Q: reduction 7 / 13.5 / 19 / 23 % of AFNI over $37,487 for 1 / 2 / 3 / 4 or more children, July 2025 - June 2026, $7,997 a child under 6, via anchor anchor_CaTax26_ccbRate1): children under 6, AFNI $47,487
#guard CaTax26.ccb [1] (CaTax26.dol 47487) == 729700
#guard CaTax26.ccb [1, 2] (CaTax26.dol 47487) == 1464400
#guard CaTax26.ccb [1, 2, 3] (CaTax26.dol 47487) == 2209100
#guard CaTax26.ccb [1, 2, 3, 4] (CaTax26.dol 47487) == 2968800
#guard CaTax26.ccb [1, 2, 3, 4, 5] (CaTax26.dol 47487) == 3768500
-- B5 statute tests: end
