import CaGlobal.Y2026.Pit.Params
import TaxKernel.WellFormed

-- Copied from the vendored 1.x `CaTax/Model.lean` by y2026/tools/pit_copy.py (namespace CaTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Canada (federal) and Ontario personal income tax, CPP/EI and benefits, 2025

One return per adult (Canada has no joint return; spouses interact through the spouse amount, the CCB and other
family benefits, the CWB and LIFT family tests, and the Ontario tax reduction). Amounts in cents.

Order of the federal computation (ITA Part I): income (Division B: wages s. 5, pension s. 56(1)(a), interest s. 12,
dividends s. 82, taxable capital gains s. 38, rent s. 9) → net income (deductions s. 60(e), (e.1), s. 146(5)) →
taxable income (s. 2(2)) → tax s. 117(2) → non-refundable credits s. 118 (BPA, spouse/eligible dependant, age,
pension, s. 118(10) CEA), s. 118.7 (CPP/EI), s. 118.1 (gifts), s. 121 (dividends) → refundable CWB s. 122.7.
Ontario (Taxation Act, 2007): s. 6 tax → s. 9 credits → s. 16 surtax → s. 19.1 dividend credit → s. 20 tax
reduction → s. 21.1 LIFT → s. 24 Ontario Health Premium. Order as in ON428-2025 Part C.
-/

namespace CaTax26
open TaxKernel

/-- `x × r` (r in bp) to the cent, half up (the return's rounding to the cent). -/
def pct (r x : Int) : Int := divR .halfUp (r * x) BP

/-! ## CPP and EI (CPP Act ss. 8, 10; EI Act s. 67) -/

structure Social where
  /-- employee base contribution (s. 8(1)): credit under ITA s. 118.7(b) -/
  base : Int
  /-- employee first + second additional (s. 8(1.1), (1.2)): deduction under ITA s. 60(e.1) -/
  enhanced : Int
  /-- self-employed contributions (both shares, CPP Act s. 10) -/
  seTotal : Int
  /-- of which: base, employee-equivalent half (credit s. 118.7(c) = what s. 60(e) leaves) -/
  seCreditPart : Int
  ei : Int
  deriving Repr, Inhabited

def Social.total (s : Social) : Int := s.base + s.enhanced + s.seTotal + s.ei
/-- Deduction in computing income: ITA s. 60(e) (self-employed: all but the employee-equivalent base half) and
s. 60(e.1) (employee enhanced contributions). -/
def Social.deduction (s : Social) : Int := s.enhanced + (s.seTotal - s.seCreditPart)
/-- Amounts carrying the 118.7 credit. -/
def Social.creditBase (s : Social) : Int := s.base + s.seCreditPart + s.ei

/-- Contributions of a person aged 18 to 69 (CPP Act s. 12: contributory period; contributions stop at 70 and
do not start before 18) with wages `w` and self-employed earnings `se` (cents). Wages fill the earnings ceilings
first; self-employed earnings above them pay both shares (s. 10). -/
def social (age : Nat) (w se : Int) (y : YP := y2025) (cppElectionFullYear : Bool := false) : Social :=
  let w := pos w
  let se := pos se
  -- CPP Act 12(1)(c), (1.1), (1.2): only a valid pension election after age 65 excludes earnings.
  let cppOn := 18 ≤ age ∧ age < 70 ∧ (age < 65 ∨ cppElectionFullYear = false)
  let baseE (x : Int) : Int := pos (min x y.cppYmpe - cppYbe)
  let cpp2E (x : Int) : Int := pos (min x y.cppYampe - y.cppYmpe)
  let bW := baseE w
  let bAll := baseE (w + se)
  let c2W := cpp2E w
  let c2All := cpp2E (w + se)
  let base := if cppOn then pct cppBaseRate bW else 0
  let enh := if cppOn then pct y.cppFirstAddRate bW + pct y.cpp2Rate c2W else 0
  let seBaseHalf := if cppOn then pct cppBaseRate (bAll - bW) else 0
  let seEnhHalf := if cppOn then pct y.cppFirstAddRate (bAll - bW) + pct y.cpp2Rate (c2All - c2W) else 0
  { base, enhanced := enh, seTotal := 2 * (seBaseHalf + seEnhHalf), seCreditPart := seBaseHalf,
    ei := pct y.eiRate (min w y.eiMie) }

/-! ## One person's income -/

/-- What one adult has (cents). Dividends are eligible dividends from listed Canadian shares (contract). -/
structure Person where
  age : Nat
  cppElectionFullYear : Bool := false -- CPP Act 12; qualified whole-year facts from the household input.
  wages : Int
  se : Int
  pension : Int
  interest : Int
  dividends : Int
  capitalGains : Int
  rent : Int
  rrsp : Int
  employmentBenefit : Int := 0  -- ITA s.7 benefit: CPP earnings, excluded from EI earnings
  divisionCDeduction : Int := 0 -- ITA s.110: deduction from taxable income, after net income
  netIncomeDeduction : Int := 0 -- ITA s.60(w): Part I.2 recovery tax
  deriving Repr, Inhabited

structure Income where
  social : Social
  grossUp : Int
  taxableGains : Int
  total : Int
  rrspDeducted : Int
  net : Int
  taxable : Int
  deriving Repr, Inhabited

def Person.employment (p : Person) : Int := pos (p.wages + p.employmentBenefit)

def income (p : Person) (y : YP := y2025) : Income :=
  let cashSocial := social p.age p.wages p.se y p.cppElectionFullYear
  let s := if p.employmentBenefit == 0 then cashSocial else
    { (social p.age (p.wages + p.employmentBenefit) p.se y p.cppElectionFullYear) with ei := cashSocial.ei }
  let gu := pct eligibleGrossUp (pos p.dividends)
  let tg := divR .down (cgInclusionNum * pos p.capitalGains) cgInclusionDen
  let total := pos p.wages + p.se + pos p.pension + pos p.interest + pos p.dividends + gu + tg + p.rent
  let earned := pos p.wages + p.se + p.rent
  let rrspLim := min (rrspDollarLimitFor y.year) (pct rrspPct (pos earned))
  let rr := min (pos p.rrsp) rrspLim
  let net := pos (total - s.deduction - rr - p.netIncomeDeduction)
  { social := s, grossUp := gu, taxableGains := tg, total, rrspDeducted := rr, net, taxable := pos (net - p.divisionCDeduction) }

/-! ## Federal tax (ITA Division E) -/

/-- ITA s. 118(1.1): basic personal amount; the enhancement is withdrawn in proportion to income between the
first dollar amounts of s. 117(2)(d) and (e) (kernel `Taper`; withdrawal rounded down to the cent, so the amount
is never below the statute's). -/
def bpaTaper : Taper :=
  { full := bpaMax, start := bpaTaperStart, num := bpaMax - bpaMin, den := bpaTaperEnd - bpaTaperStart,
    floor := bpaMin, round := .down }

-- provenance: property (well-formedness of the parameter record)
theorem bpaTaper_valid : TaxKernel.Taper.wf bpaTaper = true := by decide
def bpa (netIncome : Int) : Int := bpaTaper.amount netIncome

/-- ITA s. 118(2): age amount, withdrawn at 15 % above the threshold (kernel `Taper`). -/
def ageTaper : Taper := { full := ageAmount, start := ageThreshold, num := 15, den := 100, round := .down }

-- provenance: property (well-formedness of the parameter record)
theorem ageTaper_valid : TaxKernel.Taper.wf ageTaper = true := by decide

/-- The year's basic personal amount, age amount (federal and Ontario) as kernel `Taper`s (the 2025 ones above are
`bpaTaper`, `ageTaper`, `onAgeTaper`, about which `Theorems` proves the bounds). -/
def bpaTaperY (y : YP) : Taper :=
  { full := y.bpaMax, start := y.bpaTaperStart, num := y.bpaMax - y.bpaMin, den := y.bpaTaperEnd - y.bpaTaperStart,
    floor := y.bpaMin, round := .down }
def bpaY (y : YP) (netIncome : Int) : Int := (bpaTaperY y).amount netIncome
def ageTaperY (y : YP) : Taper := { full := y.ageAmount, start := y.ageThreshold, num := 15, den := 100, round := .down }

structure Family where
  /-- the other spouse's net income, if married -/
  spouseNet : Option Int
  /-- the person claims the eligible dependant amount (single parent, child under 18) -/
  eligibleDependant : Bool
  /-- children under 18 for whom this person claims the Ontario tax reduction (higher-income spouse) -/
  onDependants : Nat
  /-- family adjusted income for LIFT (own net income if single) -/
  familyNet : Int
  /-- gifts claimed on this return -/
  gifts : Int
  deriving Repr, Inhabited

structure FedResult where
  basicTax : Int
  bpa : Int
  spouseAmount : Int
  ageAmount : Int
  cea : Int
  pensionAmount : Int
  cppEiBase : Int
  creditAmounts : Int
  nrtc : Int
  giftCredit : Int
  dtc : Int
  tax : Int
  deriving Repr, Inhabited

def fedGiftCredit (gifts taxable : Int) (y : YP := y2025) : Int :=
  let g := pos gifts
  let low := min g giftLowTier
  let top := min (pos (g - giftLowTier)) (pos (taxable - y.topThreshold))
  let mid := pos (g - giftLowTier - top)
  pct y.lowRate low + pct giftTopRate top + pct giftMidRate mid

def fedTax (p : Person) (inc : Income) (f : Family) (y : YP := y2025) : FedResult :=
  let basic := y.fedSchedule.tax { mode := .halfUp } inc.taxable
  let b := bpaY y inc.net
  -- s. 118(1)(a)(ii) / (b)(iv): C.01 − C.1 (s. 257: a negative result is nil)
  let sp := match f.spouseNet with
    | some sn => pos (b - sn)
    | none => if f.eligibleDependant then b else 0
  let age := if 65 ≤ p.age then (ageTaperY y).amount inc.net else 0
  let cea := min y.ceaMax p.employment
  let pen := min pensionAmountMax (pos p.pension)
  let cppEi := inc.social.creditBase
  let amounts := b + sp + age + cea + pen + cppEi
  let nrtc := pct y.lowRate amounts
  let gc := fedGiftCredit f.gifts inc.taxable y
  let dtc := divR .halfUp (fedDtcNum * inc.grossUp) fedDtcDen
  let tax := pos (pos (basic - nrtc - gc) - dtc)
  { basicTax := basic, bpa := b, spouseAmount := sp, ageAmount := age, cea, pensionAmount := pen,
    cppEiBase := cppEi, creditAmounts := amounts, nrtc, giftCredit := gc, dtc, tax }

/-! ## Ontario tax (Taxation Act, 2007, Part II Division B; Division C) -/

structure OnResult where
  basicTax : Int
  nrtc : Int
  afterCredits : Int
  surtax : Int
  dtc : Int
  beforeReduction : Int
  reduction : Int
  lift : Int
  tax : Int
  ohp : Int
  deriving Repr, Inhabited

def onAgeTaper : Taper := { full := onAgeAmount, start := onAgeThreshold, num := 15, den := 100, round := .down }

-- provenance: property (well-formedness of the parameter record)
theorem onAgeTaper_valid : TaxKernel.Taper.wf onAgeTaper = true := by decide

def onAgeTaperY (y : YP) : Taper :=
  { full := y.onAgeAmount, start := y.onAgeThreshold, num := 15, den := 100, round := .down }

def onTax (p : Person) (inc : Income) (f : Family) (y : YP := y2025) : OnResult :=
  let basic := y.onSchedule.tax { mode := .halfUp } inc.taxable
  -- s. 9(3), (4): A × [$10,823 − (B − $1,082)], B ≥ $1,082
  let sp := match f.spouseNet with
    | some sn => pos (y.onSpouseMax - (max y.onSpouseFloor sn - y.onSpouseFloor))
    | none => if f.eligibleDependant then y.onSpouseMax else 0
  let age := if 65 ≤ p.age then (onAgeTaperY y).amount inc.net else 0
  let pen := min y.onPensionMax (pos p.pension)
  let amounts := y.onBpa + sp + age + pen + inc.social.creditBase
  let g := pos f.gifts
  let gift := pct onLowRate (min g giftLowTier) + pct onGiftHighRate (pos (g - giftLowTier))
  let nrtc := pct onLowRate amounts + gift
  let t53 := pos (basic - nrtc)
  -- s. 16(1): surtax on the gross tax amount (no split income or subdivision d credits here)
  let surtax := pct onSurtaxR1 (pos (t53 - y.onSurtaxT1)) + pct onSurtaxR2 (pos (t53 - y.onSurtaxT2))
  -- s. 19.1(b): 36.3158 % of the s. 82(1)(b)(ii) gross-up
  let dtc := divR .halfUp (onDtcPpm * inc.grossUp) 1000000
  let t73 := pos (t53 + surtax - dtc)
  -- s. 20(1): twice the personal amount less tax otherwise payable
  let pa := y.onReductionBasic + y.onReductionPerDependant * (f.onDependants : Int)
  let red := min t73 (pos (2 * pa - t73))
  let t81 := t73 - red
  -- s. 21.1(3.1): LIFT
  let d := min liftMax (pct onLowRate p.employment)
  let e := pct liftRate (max (pos (inc.net - liftPersonal)) (pos (f.familyNet - liftFamily)))
  let lift := min t81 (pos (d - e))
  -- Ontario Taxation Act, 2007 ss. 6, 9, 19.1(b), 20(1): calculate the tax
  -- after the dividend credit and the basic reduction before rounding to cents.
  -- Schedule ticks and credit ticks use basis points; multiply by 100 to use
  -- millionths of a cent alongside the 36.3158 % dividend-credit rate.
  let preReductionMicros := pos (100 * (y.onSchedule.ticks inc.taxable - onLowRate * amounts)
    - onDtcPpm * inc.grossUp)
  let reductionMicros := min preReductionMicros (pos (2 * pa * 1000000 - preReductionMicros))
  -- Ontario Taxation Act, 2007 s. 21.1(3.1): LIFT is D minus E, capped
  -- by tax payable; carry that rate calculation through the final cent.
  let t81Micros := preReductionMicros - reductionMicros
  let liftDMicros := min (liftMax * 1000000) (onLowRate * p.employment * 100)
  let liftEMicros := liftRate * (max (pos (inc.net - liftPersonal)) (pos (f.familyNet - liftFamily))) * 100
  let liftMicros := min t81Micros (pos (liftDMicros - liftEMicros))
  let preciseTax := divR .halfUp (t81Micros - liftMicros) 1000000
  let payable := if g == 0 && surtax == 0 then preciseTax else t81 - lift
  { basicTax := basic, nrtc, afterCredits := t53, surtax, dtc, beforeReduction := t73, reduction := red, lift,
    tax := payable, ohp := ohp inc.taxable }

end CaTax26

-- B8 statute tests: begin
/- B8 (wrong-number detection): federal tax 2026 on eligible dividends of $100,000 and a capital gain of $10,000 (age 40,
nothing else; cents). ITA s. 82(1)(b)(ii) gross-up 38 % = 38,000; s. 38(a) inclusion ½ = 5,000; total and net income
143,000. s. 117(2) with s. 117.1 (2026, anchor anchor_CaTax26_y2026_fedSchedule): 14 % x 58,523 = 8,193.22 + 20.5 % x
58,522 = 11,997.01 + 26 % x 25,955 = 6,748.30 -> 26,938.53; s. 118(1) BPA 16,452 at net income up to 181,440 (CRA T4127
122nd ed., law/cra_t4127_122nd_20260101.txt) x 14 % = 2,303.28; s. 121(b)(iv) "for taxation years after 2011, 6/11"
of the gross-up (law/ita_fulltext_20261211.txt) = 20,727.27 -> tax 26,938.53 - 2,303.28 - 20,727.27 = 3,907.98. -/
-- provenance: statute (ITA ss. 38(a), 82(1)(b)(ii), 117(2), 117.1, 118(1), 121(b)(iv), law/ita_fulltext_20261211.txt, law/cra_t4127_122nd_20260101.txt, via anchor anchor_CaTax26_y2026_fedSchedule)
#guard (CaTax26.income { age := 40, wages := 0, se := 0, pension := 0, interest := 0, dividends := CaTax26.dol 100000, capitalGains := CaTax26.dol 10000, rent := 0, rrsp := 0 } CaTax26.y2026).net == 14300000
#guard (let p : CaTax26.Person := { age := 40, wages := 0, se := 0, pension := 0, interest := 0, dividends := CaTax26.dol 100000, capitalGains := CaTax26.dol 10000, rent := 0, rrsp := 0 }
  let inc := CaTax26.income p CaTax26.y2026
  let r := CaTax26.fedTax p inc { spouseNet := none, eligibleDependant := false, onDependants := 0, familyNet := inc.net, gifts := 0 } CaTax26.y2026
  (r.basicTax, r.nrtc, r.dtc, r.tax)) == (2693853, 230328, 2072727, 390798)
-- B8 statute tests: end

-- B8 statute tests (2): begin
/- B8 (wrong-number detection): Ontario tax 2026 on interest only (age 40, cents). Taxation Act, 2007 s. 8 with s. 3 (2026
indexation, anchor anchor_CaTax26_onSched): 5.05 % x 53,891 = 2,721.4955 + 9.15 % x 46,109 = 4,218.9735 -> 6,940.47 on
100,000; s. 9 basic personal amount 12,989 x 5.05 % = 655.94; s. 16 surtax 20 % over 5,818 = 93.31 (36 % over 7,446:
none) -> 6,377.84. On 150,000: + 9.15 % x 53,894 = 4,931.30 + 11.16 % x 42,215 = 4,711.19 -> 12,363.99 - 655.94 =
11,708.05; surtax 20 % x 5,890.05 = 1,178.01 + 36 % x 4,262.05 = 1,534.34 -> 14,420.40. -/
-- provenance: statute (Taxation Act, 2007 (Ontario) ss. 3, 8, 9, 16 (2026 amounts per CRA T4127 122nd ed., law/cra_t4127_122nd_20260101.txt), via anchor anchor_CaTax26_onSched)
#guard [(100000, 637784), (150000, 1442040)].all fun (x, due) =>
  let p : CaTax26.Person := { age := 40, wages := 0, se := 0, pension := 0, interest := CaTax26.dol x, dividends := 0, capitalGains := 0, rent := 0, rrsp := 0 }
  let inc := CaTax26.income p CaTax26.y2026
  (CaTax26.onTax p inc { spouseNet := none, eligibleDependant := false, onDependants := 0, familyNet := inc.net, gifts := 0 } CaTax26.y2026).tax == due
-- B8 statute tests (2): end
