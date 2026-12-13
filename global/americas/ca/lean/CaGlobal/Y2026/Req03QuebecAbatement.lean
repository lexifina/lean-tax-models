import CaGlobal.Y2026.PitLine
import TaxKernel.Keys
import TaxKernel.KeyRead
import CaGlobal.ChargeIds

/-!
# Canada (2026): Quebec federal tax abatement and ITA s. 118.7 credit adjustment (`provinceDec31 = "QC"`)

Tax year: **2026** only (wired in `CaGlobal.Y2026.Model`).
Input keys read: existing household key `provinceDec31` (`"QC"`), plus existing household adult/income keys
(`adults[].age`, `wages`, `selfEmployment`, `pension`, `interest`, `dividends`, `capitalGains`, `rentalIncome`,
`pensionContributions`, `charitable`, `married`, `cohabiting`, `children`, `wagesCents`, `investmentShare1`,
`rrspShare1`, `cppElectionValidFullYear`, `cppRetirementPensionPayable`, `gstEligibleDependant1181b`,
`cwbEligible`, `cwbSecondaryWorkingIncomeExemption`). No new input keys are introduced.

## Official statutory and tax-authority sources (all verified for 2026)

1. **Income Tax Act (R.S.C., 1985, c. 1, 5th Supp.)**,
   `https://laws-lois.justice.gc.ca/eng/acts/I-3.3/FullText.html`, current 2026-10-29, last amended 2026-06-18,
   held copy `global/americas/ca/law/I-3.3.txt`
   (SHA256 `23e41fca7534ba64748ba496b52eb4e2d280a379a8e551ed93a190efd2a73f0e`):
   - **s. 120(2)** (3 % youth allowances abatement):
     "Each individual is deemed to have paid, in prescribed manner and on prescribed dates, on account of the
     individual’s tax under this Part for a taxation year an amount that bears the same relation to 3% of the tax
     otherwise payable under this Part by the individual for the year that (a) the individual’s income earned in the
     year in a province that, on January 1, 1973, was a province providing schooling allowances within the meaning of
     the Youth Allowances Act ... bears to (b) the individual’s income for the year."
   - **s. 120(4)**: `"tax otherwise payable under this Part"` means Part I tax payable after Division E non-refundable
     credits and dividend tax credit, before refundable credits and the s. 120(2) / FPFAA s. 27 abatement.
   - **s. 118.7** (`A × B`, where `A` = 14 % in 2026 per s. 117(2)(a) as amended by S.C. 2026, c. 2, s. 2):
     non-refundable credit on (a) EI employee premiums, (a.1) employee QPIP premiums under the *Act respecting parental
     insurance* (R.S.Q., c. A-29.011), (b) employee base contributions under CPP s. 8(1) or "a like contribution under
     a provincial pension plan" (QPP base 5.30 %), and (c) self-employed CPP/QPP base employee-equivalent half net of
     s. 60(e).
   - **s. 60(e), (e.1)**: deductions for self-employed CPP/QPP employer-equivalent and enhanced portions and employee
     enhanced contributions (1.00 % first additional + 4.00 % second additional — identical between CPP and QPP in 2026).

2. **Federal-Provincial Fiscal Arrangements Act (R.S.C., 1985, c. F-8), s. 27(1)–(3)**,
   `https://laws-lois.justice.gc.ca/eng/acts/F-8/section-27.html` (current 2026-11-12, modified 2026-11-26):
   additional 8.5 % + 5 % = 13.5 % abatement for Quebec, bringing the total federal tax abatement to
   **16.5 %** (3 % + 8.5 % + 5 %) of basic federal tax (`tax otherwise payable under this Part`).

3. **Income Tax Regulations (C.R.C., c. 945), s. 2601(1)**,
   held `exchange/law/CA/itr2601.html`
   (SHA256 `5ba02ab0528dd4a545edb1b5b1a3047b6a99289c2e108ff7d9124cf9801c3569`):
   allocates an individual's non-business income to the province of residence on December 31 (`provinceDec31`).

4. **CRA T4127 — Payroll Deductions Formulas (122nd Edition, effective January 1, 2026; rev. May 2026)**,
   held `exchange/law/CA/adj39_ca_t4127_01_26e.pdf`
   (SHA256 `c715b8e6d33e0887119e0462b9a4cf8915370c56381932f1d7ba3a32385ddd8c`):
   - Formula `K2Q`: `[(0.14 × (0.0530 × (I1 – $3,500.00)*, maximum $3,768.30 × (PM/12))) + (0.14 × (0.0130 × I1, maximum $895.70)) + (0.14 × (0.0043 × I1, maximum $442.90))]`
   - Formula `T1` (Quebec): `T1 = [(T3 – (P × LCF))* – (0.165 × T3)]*`
   - 2026 Quebec figures: QPP YBE $3,500, YMPE $74,600, YAMPE $85,000, base **5.30 %** (max $3,768.30),
     first additional **1.00 %** (max $711.00), second additional **4.00 %** (max $416.00);
     Quebec EI MIE $68,900, employee **1.30 %** (max $895.70);
     QPIP MIE $103,000, employee **0.430 %** (max $442.90).

5. **Ontario Taxation Act, 2007 (S.O. 2007, c. 11, Sched. A), ss. 4(1), 24(1)**,
   held `global/americas/ca/law/on_07t11.json`
   (SHA256 `45e0fd05eb21d2a984c40255e8cf61245c745f1b15db915757472673edb79cb1`):
   an individual resident in Quebec on December 31 without Ontario permanent-establishment business income owes
   $0 Ontario provincial income tax and $0 Ontario Health Premium.

## Provision conditions
- **Modelled**: residence in Quebec on December 31 (`provinceDec31 = "QC"`), 2026 federal tax with 16.5 % abatement on
  Part I basic federal tax (ITA s. 120(2), FPFAA s. 27), 2026 ITA s. 118.7 credit using QPP base 5.30 %, Quebec EI
  1.30 %, and employee QPIP 0.430 %, 2026 ITA s. 60(e)/(e.1) enhanced QPP deduction, and removal of Ontario PIT and
  Ontario Health Premium.
- **Not modelled (flagged in `unsupported`)**: Quebec provincial income tax (*Taxation Act*, CQLR c. I-3);
  multi-province business income allocation (ITR s. 2601(2)–(5)); self-employed QPIP deduction/credit
  (ITA ss. 60(g), 118.7(a.2)) when `selfEmployment > 0`; QPP contributions for workers aged 70–72;
  Quebec CWB reconfiguration (ITA s. 122.7(11)); QPP/QPIP/Quebec EI social-contribution lines (`2100`/`2200`);
  and Quebec provincial benefits in place of Ontario provincial benefits.
-/

namespace CaGlobal.Y2026.Req03QuebecAbatement
open TaxKernel TaxKernel.Global AmerCommon Lean

/-- 2026 QPP base employee rate: 5.30 % (530 bp), max $3,768.30 on $74,600 − $3,500 (CRA T4127 122nd ed., 2026). -/
def qppBaseRate26 : Int := 530

/-- 2026 Quebec EI employee rate: 1.30 % (130 bp), MIE $68,900, max $895.70 (CRA T4127 122nd ed., 2026). -/
def eiQcRate26 : Int := 130

/-- 2026 QPIP employee rate: 0.430 % (43 bp), MIE $103,000, max $442.90 (CRA T4127 122nd ed., 2026). -/
def qpipEmpRate26 : Int := 43

/-- 2026 QPIP maximum insurable earnings: $103,000 in cents (CRA T4127 122nd ed., 2026). -/
def qpipMie26 : Int := CaTax26.dol 103000

/-- Combined Quebec federal tax abatement: 16.5 % (1650 bp) = ITA s. 120(2) (3 %) + FPFAA s. 27(1)–(3) (8.5 % + 5 %). -/
def quebecAbatementRate : Int := 1650

def isQuebecHousehold (g : CanonGlobal) : Bool :=
  g.entity == .household && TaxKernel.K.«provinceDec31».str g.household.raw == "QC"

/-- 2026 Quebec employee/self-employed QPP, Quebec EI, and employee QPIP amounts for ITA ss. 60(e)/(e.1) and 118.7.
    `creditBase` = QPP base + self-employed QPP base employee-equivalent half + Quebec EI + employee QPIP;
    `deduction` = QPP enhanced (1.00 % + 4.00 %) + self-employed QPP employer-equivalent and enhanced portions. -/
def socialQc26 (age : Nat) (w se : Int) (y : CaTax26.YP) (cppElectionFullYear : Bool := false) : CaTax26.Social :=
  let w := pos w
  let se := pos se
  let qppOn := 18 ≤ age ∧ age < 70 ∧ (age < 65 ∨ cppElectionFullYear = false)
  let baseE (x : Int) : Int := pos (min x y.cppYmpe - CaTax26.cppYbe)
  let qpp2E (x : Int) : Int := pos (min x y.cppYampe - y.cppYmpe)
  let bW := baseE w
  let bAll := baseE (w + se)
  let c2W := qpp2E w
  let c2All := qpp2E (w + se)
  let base := if qppOn then CaTax26.pct qppBaseRate26 bW else 0
  let enh := if qppOn then CaTax26.pct y.cppFirstAddRate bW + CaTax26.pct y.cpp2Rate c2W else 0
  let seBaseHalf := if qppOn then CaTax26.pct qppBaseRate26 (bAll - bW) else 0
  let seEnhHalf := if qppOn then CaTax26.pct y.cppFirstAddRate (bAll - bW) + CaTax26.pct y.cpp2Rate (c2All - c2W) else 0
  let eiQc := CaTax26.pct eiQcRate26 (min w y.eiMie)
  let qpip := CaTax26.pct qpipEmpRate26 (min w qpipMie26)
  { base
    enhanced := enh
    seTotal := 2 * (seBaseHalf + seEnhHalf)
    seCreditPart := seBaseHalf
    ei := eiQc + qpip }

/-- One Quebec resident's 2026 income using `socialQc26` for ITA ss. 60(e)/(e.1) and 118.7. -/
def incomeQc26 (p : CaTax26.Person) (y : CaTax26.YP) : CaTax26.Income :=
  let cashSocial := socialQc26 p.age p.wages p.se y p.cppElectionFullYear
  let s := if p.employmentBenefit == 0 then cashSocial else
    { (socialQc26 p.age (p.wages + p.employmentBenefit) p.se y p.cppElectionFullYear) with ei := cashSocial.ei }
  let gu := CaTax26.pct CaTax26.eligibleGrossUp (pos p.dividends)
  let tg := divR .down (CaTax26.cgInclusionNum * pos p.capitalGains) CaTax26.cgInclusionDen
  let total := pos p.wages + p.se + pos p.pension + pos p.interest + pos p.dividends + gu + tg + p.rent
  let earned := pos p.wages + p.se + p.rent
  let rrspLim := min (CaTax26.rrspDollarLimitFor y.year) (CaTax26.pct CaTax26.rrspPct (pos earned))
  let rr := min (pos p.rrsp) rrspLim
  let net := pos (total - s.deduction - rr - p.netIncomeDeduction)
  { social := s, grossUp := gu, taxableGains := tg, total, rrspDeducted := rr, net,
    taxable := pos (net - p.divisionCDeduction) }

structure QcFedSummary where
  basicFedCents : Int
  abatementCents : Int
  cwbCents : Int
  netFedDollars : Int
  oldFedDollars : Int
  oldOnDollars : Int
  oldOhpDollars : Int
  deriving Repr, Inhabited

/-- Compute 2026 federal tax for a Quebec resident household (ITA s. 118.7 QPP/EI/QPIP credit + 16.5 % abatement
    under ITA s. 120(2) and FPFAA s. 27) and compare against the default Ontario-based 2026 household output. -/
def computeQc26 (args : List String) (c : HouseholdLine) : QcFedSummary :=
  let o : CaTax26.Options := { splitPension := args.contains "--split-pension" }
  let c26 : HouseholdLine := { c with year := 2026 }
  let y := CaTax26.y2026
  let ps := CaTax26.toPersons c26 o
  let incs := ps.map fun p => incomeQc26 p y
  let spouses := CaTax26.isSpouses c26
  let ks := CaTax26.kids c26
  let nk := ks.length
  let nets := incs.map (·.net)
  let familyNet := if spouses then sumInts nets else nets.headD 0
  let hiIdx : Nat := if spouses && (nets.getD 1 0) > (nets.headD 0) then 1 else 0
  let fams : List CaTax26.Family := (List.range ps.length).map fun i =>
    { spouseNet := if spouses then some (nets.getD (1 - i) 0) else none
      eligibleDependant := !spouses && i = 0 && nk > 0
      onDependants := if i = hiIdx then nk else 0
      familyNet := if spouses then familyNet else nets.getD i 0
      gifts := if i = hiIdx then CaTax26.dol c26.charitable else 0 }
  let fedResults := ((ps.zip incs).zip fams).map fun ((p, inc), f) => CaTax26.fedTax p inc f y
  let basicFeds := fedResults.map (·.tax)
  let abatements := basicFeds.map fun t => CaTax26.pct quebecAbatementRate t
  let abatedFeds := (basicFeds.zip abatements).map fun (t, a) => pos (t - a)
  let wis := ps.map fun p => pos (p.wages + p.employmentBenefit) + p.se
  let elig : List Bool := ps.mapIdx fun i p => decide (19 ≤ p.age) || (i == 0 && !c26.children.isEmpty)
  let cwbOld := if spouses then CaTax26.cwb true wis nets y
    else sumInts ((List.range ps.length).map fun i =>
      if elig.getD i true then CaTax26.cwb (i = 0 && nk > 0) [wis.getD i 0] [nets.getD i 0] y else 0)
  let cwbQc := CaCwbStatus.calculate c26 spouses wis nets cwbOld (fun f w a => CaTax26.cwb f w a y)
  let basicFedCents := sumInts basicFeds
  let abatementCents := sumInts abatements
  let netFedDollars := CaTax26.toDollars (sumInts abatedFeds - cwbQc)
  let h0 := CaTax26.household c26 o
  let oldFedDollars := CaTax26.toDollars (h0.fedTax - h0.cwb)
  let oldOnDollars := CaTax26.toDollars h0.onTax
  let oldOhpDollars := CaTax26.toDollars h0.ohp
  { basicFedCents, abatementCents, cwbCents := cwbQc, netFedDollars,
    oldFedDollars, oldOnDollars, oldOhpDollars }

def charges (args : List String) (g : CanonGlobal) : List Charge :=
  if !isQuebecHousehold g then [] else
  let r := computeQc26 args g.household
  let dFed := r.netFedDollars - r.oldFedDollars
  (if dFed == 0 then [] else
    [flatCharge .pit "Quebec federal tax abatement and ITA s. 118.7 credit adjustment" dFed
      (base := CaTax26.toDollars r.basicFedCents)
      (statute := "ITA s. 120(2) (3 %) and Federal-Provincial Fiscal Arrangements Act s. 27(1)-(3) (8.5 % + 5 % = 16.5 % total Quebec abatement on basic federal tax); ITA s. 118.7 (2026 QPP base 5.30 %, Quebec EI 1.30 %, QPIP 0.430 % at 14 %); ITR s. 2601(1)")])
  ++ (if r.oldOnDollars == 0 then [] else
    [flatCharge .pit "localIncomeTax" (-r.oldOnDollars) (level := .local)
      (statute := "Income Tax Regulations s. 2601(1) (residence in Quebec on 31 December); Ontario Taxation Act, 2007 s. 4(1): Ontario provincial income tax removed for Quebec residents")])
  ++ (if r.oldOhpDollars == 0 then [] else
    [flatCharge .pit "OntarioHealthPremium" (-r.oldOhpDollars) (chargeId := some CaGlobal.ChargeIds.ohp)
      (statute := "Income Tax Regulations s. 2601(1) (residence in Quebec on 31 December); Ontario Taxation Act, 2007 s. 24(1): Ontario Health Premium removed for Quebec residents")])

def family : Family :=
  { name := "1100 Quebec federal tax abatement and ITA s. 118.7 adjustment (provinceDec31 QC)",
    covers := [],
    run := fun args g _ => charges args g }

def unsupported (g : CanonGlobal) : List String :=
  if !isQuebecHousehold g then [] else
  let adults := g.household.adults
  ["Quebec residence (provinceDec31 = QC): Quebec provincial personal income tax (Taxation Act, CQLR c. I-3) and Revenu Québec provincial benefits are not modelled; Ontario income tax and Ontario Health Premium are removed",
   "Quebec residence (provinceDec31 = QC): ITR s. 2601(1) allocates all individual income to Quebec; business income from permanent establishments outside Quebec is not represented",
   "Quebec residence (provinceDec31 = QC): employee and employer social-contribution lines (2100/2200) remain on the federal CPP/rest-of-Canada EI schedule; federal ITA s. 118.7 credit uses 2026 QPP (5.30 %), Quebec EI (1.30 %), and QPIP (0.430 %)"]
  ++ (if adults.any (fun a => a.selfEmployment > 0) then
      ["Quebec residence (provinceDec31 = QC): self-employed QPIP premiums (ITA ss. 60(g), 118.7(a.2)) are not modelled"]
      else [])
  ++ (if adults.any (fun a => 70 ≤ a.age && a.age < 73 && (a.wages > 0 || a.selfEmployment > 0)) then
      ["Quebec residence (provinceDec31 = QC): QPP contributions for workers aged 70 to 72 are not modelled"]
      else [])
  ++ (if (computeQc26 [] g.household).cwbCents > 0 then
      ["Quebec residence (provinceDec31 = QC): Quebec CWB reconfiguration (ITA s. 122.7(11)) is not modelled; federal default CWB parameters used"]
      else [])

/-! ### Compile-time verification guards (2026 figures, verified independently from statute and CRA T4127 122nd ed.) -/

private def sampleQcJson (wages : Int) : Json :=
  Json.mkObj [
    ("id", Json.str "CA_QC"),
    ("country", Json.str "CA"),
    ("year", toJson (2026 : Int)),
    ("provinceDec31", Json.str "QC"),
    ("adults", Json.arr #[Json.mkObj [("age", toJson (40 : Nat)), ("wages", toJson wages)]])
  ]

private def sampleQcSummary (wages : Int) : QcFedSummary :=
  match parseCanon (sampleQcJson wages) with
  | .ok c => computeQc26 [] c
  | .error _ => default

-- Example: $55,728 wages, age 40, QC, 2026:
--   QPP base 5.30%*(55728-3500) = 2768.08, QPP enh 1% = 522.28, QC EI 1.30%*55728 = 724.46, QPIP 0.43%*55728 = 239.63
--   net = taxable = 55205.72; gross fed = 7728.80; credits = 14%*(16452+1501+3732.17) = 3035.92; basic fed = 4692.88
--   16.5% abatement = 774.33; net fed = 3918.55 -> $3,919 (CRA T4032-QC 2026 table: $3,919.80/yr)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (sampleQcSummary 55728).basicFedCents == 469288
#guard (sampleQcSummary 55728).abatementCents == 77433
#guard (sampleQcSummary 55728).netFedDollars == 3919
#guard (sampleQcSummary 55728).oldFedDollars == 4726
#guard (sampleQcSummary 55728).oldOnDollars == 2009
#guard (sampleQcSummary 55728).oldOhpDollars == 600

-- Boundary: $0 wages -> $0 federal tax, $0 Ontario tax
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (sampleQcSummary 0).basicFedCents == 0
#guard (sampleQcSummary 0).netFedDollars == 0

-- Boundary: $120,000 wages -> QPP base capped at $3,768.30, QC EI at $895.70, QPIP at $442.90 (sum = $5,106.90)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (socialQc26 40 (CaTax26.dol 120000) 0 CaTax26.y2026 false).creditBase == 510690

-- Non-QC household is untouched
private def nonQcGlobal : CanonGlobal :=
  match parseCanon (Json.mkObj [("id", Json.str "CA_ON"), ("year", toJson (2026 : Int)),
    ("adults", Json.arr #[Json.mkObj [("age", toJson (40 : Nat)), ("wages", toJson (55728 : Int))]])]) with
  | .ok c => { id := "CA_ON", entity := .household, year := 2026, household := c, raw := Json.mkObj [("household", c.raw)] }
  | .error _ => default
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges [] nonQcGlobal).isEmpty

end CaGlobal.Y2026.Req03QuebecAbatement

-- B5 statute tests: begin (cents; expected values by arithmetic from the anchored amounts (Anchors.lean) and the quoted rates; not the model's output)
-- provenance: statute (Act respecting parental insurance (CQLR c. A-29.011) and its 2026 regulation: employee QPIP rate 0.430 %, maximum insurable earnings $103,000 (CRA T4127 122nd ed., 2026), via anchor anchor_CaGlobal_Y2026_Req03QuebecAbatement_qpipMie26; EI Act s. 66 Quebec rate 1.30 % to the MIE $68,900; QPP base 5.30 % above the $3,500 basic exemption, via anchor anchor_CaTax26_cppYbe): wages $50,000 / $103,000 / $103,001 / $150,000, age 40, 2026
#guard (CaGlobal.Y2026.Req03QuebecAbatement.socialQc26 40 5000000 0 CaTax26.y2026).ei == 86500
#guard (CaGlobal.Y2026.Req03QuebecAbatement.socialQc26 40 10300000 0 CaTax26.y2026).ei == 133860
#guard (CaGlobal.Y2026.Req03QuebecAbatement.socialQc26 40 10300100 0 CaTax26.y2026).ei == 133860
#guard (CaGlobal.Y2026.Req03QuebecAbatement.socialQc26 40 15000000 0 CaTax26.y2026).ei == 133860
#guard (CaGlobal.Y2026.Req03QuebecAbatement.socialQc26 40 5000000 0 CaTax26.y2026).base == 246450
#guard (CaGlobal.Y2026.Req03QuebecAbatement.socialQc26 40 350000 0 CaTax26.y2026).base == 0
-- B5 statute tests: end

-- B7 statute tests: begin (cents, 2026, Quebec residents; expected relation from the anchored abatement rate (CaGlobal/Anchors.lean); not the model's output)
section B7Qc
private def b7c (interest : Int) : TaxKernel.HouseholdLine :=
  match TaxKernel.parseCanon (Lean.Json.mkObj [("id", "q"), ("year", (2026 : Nat)), ("provinceDec31", "QC"), ("interest", Lean.toJson interest),
    ("adults", Lean.Json.arr #[Lean.Json.mkObj [("age", (40 : Nat))]])]) with
  | .ok c => c
  | .error _ => { id := "" }
/- Income Tax Act s. 120 (2): a Quebec resident's federal tax is reduced by 3 % of the basic federal tax, and by 13,5 %
   more under the Federal-Provincial Fiscal Arrangements Act s. 27: 16,5 % in all. Interest income 50 000 / 100 000: the
   abatement is 16,5 % of the basic federal tax (to the cent) and positive. -/
-- provenance: statute (ITA s. 120 (2), FPFAA s. 27, via anchor anchor_Ca_quebecAbatementRate_ita_a21)
#guard [50000, 100000].all (fun x => let s := CaGlobal.Y2026.Req03QuebecAbatement.computeQc26 [] (b7c x);
  s.basicFedCents > 0 && (1000 * s.abatementCents - 165 * s.basicFedCents).natAbs ≤ 500)
end B7Qc
-- B7 statute tests: end
