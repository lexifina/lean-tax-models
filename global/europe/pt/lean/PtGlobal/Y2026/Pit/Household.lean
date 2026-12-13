import PtGlobal.Y2026.Pit.Years
import PtGlobal.NonresidentIncome

-- Copied from the vendored 1.x `PTTax/Household.lean` by y2026/tools/pit_copy.py (namespace PTTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# One household, 2025: from the contract household to the IRS, social contributions and abono de família

Order of the CIRS: gross income by category → deduções específicas (arts 25, 31, 53) → IRS Jovem exemption
(art. 12-B, exempt income kept for the rate, art. 22 n.º 4 and 7) → mínimo de existência abatimento (art. 70) →
rendimento coletável (art. 22) → taxas gerais with the quociente conjugal (arts 68, 69) → taxa adicional de
solidariedade (art. 68-A) → deduções à coleta in the order of art. 78 (dependentes art. 78-A, despesas gerais
art. 78-B), never below zero (art. 78-A n.º 1 "até ao seu montante") → autonomous / liberatory rates on income not
englobed (arts 71, 72), with the englobamento option per category (art. 22 n.º 3 b) and n.º 5, arts 71 n.º 6,
72 n.º 13).

Household mapping (contract): investment income split equally between two adults (`half1`/`half2`); every listed
child is a dependent (art. 13; children over 18 assumed students under 25); `selfEmployment` = categoria B,
regime simplificado, professional services of the art. 151 table (coefficient 0,75); `rentalIncome` = housing
lease of less than five years (art. 72 n.º 2, 25 %); `capitalGains` = listed shares held > 365 days (art. 72
n.º 1 c), 28 %). A married couple takes the cheaper of joint and separate taxation (art. 13 n.º 2 / art. 59: an
option); each income category's englobamento is taken when it lowers the household's IRS. Extra input fields:
`pt_jovemYear1`, `pt_jovemYear2` (the n-th year of income for IRS Jovem, 1-10, with age ≤ 35),
`pt_despesasGerais` (euros of invoices qualifying for art. 78-B, household), `pt_unit` ("joint"/"separate").
-/

namespace PTTax26
open TaxKernel

/-- One taxpayer's own income (cents). -/
structure Person where
  wages : Int := 0
  shareDiscount : Int := 0
  pensionEmployeeDue : Option Int := none
  exemptIndependent : Bool := false
  parallelServicesDue : Option Int := none
  selfEmp : Int := 0
  otherServiceReceipts : Int := 0
  accountingProfit : Int := 0
  accountingAssessmentPriorProfit : Option Int := none
  independentFullYearDue : Bool := false
  pension : Int := 0
  finalWageTax : Option Int := none
  finalServiceTax : Int := 0
  finalPensionGross : Int := 0
  monthlyWageApplied : Bool := false
  age : Nat := 40
  jovemYear : Int := 0
  interest : Int := 0
  dividends : Int := 0
  gains : Int := 0
  rent : Int := 0
  rentRateBp : Int := rateRentHousing
  deriving Repr, Inhabited

/-- Which categories the household englobes (art. 22 n.º 5: all income of the category or none). -/
structure Englob where
  capital : Bool := false   -- categoria E: interest and dividends (art. 71 n.º 6)
  gains : Bool := false     -- categoria G: capital gains (art. 72 n.º 13)
  rent : Bool := false      -- categoria F: rental income (art. 72 n.º 13)
  deriving Repr, Inhabited, DecidableEq

def bpOf (rate x : Int) : Int := divR .halfUp (rate * x) 10000
def pctOf (p x : Int) : Int := divR .halfUp (p * x) 100

/-- Employee contribution, Código Contributivo art. 53 (11 %, no ceiling). -/
def ssEmployee (w : Int) : Int := bpOf tsuEmployee (pos w)
/-- Annualised independent services contribution, Código Contributivo arts. 162(1)(a), 163(5), 168(1). -/
def ssIndependent (receipts : Int) (y : YP) : Int :=
  let scaledBase := independentBasePct * pos receipts
  let cappedBase := if y.year == 2025 || y.year == 2026 then
    min scaledBase (100 * 12 * (12 * y.ias))  -- Art. 163(5): “em cada mês tem como limite máximo 12 vezes o valor do IAS”.
    else scaledBase
  divR .halfUp (tsuIndependent * cappedBase) 1000000

/-- Annual equivalent of CRC arts. 162(3), 163(3), (5) and 168(1) for the accounting assessment. -/
def ssAccounting (priorProfit : Int) (y : YP) : Int :=
  bpOf tsuIndependent (min (max priorProfit (18 * y.ias)) (144 * y.ias))

/- CRC art. 163(3) “limite mínimo de 1,5 vezes o valor do IAS” (monthly; 12 x 1,5 = 18 IAS a year), art. 163(5)
“limite máximo 12 vezes o valor do IAS” (12 x 12 = 144 IAS a year), art. 168(1) “21,4 %”; IAS 2026 € 537,13
(Portaria 480-A/2025/1 art. 2.º). Texts: law/crc163_mirror_20261213.md, law/crc168_mirror_20261213.md.
Inside: 3 456 789 x 2 140 / 10 000 = 739 752,846 -> 739 753 (half up).
Floor: 18 x 53 713 = 966 834; 966 834 x 0,214 = 206 902,476 -> 206 902.
Cap: 144 x 53 713 = 7 734 672; 7 734 672 x 0,214 = 1 655 219,808 -> 1 655 220. -/
-- provenance: statute (CRC arts. 163(3), 163(5), 168(1); Portaria 480-A/2025/1 art. 2.º)
#guard ssAccounting 3456789 y2026 == 739753
-- provenance: statute (CRC art. 163(3) floor 1,5 x IAS a month)
#guard ssAccounting 500000 y2026 == 206902
-- provenance: statute (CRC art. 163(5) cap 12 x IAS a month)
#guard ssAccounting 12345678 y2026 == 1655220

/-- One person's figures before the household is assembled. -/
structure PersonCalc where
  ss : Int
  exempt : Int        -- IRS Jovem exempt income (art. 12-B)
  dedEsp : Int        -- deduções específicas (arts 25, 31, 53) as art. 70 n.º 5 b) counts them
  netWork : Int       -- categories A, B, H after deduções específicas and the exemption
  englobed : Int      -- capital income englobed (E at 50 % for dividends, G, F)
  rb : Int            -- rendimentos brutos of art. 70 n.º 5 a) (all categories, exempt included)
  liberatoria : Int   -- income taxed at the art. 71 taxa liberatória (not englobed)
  autonomous : Int    -- tax at the art. 71/72 rates on income not englobed (cents)
  meEligible : Bool   -- predominantly A / B professional / H (art. 70 n.º 2)
  deriving Repr, Inhabited

def personCalc (p : Person) (e : Englob) (y : YP := y2025) : PersonCalc :=
  let ssA := p.pensionEmployeeDue.getD (ssEmployee (p.wages - p.shareDiscount)) -- CRC art. 48.º j); CIRS art. 25.º n.º 2: only compulsory contributions.
  let independentDue := ssIndependent p.selfEmp y
  let receiptsDue := if y.year == 2026 && p.independentFullYearDue then
    max independentDue (12 * eur 20) else independentDue  -- CRC art. 163(2), (8): “inferior a € 20,00”; gov.pt 2026: “20€ por mês”.
  let ssB := if p.exemptIndependent then 0 else if let some due := p.parallelServicesDue then due else match p.accountingAssessmentPriorProfit with
    | some priorProfit => if (y.year == 2025 || y.year == 2026) && p.independentFullYearDue then ssAccounting priorProfit y
      else receiptsDue
    | none => receiptsDue
  let ss := ssA + ssB
  let bReceipts := pos p.selfEmp
  let otherServiceReceipts := if y.year == 2025 || y.year == 2026 then pos p.otherServiceReceipts else 0
  let bProfit := if y.year == 2025 || y.year == 2026 then pos p.accountingProfit else 0
  -- CIRS art. 31.º n.º 13: after the coefficients of n.º 1 b) and c), the positive difference between 15 % of the
  -- gross service income and the sum of a) the art. 25.º n.º 1 a) amount or, if higher, the compulsory social
  -- contributions, and b)-f) documented expenses (no input: none counted) is added to the taxable income.
  -- the compulsory contributions compared are those on all the independent receipts (CRC arts. 162 (1) (a), 168 (1):
  -- 21,4 % of 70 % of the services), the n.º 1 c) services included
  let ssAll := max ssB (ssIndependent (bReceipts + otherServiceReceipts) y)
  let addBack13 := if y.year == 2025 || y.year == 2026 then
    pos (pctOf 15 (bReceipts + otherServiceReceipts) - max y.dedEsp ssAll) else 0
  let bTax := pctOf coefProfessional bReceipts + pctOf 35 otherServiceReceipts + bProfit + addBack13  -- CIRS art. 31(1)(b)–(c), (13) and art. 32.
  -- art. 12-B: exemption on A and B income, capped at 55 × IAS
  let pct := if y.jovem && decide (p.age ≤ jovemMaxAge) then jovemPct p.jovemYear else 0
  -- CIRS art. 12-B(5): "com o limite de 55 vezes o valor do IAS", for the assessment year.
  -- Annual IAS orders and operative text: owners/PT/FIXES.md (2025 and 2026, read 2026-11-26).
  let ordinaryWages := if p.finalWageTax.isSome then 0 else pos p.wages
  let exTotal := min (pctOf pct (ordinaryWages + bTax)) (55 * y.ias)
  let exA := min exTotal ordinaryWages
  let exB := exTotal - exA
  let wA := ordinaryWages - exA
  -- art. 25 n.º 1 a) and n.º 2: the greater of 8,54 × IAS and the contributions, "até à sua concorrência"
  let deA := min wA (max y.dedEsp ssA)
  let deH := min (pos p.pension) y.dedEsp                    -- art. 53 n.º 1-2
  let netWork := (wA - deA) + (bTax - exB) + (pos p.pension - deH)
  let eCap := if e.capital then p.interest + pctOf dividendEnglobPct p.dividends else 0
  let eG := if e.gains then p.gains else 0
  let eF := if e.rent then p.rent else 0
  let lib := if e.capital then 0 else p.interest + p.dividends
  let auto := p.finalWageTax.getD 0 + p.finalServiceTax + PtGlobal.NonresidentIncome.pensionTax p.finalPensionGross y.dedEsp
    + (if e.capital then 0 else bpOf rateLiberatoria (p.interest + p.dividends))
    + (if e.gains then 0 else bpOf rateGains (pos p.gains)) + (if e.rent then 0 else bpOf p.rentRateBp (pos p.rent))
  let workGross := ordinaryWages + bReceipts + bProfit + pos p.pension
  -- OWN4 2026-11-29 (LR4 REVIEW d1cb6461a7c4, 423b17dcd5c5). CIRS art. 70.º n.º 5 a) (held
  -- exchange/law/PT/pt_cirs_art70.html): «Rendimentos brutos», a soma de todos os rendimentos do ano ...
  -- declarados na declaração a que se refere o artigo 57.º»; interest and dividends at the art. 71 taxa liberatória
  -- that are not englobed are not declared and leave rb (n.º 4 b) counts them apart, sumLib). Same change as the 2025 key.
  let rb := workGross + otherServiceReceipts + (if e.capital || y.year == 2022 then p.interest + p.dividends else 0)
    + pos p.gains + pos p.rent
  { ss, exempt := exTotal, dedEsp := deA + (bReceipts + otherServiceReceipts + bProfit - bTax) + deH,
    netWork, englobed := eCap + eG + eF,
    rb, liberatoria := lib, autonomous := auto,
    meEligible := decide (rb < 2 * workGross) }  -- CIRS art. 70(2): unlisted services count only in total gross income.

/-- Ages in descending order (insertion sort: structural, so `decide` can evaluate it). -/
def insDesc (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if a ≥ b then a :: b :: l else b :: insDesc a l

def sortDesc : List Nat → List Nat
  | [] => []
  | a :: l => insDesc a (sortDesc l)

/-- Art. 78-A for the household's dependents (ages at 31 December): 600 € each; + 126 € if ≤ 3 years; + 300 €
for the second and later dependents ≤ 6 years, "independentemente da idade do primeiro" (the eldest is the first);
n.º 4: the two additions are not cumulative (the larger applies). -/
def dependentsDeduction (ages : List Nat) (y : YP := y2025) : Int :=
  let sorted := sortDesc ages
  (sorted.zipIdx.map fun (a, i) =>
    let b126 := if a ≤ 3 then dedUnder3 else 0
    let b300 := if i ≥ 1 then (if a ≤ 3 then y.depSecUnder3 else if a ≤ 6 then y.depSec4to6 else 0) else 0
    dedDependent + max b126 b300).foldl (· + ·) 0

/-- Art. 78-B: general family expenses (cents of qualifying invoices) for `nSP` taxpayers. -/
def despesasGeraisDed (amount : Int) (nSP : Int) (mono : Bool) : Int :=
  if mono then min (pctOf despGeraisRateMono amount) despGeraisCapMono
  else min (pctOf despGeraisRate amount) (limDespesasGerais * nSP)

/-- The IRS of one declaration (one or two taxpayers) with divisor `n` (1 or 2, art. 69). -/
structure DeclCalc where
  coletavel : Int
  meAbate : Int
  coleta68 : Int
  solidarity : Int
  deductions : Int
  homeLoanInterestDeduction : Int := 0
  autonomous : Int
  irs : Int            -- art. 68 + 68-A − deductions (≥ 0) + autonomous taxes
  complete : Bool := true
  deriving Repr, Inhabited

/-- Lei 24-D/2022 art. 224 (income 2022): "9870", "3", "11 620", actual general-expense
credit per holder, with the lower-tax safeguard for the former CIRS art. 70. The old floor applies after
credits and protects min(gross income, annual floor) per holder (AT liquidation guide, note 39).
All sources, original quotations, conditions and amount years: owners/PT/MIN2022_REVIEW.md. -/
def declCalc2022 (ps : List PersonCalc) (n : Int) (depDed despGer : Int) (bands : Bool)
    (y : YP) (famLimit : Int) : DeclCalc :=
  let nSP : Int := ps.length
  let rb := (ps.map (·.rb)).foldl (· + ·) 0
  let base := pos ((ps.map fun p => p.netWork + p.englobed).foldl (· + ·) 0)
  let auto := (ps.map (·.autonomous)).foldl (· + ·) 0
  let ex := (ps.map (·.exempt)).foldl (· + ·) 0
  let tax (rc : Int) := if ex = 0 then divR .halfUp (art68ScaledByY y bands n rc) 100000
    else divR .halfUp (art68ScaledByY y bands n (rc + ex) * rc) ((rc + ex) * 100000)
  -- Former art. 70 and AT note 39 count income included in the assessment.
  let workGross : Int := (ps.map fun p => pos (p.netWork + p.dedEsp + p.exempt)).foldl (· + ·) 0
  let oldGross : List Int := ps.map fun p => pos (p.netWork + p.dedEsp + p.exempt + p.englobed)
  let oldEligible := decide (workGross > 0 ∧ 2 * workGross >= oldGross.foldl (· + ·) (0 : Int))
  let oldCap := (oldGross.map fun b => pos (b - y.meRef)).foldl (· + ·) 0
  let oldColeta := if famLimit > 0 && base <= famLimit then 0 else tax base
  let oldSol := solidarityCents n base
  let oldDed := min (oldColeta + oldSol) (depDed + despGer)
  let oldNet := oldColeta + oldSol - oldDed
  let oldFinal := if oldEligible then min oldNet oldCap else oldNet
  let old : DeclCalc :=
    { coletavel := base, meAbate := 0,
      coleta68 := oldColeta - (oldNet - oldFinal), solidarity := oldSol, deductions := oldDed,
      autonomous := auto, irs := oldFinal + auto }
  let excluded := decide (rb > eur 11620 * nSP)
  -- A partial joint credit does not identify each holder's credit. Zero and full caps are unambiguous.
  let creditsKnown := decide (nSP <= 1 ∨ despGer = 0 ∨ despGer = limDespesasGerais * nSP)
  if !creditsKnown && !excluded then
    if oldFinal = 0 then old else
      { old with coleta68 := 0, solidarity := 0, deductions := 0, irs := auto, complete := false }
  else
    let credit := if nSP = 0 then 0 else despGer / nSP
    let g := divR .halfUp (credit * 100000) y.firstRate
    let amounts := ps.map fun p => if p.meEligible && !excluded then
        min (pos (p.rb - p.dedEsp)) (pos (eur 9870 - 3 * pos (p.rb - eur 9870) - p.dedEsp - g))
      else 0
    let abate := amounts.foldl (· + ·) 0
    let rc := pos (base - abate)
    let coleta := tax rc
    let sol := solidarityCents n rc
    let ded := min (coleta + sol) (depDed + despGer)
    let current : DeclCalc :=
      { coletavel := rc, meAbate := abate, coleta68 := coleta, solidarity := sol,
        deductions := ded, autonomous := auto, irs := coleta + sol - ded + auto }
    if old.irs < current.irs then old else current

/-- CIRS art. 78-E(1)(b), (5): “15 %”; “€ 296 + [€ 450 - € 296) ...”; art. 69 joint divisor. -/
def homeLoanInterestCredit (interest taxable divisor firstLimit : Int) : Int :=
  let low := divisor * firstLimit
  let high := divisor * eur 30000
  let cap := if taxable ≤ low then eur 450 else if high ≤ taxable then eur 296
    else eur 296 + divR .halfUp (eur (450 - 296) * (high - taxable)) (high - low)
  min cap (pctOf 15 (pos interest))

def declCalc (ps : List PersonCalc) (n : Int) (depDed despGer : Int) (bands : Bool := false)
    (y : YP := y2025) (famLimit : Int := 0) (homeLoanInterest : Int := 0) : DeclCalc :=
  if y.year = 2022 then declCalc2022 ps n depDed despGer bands y famLimit else
  let nSP : Int := ps.length
  let sumRB := (ps.map (·.rb)).foldl (· + ·) 0
  let sumLib := (ps.map (·.liberatoria)).foldl (· + ·) 0
  -- art. 70 n.º 4: no abatimento for anyone when the household passes either limit
  let excluded := decide (sumRB > 22 * 14 * y.ias / 10 * nSP) || decide (sumLib > 14 * y.ias * nSP)
  let abates := ps.map fun p => if p.meEligible && !excluded then meAbateY y p.rb p.dedEsp else 0
  let abate := abates.foldl (· + ·) 0
  let rc := pos ((ps.map fun p => p.netWork + p.englobed).foldl (· + ·) 0 - abate)
  let ex := (ps.map (·.exempt)).foldl (· + ·) 0
  -- art. 22 n.º 4 and 7: exempt income counts for the rate applied to the rest
  let coleta0 := if ex = 0 then divR .halfUp (art68ScaledByY y bands n rc) 100000
    else divR .halfUp (art68ScaledByY y bands n (rc + ex) * rc) ((rc + ex) * 100000)
  -- income 2022-2023 (Lei 114/2017 wording of art. 70): n.º 2-3 no art. 68 tax for 3-4 / 5+ dependents up to
  -- the limit (`famLimit`, halved per spouse when not taxed jointly); n.º 1 and 4: the art. 68 tax may not leave a
  -- titular whose income is predominantly A, B (Portaria 1011/2001) or H less than the floor `y.meRef`
  let coleta1 := if !y.meNew && famLimit > 0 && rc ≤ famLimit then 0 else coleta0
  let earners := ps.filter (·.rb > 0)
  let coleta := if !y.meNew && !earners.isEmpty && earners.all (·.meEligible) then
      min coleta1 (pos (sumRB - y.meRef * (earners.length : Int)))
    else coleta1
  let sol := divR .halfUp (solidarityCents n rc * y.solidarityBp) 10000  -- Azores 70 % (DLR 2/99/A art. 4.º)
  let priorDeductions := min (coleta + sol) (depDed + despGer)
  let homeLoanInterestDeduction := min (pos (coleta - priorDeductions)) (homeLoanInterestCredit homeLoanInterest rc n y.lim1)
  let ded := priorDeductions + homeLoanInterestDeduction
  let auto := (ps.map (·.autonomous)).foldl (· + ·) 0
  { coletavel := rc, meAbate := abate, coleta68 := coleta, solidarity := sol, deductions := ded, homeLoanInterestDeduction,
    autonomous := auto, irs := coleta + sol - ded + auto }

/-- All the choices a household can make. -/
def englobOptions : List Englob :=
  [false, true].flatMap fun a => [false, true].flatMap fun b => [false, true].map fun c =>
    { capital := a, gains := b, rent := c }

structure HouseCalc where
  unit : String
  englob : Englob
  decls : List DeclCalc
  irs : Int
  solidarity : Int
  ss : Int
  ps : List PersonCalc
  complete : Bool := true
  deriving Inhabited

/-- Assess the household under one unit ("joint", "separate", "single") and one englobamento choice. -/
def houseCalc (persons : List Person) (ages : List Nat) (despGer : Int) (unit : String) (e : Englob)
    (bands : Bool := false) (y : YP := y2025) (despGer2 : Int := 0)
    (separateInvoiceConvention : Bool := false) (homeLoanInterest : Int := 0) (unmarriedInterest : List Int := []) : HouseCalc :=
  let ps := persons.map (personCalc · e y)
  let ss := (ps.map (·.ss)).foldl (· + ·) 0
  let dep := dependentsDeduction ages y
  let fam (k : Nat) (half : Bool) : Int :=
    let v := if k ≥ 5 then y.famEx5 else if k ≥ 3 then y.famEx34 else 0
    if half then v / 2 else v
  let nk := ages.length
  let mono := persons.length == 1 && !ages.isEmpty
  let decls :=
    if unit == "joint" then [declCalc ps 2 dep (despesasGeraisDed despGer 2 false) bands y (fam nk false) homeLoanInterest]
    else if persons.length == 1 then [declCalc ps 1 dep (despesasGeraisDed despGer 1 mono) bands y (fam nk false) homeLoanInterest]
    else if unit == "separate" then
      -- CIRS art. 78(14)(b): each spouse's own invoices plus half of dependent invoices.
      -- Equal invoice splitting below is a declared per-spouse convention only;
      -- a positive aggregate without that convention is marked uncomputed below.
      ps.map fun p => declCalc [p] 1 (dep / 2) (despesasGeraisDed (despGer / 2) 1 false) bands y (fam nk true)
    else
      -- two unmarried adults: the children are in the first adult's agregado; `despGer2` is the second adult's own
      -- art. 78-B invoices (0 unless a convention flag gives them, see Country.lean)
      ps.zipIdx.map fun (p, i) =>
        declCalc [p] 1 (if i = 0 then dep else 0) (despesasGeraisDed (if i = 0 then despGer else despGer2) 1 (i = 0 && !ages.isEmpty)) bands y
          (if i = 0 then fam nk false else 0) (unmarriedInterest.getD i 0) -- CIRS art. 78.º-E(1)(b),(5): interest actually borne on this return.
  -- CIRS art. 78(14)(b), Lei 42/2016 wording, applies in both 2025 and 2026.
  -- An aggregate large enough for the joint cap still need not establish two
  -- separate credits: all invoices may belong to just one spouse.
  let separateInvoiceUnknown := unit == "separate" && decide (despGer > 0) && !separateInvoiceConvention
  let complete := decls.all (·.complete) && !separateInvoiceUnknown
  { unit, englob := e, decls, complete,
    irs := if complete then (decls.map (·.irs)).foldl (· + ·) 0 else (ps.map (·.autonomous)).foldl (· + ·) 0,
    solidarity := if complete then (decls.map (·.solidarity)).foldl (· + ·) 0 else 0, ss, ps }

/-! ## Abono de família para crianças e jovens (DL 176/2003; Portaria 112/2025/1) -/

def nthD (l : List Int) (i : Nat) : Int := l.getD i 0

/-- The escalão (1-5) of reference income `income / div` (cents/year; compared exactly, no rounding): DL 176/2003 art. 14 n.º 2-3, limits × 14 × IAS. -/
def abonoEscalao (income div : Int) (y : YP := y2025) : Nat :=
  let i := if y.abonoIncomeIas > 0 then y.abonoIncomeIas else y.ias
  let lims := y.abonoIncomeLimitsTenths.map fun t => t * 14 * i
  1 + (lims.filter fun l => decide (l * div < 10 * income)).length

/-- Annual abono for the household: `income` = the agregado's total income (cents), children's ages, monoparental.
Ages: ≤ 2 = "≤ 36 meses", 3-5 = "36-72 meses", ≥ 6 = "> 72 meses" (age in whole years during most of the year).
Titulares: children under 24 (art. 11 n.º 2; those over 16 assumed in education).
In 2022 each half-year has its own table and income classes; the supplied age bands and household facts are
held constant, and the art. 15 school payment belongs only to the half containing September. -/
def abono (income : Int) (ages : List Nat) (mono : Bool) (annualRound : Bool := false) (y : YP := y2025) : Int × Nat :=
  let tit := sortDesc (ages.filter (· < 24))
  let nT := tit.length
  if nT = 0 then (0, 0) else
  let esc := abonoEscalao income (nT + 1) y         -- art. 9 n.º 1 a): divided by titulares + 1
  if esc ≥ 5 then (0, esc) else
  -- Portaria 224/2022 art. 3 and DL 56/2022 art. 4: July effective date, not a whole-year replacement.
  let periods : List (YP × Int × Bool) :=
    if y.year = 2022 then [(y2022FirstHalf, 6, false), (y, 6, true)] else [(y, 12, true)]
  let annual := tit.map fun a =>
    let portions := periods.map fun (p, months, september) =>
      let e := abonoEscalao income (nT + 1) p
      if e ≥ 5 then (0, 0, 0) else
      let i := e - 1
      let row := p.abonoM.getD i (0, 0, 0)
      let rate := if e = 1 then p.abonoMonoFirstBps else p.abonoMonoOtherBps
      let base := if a ≤ 2 then row.1 else if a ≤ 5 then row.2.1 else row.2.2
      -- DL 176/2003 art. 14-A / annual orders art. 3: each eligible young child in the household.
      let maj := if nT ≥ 2 ∧ a ≤ 2 then (if nT = 2 then nthD p.abonoMaj2 i else nthD p.abonoMajN i) else 0
      let m := base + maj
      -- Art. 15: one extra monthly amount in September for enrolled first-class children aged 6-16.
      let count := months + (if september && e = 1 && 6 ≤ a && a ≤ 16 then 1 else 0)
      (m * count, bpOf rate m * count, rate * m * count)
    let amount := (portions.map (·.1)).foldl (· + ·) 0
    let monoExtra := if annualRound then
        divR .halfUp ((portions.map (·.2.2)).foldl (· + ·) 0) 10000
      else (portions.map (·.2.1)).foldl (· + ·) 0
    amount + (if mono then monoExtra else 0)
  (annual.foldl (· + ·) 0, esc)

end PTTax26

-- B6 statute tests: begin (euro cents, 2026, first IRS bracket limit 8 342 EUR; expected values by arithmetic from the anchored amounts (PtGlobal/Anchors.lean) and CIRS art. 78.º-E; not the model's output)
/- CIRS art. 78.º-E n.º 1 (b): 15 % of the home-loan interest, at most 296 EUR; n.º 5: at most 450 EUR for taxable income up
   to the first bracket limit, falling linearly to 296 EUR at 30 000 EUR (both x the art. 69 divisor).
   interest 1 000, taxable 8 000: 15 % = 150 EUR; interest 5 000, taxable 8 000: 450 EUR; taxable 30 000: 296 EUR;
   taxable 19 171 (half-way): 296 + 154 x 1/2 = 373 EUR; joint (divisor 2), taxable 38 000: 296 + 154 x 22 000 / 43 316 =
   296 + 78,2159 -> 374,22 EUR. -/
-- provenance: statute (CIRS art. 78.º-E n.º 1 (b), n.º 5, via anchor anchor_PTTax26_homeLoanInterestCredit)
#guard PTTax26.homeLoanInterestCredit 100000 800000 1 834200 == 15000
#guard PTTax26.homeLoanInterestCredit 500000 800000 1 834200 == 45000
#guard PTTax26.homeLoanInterestCredit 500000 3000000 1 834200 == 29600
#guard PTTax26.homeLoanInterestCredit 500000 1917100 1 834200 == 37300
#guard PTTax26.homeLoanInterestCredit 500000 3800000 2 834200 == 37422
-- B6 statute tests: end
