import BETax.Years
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Belgium 2025 (AI 2026): the computation, provision by provision

Household → per adult: ONSS 13,07 % less the social work bonus (loi 20.12.1999) → net remuneration → forfait art. 51
→ professional income → quotient conjugal art. 87-88 (joint returns) → art. 130 tariff → exempt sum art. 131-134
(own tariff, transfers between spouses, refundable child credit) = impôt Etat → LSF art. 5/2 impôt Etat réduit →
Brussels centimes (32,591 %) → municipal tax art. 466 on federal + regional → federal credits (fiscal work bonus
art. 289ter/1, child credit art. 134 § 3) → CSSS (loi 30.03.1994 art. 108) → Famiris family allowances.
Everything in cents; output in whole euros (half-up), cents in `detail`.
-/

namespace BETax
open TaxKernel

/-- Round half up to the cent: `n / d`. -/
def hu (n d : Int) : Int := divR .halfUp n d
/-- `rate` bp of `x` cents, half-up to the cent. -/
def pctBp (rate x : Int) : Int := hu (rate * x) 10000
/-- A schedule's tax in cents (ticks are cents × bp). -/
def schedTax (s : Schedule) (x : Int) : Int := hu (s.ticks (pos x)) 10000

/-! ## Social -/

/-- Volet A of the work bonus for monthly reference wage `s` (cents). -/
/- RD17January2000 art1 §2 c): «R(pA) et R(pB) sont arrondis à la deuxième décimale après la virgule, 0,005 étant arrondi vers le haut». Final amount, both income2025/2026 (also the existing post-April2024 A/B path). Official Justel updated27October2025, https://www.ejustice.just.fgov.be/eli/arrete/2000/01/17/2000022082/justel SHA256 74f61bf09c7a74ea1fb99e8cf6738178e410f66b1459d4b3d5dadbbd69f22307. Actual service fractions remain outside the equal-month profile. -/
def WorkBonus.ra (w : WorkBonus) (s : Int) : Int :=
  if s ≤ w.thrA then w.maxA else if s ≤ w.endA then pos (hu (10000 * w.maxA - w.coefA * (s - w.thrA)) 10000) else 0
/-- Volet B. -/
def WorkBonus.rb (w : WorkBonus) (s : Int) : Int :=
  if s ≤ w.thrB then w.maxB else if s ≤ w.thrA then pos (hu (10000 * w.maxB - w.coefB * (s - w.thrB)) 10000) else 0
/-- One month: (P_A, P_B) after "écrêtement ... sur le calcul basé sur le volet B et ensuite ... volet A" so that the
bonus never exceeds the personal contributions due. -/
def WorkBonus.month (w : WorkBonus) (s : Int) : Int × Int :=
  let due := pctBp onssBp s
  let a := w.ra s
  let b := w.rb s
  let excess := pos (a + b - due)
  (a - pos (excess - b), pos (b - excess))

/-- A pre-April-2024 table: R rounded to the cent ("R est arrondi arithmétiquement à l'unité la plus proche"). -/
def WbOld.r (w : WbOld) (s : Int) : Int :=
  if s ≤ w.thr then w.max
  else if s ≤ w.mid then pos (w.max - hu (w.coef1 * (s - w.thr)) 10000)
  else if s ≤ w.stop then pos (w.max2 - hu (w.coef2 * (s - w.thr)) 10000) else 0

/-- One month's (P_A, P_B). Before April 2024 there is one reduction (P = R, at most the personal contributions
due); it is booked as volet A because art. 289ter/1 credits it at 33,14 %, the volet-A rate (versions before the
replacement of al. 2 by Lprog 22.12.2023 art. 19, 1°, applicable to reductions granted from 01.04.2024). -/
def WbSpec.month : WbSpec → Int → Int × Int
  | .old w, s => (min (w.r s) (pctBp onssBp s), 0)
  | .ab w, s => w.month s

/-- Annual employee social security of one wage earner (12 equal months, each on that month's work-bonus table;
for 2025 January on the January 2025 table, February-December on the table from 1 February 2025). Returns (ONSS
gross, bonus A, bonus B). -/
def onssYear (wage : Int) (P : YearP := p2025) : Int × Int × Int :=
  if wage ≤ 0 then (0, 0, 0) else
  let s := hu wage 12
  let due := pctBp onssBp s
  let ms := P.wbMonths.map fun m => m.month s
  (12 * due, sumInts (ms.map (·.1)), sumInts (ms.map (·.2)))

/-- ONSS 2025/3 work-bonus instruction for a declared full-year half-time
schedule: «Travailleurs à temps partiel et assimilés: S = (W/H) x U» and
«P = (H/U) x R». With H/U=0.50, the full-time reference is twice actual
monthly pay and each monthly R component is halved and capped by actual due.
https://www.socialsecurity.be/employer/instructions/dmfa/fr/2025-3/instructions/deductions/workers_reductions/workbonus.html
Held official copy SHA256 df862a492baa35477498f5015927e4feaa04c5be680f3f3af371fc8f8f2c2ea6.
The input flag certifies equal monthly pay and exact half-time service. -/
def onssYearHalfTime (wage : Int) (P : YearP := p2025) : Int × Int × Int :=
  if wage ≤ 0 then (0, 0, 0) else
  let s := hu wage 12
  let due := pctBp onssBp s
  let ms := P.wbMonths.map fun m =>
    let (ra, rb) := m.month (2 * s)
    let a := hu ra 2
    let b := hu rb 2
    let excess := pos (a + b - due)
    (a - pos (excess - b), pos (b - excess))
  (12 * due, sumInts (ms.map (·.1)), sumInts (ms.map (·.2)))

/-- ONSS DmfA 2025/3 work-bonus rule: «Travailleurs à temps partiel et
assimilés: S = (W/H) x U» and «P = (H/U) x R». The declared service
numerator/denominator applies to twelve equal-pay months; P.wbMonths keeps
2025 January and February onward on their own dated tables.
https://www.socialsecurity.be/employer/instructions/dmfa/fr/2025-3/instructions/deductions/workers_reductions/workbonus.html
Held official copy SHA256 df862a492baa35477498f5015927e4feaa04c5be680f3f3af371fc8f8f2c2ea6. -/
def onssYearDeclaredService (wage : Int) (P : YearP) (num den : Int) : Int × Int × Int :=
  if wage ≤ 0 || num ≤ 0 || den ≤ 0 then (0, 0, 0) else
  -- ONSS2025/3 work bonus: «La fraction H/U est arrondie après la
  -- deuxième décimale (0,005 devient 0,01)» and cannot exceed1.
  let service := min 100 (hu (100 * num) den)
  let w := hu wage 12
  let due := pctBp onssBp w
  let s := hu (w * den) num
  let ms := P.wbMonths.map fun m =>
    let (ra, rb) := m.month s
    let a := hu (ra * service) 100
    let b := hu (rb * service) 100
    let excess := pos (a + b - due)
    (a - pos (excess - b), pos (b - excess))
  (12 * due, sumInts (ms.map (·.1)), sumInts (ms.map (·.2)))

/-- Art. 289ter/1: the fiscal work bonus (cap per income year). -/
def fiscalWorkBonus (a b : Int) (P : YearP := p2025) : Int :=
  min P.wbFiscalCap (hu (wbFiscalA * a) 100000 + hu (wbFiscalB * b) 100000)

/-! ## Income tax -/

/-- Art. 51: professional income after the flat-rate expenses (wages and profits are separate categories, each
with its own cap). `net` = gross less personal contributions. -/
def afterForfait (net : Int) (P : YearP := p2025) : Int := net - min P.forfaitCap (pctBp forfaitRate (pos net))

/-- Art. 132: the supplements for `n` children of which `u3` under 3. -/
def childSupp (n u3 : Nat) (P : YearP := p2025) : Int :=
  familyTotal P.childTotals P.childExtra n + P.under3Supp * (u3 : Int)

/-- Art. 133 al. 2-3: the single parent's additional supplement (taxable income `t`, net professional income `p`). -/
def spExtra (t p : Int) (P : YearP := p2025) : Int :=
  if t ≥ P.spExtraTo ∨ p < P.spExtraMinProf then 0
  else if t ≤ P.spExtraFrom then P.spExtraFull
  else hu (P.spExtraFull * (P.spExtraTo - t)) (P.spExtraTo - P.spExtraFrom)

/-- One taxpayer's position after art. 134: the layers of the exempt sum (art. 134 § 3 al. 4, 1°: "censée être
constituée consécutivement" of the base and art. 133 supplements, then the child supplements, then the art. 133 al. 2
extra supplement). -/
structure Exempt where
  nonchild : Int
  child : Int
  extra : Int := 0
  deriving Repr

def Exempt.total (e : Exempt) : Int := e.nonchild + e.child + e.extra

/-- Tax of one taxpayer after the exempt sum: art. 130 tax less the art. 134 § 2 tax on the exempt sum, not below 0. -/
def taxAfterExempt (t : Int) (e : Exempt) (P : YearP := p2025) : Int :=
  pos (schedTax P.art130 t - schedTax P.art134 e.total)

/-- Art. 134 § 3: the part of the tax on the exempt sum that cannot be set off and that relates to the child
supplements (and, al. 5, to the extra supplement); "il n'est pas tenu compte de la partie de la quotité ... qui excède
le revenu imposable et qui n'est pas constituée des suppléments". Returns (child part, extra part), before the cap. -/
def unusedParts (t : Int) (e : Exempt) (P : YearP := p2025) : Int × Int :=
  let a := min e.nonchild (pos t)
  let base := max (schedTax P.art130 t) (schedTax P.art134 a)
  let top := schedTax P.art134 (a + e.child + e.extra)
  let unused := pos (top - base)
  let taxEx := schedTax P.art134 (a + e.child + e.extra) - schedTax P.art134 (a + e.child)
  let taxCh := schedTax P.art134 (a + e.child) - schedTax P.art134 a
  let uEx := min unused taxEx
  (min (unused - uEx) taxCh, uEx)

/-- The tax position of the household's income-tax unit(s). -/
structure Position where
  taxable : List Int      -- art. 130 taxable income per return/spouse (after quotient)
  basic : Int             -- Σ art. 130 tax
  exemptTax : Int         -- Σ art. 134 tax on the exempt sums (as used)
  impotEtat : Int         -- Σ tax after the exempt sums (LSF art. 5/2 § 2, 3°-4°)
  childCredit : Int       -- art. 134 § 3 refundable credit
  quotient : Int          -- amount attributed under art. 87-88
  childrenTo : Nat        -- index of the spouse/adult carrying the art. 132 supplements
  deriving Repr

/-- A single taxpayer (or a cohabitant taxed separately). -/
def single (t p : Int) (nKids u3 : Nat) (claimsKids : Bool) (P : YearP := p2025) : Position :=
  let n := if claimsKids then nKids else 0
  let sp := claimsKids && nKids > 0
  let e : Exempt := { nonchild := P.exemptBase + (if sp then P.singleParentSupp else 0),
                      child := childSupp n (if claimsKids then u3 else 0) P,
                      extra := if sp then spExtra t p P else 0 }
  let (uc, ue) := unusedParts t e P
  let credit := min uc (P.childCreditCap * (n : Int)) + ue
  { taxable := [t], basic := schedTax P.art130 t, exemptTax := schedTax P.art134 e.total,
    impotEtat := taxAfterExempt t e P, childCredit := credit, quotient := 0, childrenTo := 0 }

/-- Two separately taxed adults (cohabitants): the sum of their positions. -/
def combine (a b : Position) (ts : List Int) (kidsTo : Nat) : Position :=
  { taxable := ts, basic := a.basic + b.basic, exemptTax := a.exemptTax + b.exemptTax,
    impotEtat := a.impotEtat + b.impotEtat, childCredit := a.childCredit + b.childCredit, quotient := 0,
    childrenTo := kidsTo }

/-- Art. 134 § 4: joint taxation with the child supplements at spouse `h` (taxable `th`), the other `l`. -/
def jointExempt (th tl : Int) (nKids u3 : Nat) (P : YearP := p2025) : Exempt × Exempt :=
  let exemptBase := P.exemptBase
  let ec := childSupp nKids u3 P
  let eh := exemptBase + ec
  let el := exemptBase
  -- 4°: "la totalité de l'excèdent" of the spouse without the supplements goes to the other spouse
  let lToH := if tl < el then el - tl else 0
  -- 3°: the excess of the spouse with the supplements, "limité ... à la différence positive entre le revenu imposable
  -- et la quotité ... de l'autre conjoint"
  let hToL := if th < eh then min (eh - th) (pos (tl - el)) else 0
  -- al. 2, 1°: the transferred part "est censée être constituée en priorité du montant de base"
  let movedBase := min hToL exemptBase
  let movedChild := hToL - movedBase
  ({ nonchild := exemptBase + lToH - movedBase, child := ec - movedChild },
   { nonchild := exemptBase - lToH + movedBase, child := movedChild })

def jointPosition (th tl : Int) (nKids u3 : Nat) (q : Int) (hIdx : Nat) (P : YearP := p2025) : Position :=
  let (eh, el) := jointExempt th tl nKids u3 P
  let (ch, _) := unusedParts th eh P
  let (cl, _) := unusedParts tl el P
  -- 6°: the credit "ne peut excéder le montant maximum ... pour les deux conjoints ensemble"
  let credit := min (ch + cl) (P.childCreditCap * (nKids : Int))
  { taxable := if hIdx = 0 then [th, tl] else [tl, th],
    basic := schedTax P.art130 th + schedTax P.art130 tl,
    exemptTax := schedTax P.art134 eh.total + schedTax P.art134 el.total,
    impotEtat := taxAfterExempt th eh P + taxAfterExempt tl el P, childCredit := credit, quotient := q,
    childrenTo := hIdx }

/-- Joint return of spouses with professional incomes p1, p2 (and no other global income): the four readings the
statute allows and their choice rules: art. 87-88 quotient "sauf si l'impôt Etat ... s'en trouve majoré"; art. 134
§ 4 al. 3 supplements to the lower-income spouse "si de ce fait l'impôt Etat ... s'en trouve diminué". -/
def joint (p1 p2 : Int) (nKids u3 : Nat) (P : YearP := p2025) : Position :=
  let (hi, lo, hiIdx) := if p1 ≥ p2 then (p1, p2, 0) else (p2, p1, 1)
  let q := attributedAmount hi lo quotientPct P.quotientCap
  let variants : List (Int × Int × Int) := [(hi, lo, 0), (hi - q, lo + q, q)]
  let cands := variants.foldr (fun (th, tl, qq) acc =>
      -- spouse with the higher taxable income carries the supplements by default (2°); the other on request (al. 3)
      let h := jointPosition th tl nKids u3 qq hiIdx P
      let l := jointPosition tl th nKids u3 qq (1 - hiIdx) P
      h :: l :: acc) []
  -- Income2025/2026: CIR87/88 «une quote-part ... est imputée ... sauf si l'impôt Etat ... s'en trouve majoré»;
  -- CIR134§4al3 lower-spouse supplements only «si de ce fait l'impôt Etat ... s'en trouve diminué».
  -- LSF5/2 State tax precedes refundable child credit. On a State-tax tie the quotient remains imputed;
  -- equal-State-tax child allocations retain the higher-income spouse, the first candidate for each quotient.
  -- Held official originals/versions/conditions: owners/BE/JOINT_STATE_SOURCES.json.
  if P.year == 2025 || P.year == 2026 then
    cands.foldl (fun best c =>
        if c.impotEtat < best.impotEtat ||
            (c.impotEtat == best.impotEtat && c.quotient > best.quotient) then c else best)
      (cands.headD (single 0 0 0 0 false))
  else
    -- Earlier-year algorithm retained; this correction does not certify their statutory choice criteria.
    cands.foldl (fun best c =>
        if c.impotEtat - c.childCredit < best.impotEtat - best.childCredit then c else best)
      (cands.headD (single 0 0 0 0 false))

/-! ## Regional and municipal -/

/-- LSF art. 5/2 § 1: impôt Etat réduit. -/
def reduit (etat : Int) : Int := etat - hu (etat * autonomyPcm) 100000
/-- Brussels centimes additionnels on the impôt Etat réduit (LSF art. 5/1 § 1, 1°). -/
def regionalTax (red : Int) : Int := hu (red * brusselsCentimesPcm) 100000

/-! ## Family allowances (Famiris) -/

/-- Social-supplement amount per child (art. 9) for one month's barème. -/
def famSocial (b : FamBareme) (income : Int) (n : Nat) (mono : Bool) (age : Nat) : Int :=
  let pick := fun (p : Int × Int) => if age ≤ 11 then p.1 else p.2
  if income < b.plafond1 then
    if n = 1 then pick b.soc1 else if n = 2 then (if mono then pick b.soc2mono else pick b.soc2)
    else (if mono then pick b.soc3mono else pick b.soc3)
  else if income < b.plafond2 then (if n = 1 then 0 else if n = 2 then b.mid2 else b.mid3)
  else 0

/-- The Brussels regime (art. 7, 9, 35) for one month. -/
def famNewMonth (b : FamBareme) (income : Int) (ages : List Nat) (mono : Bool) (y0 : Nat := 6) : Int :=
  let n := ages.length
  let anySoc := ages.any fun a => famSocial b income n mono a > 0
  sumInts (ages.map fun a =>
    let soc := famSocial b income n mono a
    -- "Enfant unique qui ne bénéficie d'aucun des suppléments": the 0-11 amount at every age
    let base := if a ≤ 11 || (n = 1 && !anySoc) then b.base011 else b.base1217
    -- born before 01/12/2019 (art. 35, until 31/12/2025): aged at least `y0` = income year − 2019 at its end
    let ded := if a ≥ y0 then b.deduct else 0
    if a ≥ 25 then 0 else base - ded + soc)

/-- LGAF age-supplement tier for age `a` (0 = none). -/
def ageTier (a : Nat) : Nat := if a ≤ 5 then 0 else if a ≤ 11 then 1 else if a ≤ 17 then 2 else 3

/-- The transitional LGAF amounts (art. 35 ordonnance; barème part "MONTANTS LOI GÉNÉRALE"), for a family whose
children all had rights in December 2019. `frozen`: footnote (3): "le supplément d'âge de décembre 2019 ne [peut] à
aucun moment augmenter après le 31 décembre 2019" (the tier of age − 6). -/
def famOldMonth (b : FamBareme) (income : Int) (ages : List Nat) (mono : Bool) (frozen : Bool) (y0 : Nat := 6) :
    Int :=
  let sorted := (ages.toArray.qsort (· > ·)).toList   -- rank 1 = eldest
  let monoOk := mono && income ≤ b.plafond1
  let rec go (l : List Nat) (rank : Nat) : Int :=
    match l with
    | [] => 0
    | a :: rest =>
      let amt := b.old.getD rank (b.old.getLastD 0)
      let ms := if monoOk then b.oldMono.getD rank (b.oldMono.getLastD 0) else 0
      let tier := if frozen then min (ageTier a) (ageTier (a - y0)) else ageTier a
      let firstOrd := rank = 0 && ms = 0
      let agesupp := if tier = 0 then 0 else
        (if firstOrd then b.ageFirst else b.ageOther).getD (tier - 1) 0
      (if a ≥ 25 then 0 else amt + ms + agesupp) + go rest (rank + 1)
  go sorted 0

/-- The art. 15 July supplement for age `age` from a year's amounts [0-5, 6-11, 12-24]. -/
def julyAgeSuppOf (amts : List Int) (age : Nat) : Int :=
  if age ≤ 5 then amts.getD 0 0 else if age ≤ 11 then amts.getD 1 0 else if age ≤ 24 then amts.getD 2 0 else 0

/-- Annual Brussels family allowances: the twelve monthly barèmes of the income year (2025: January + 11 × February)
+ the July age supplement; the family gets the higher of the Brussels and the transitional amounts ("Famiris vous
verse toujours le montant le plus élevé"). Children with rights in December 2019 (born before 01/12/2019) are those
aged at least `y0` = year − 2019 at the end of the income year. -/
def famiris (income : Int) (ages : List Nat) (mono : Bool) (frozen : Bool) (P : YearP := p2025) : Int × Bool :=
  let ages := ages.filter (· < 25)
  if ages.isEmpty then (0, false) else
  let y0 : Nat := P.year - 2019
  let newY := sumInts (P.famMonths.map fun b => famNewMonth b income ages mono y0)
  let oldOk := ages.all (· ≥ y0)
  let oldY := if oldOk then sumInts (P.famMonths.map fun b => famOldMonth b income ages mono frozen y0)
              else 0
  let july := sumInts (ages.map (julyAgeSuppOf P.julyAmts))
  if oldY > newY then (oldY + july, true) else (newY + july, false)

/-! ## The household -/

structure Opts where
  /-- `none`: the City of Brussels' rate for the income year (`YearP.communeBp`), or with `--oecd` the OECD's
  (`YearP.oecdCommuneBp`) -/
  communeBp : Option Int := none
  frozenAge : Bool := true
  oecd : Bool := false
  janTable : Bool := false
  /-- `--eurostat`: ESMS 3.4, `YearP.startOfYear` -/
  eurostat : Bool := false
  /-- `--euromod` (convention, not statute): EUROMOD J2.0+'s documented municipal surcharge for a Brussels resident
  (`euromodBxlBp`) and its 30 June reference date for the work-bonus table and the Famiris barème (`YearP.atJune`) -/
  euromod : Bool := false
  deriving Repr

/-- EUROMOD J2.0+ convention (round 14; not statute): EUROMOD applies the average local surcharge of the region instead
of a named commune's rate. Methodology: EUROMOD Country Report Belgium 2022-2025 (JRC, 2026; `software/euromod/
country_reports/Y16_CR_BE.pdf`, sha256 f8b61921...), section 2.7.5.1.1 "Municipality taxes (tinmu_be)": "these tax
rates are calculated taking the weighted average of all local tax rates in each region (with weighting factor the
population numbers per municipality)"; Table 2.68 "Average local tax rate per region in % [2022-2025]", row
"Brussels: 6.3% (2022), 6.2% (2023), 6.2% (2024), 6.2% (2025)". The same values are in EUROMOD policy parameters
J2.0+.xlsx, sheet BE, row 31.1.1 `$tinmu_Bxl_rate`, and the model's BE.xml policy `tinmu_be`. In basis points of
the tax base (federal after reductions + regional, as `commune` below and EUROMOD's `tin_s * $tinmu_Bxl_rate`). -/
def euromodBxlBp (y : Nat) : Int := if y ≤ 2022 then 630 else 620
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem euromodBxlBp_values : euromodBxlBp 2022 = 630 ∧ euromodBxlBp 2023 = 620 ∧ euromodBxlBp 2024 = 620 ∧
    euromodBxlBp 2025 = 620 := by decide

def parseOpts (args : List String) : Opts :=
  args.foldl (fun o a =>
    if a == "--oecd" then { o with oecd := true, communeBp := none, frozenAge := false }
    else if a == "--jan-table" then { o with janTable := true }
    else if a == "--eurostat" then { o with eurostat := true }
    else if a == "--euromod" then { o with euromod := true }
    else if a.startsWith "--commune-bp=" then
      { o with communeBp := match (toString (a.drop 13)).toInt? with | some n => some n | none => o.communeBp }
    else if a == "--unfrozen-age" then { o with frozenAge := false }
    else o) {}

def cents (x : Int) : Int := 100 * x
def euros (c : Int) : Int := hu c 100

def compute (o : Opts) (c : HouseholdLine) : Out :=
  let P0 := yearP c.year
  let P0' := if o.euromod then P0.atJune else P0
  let P1 := if o.eurostat then P0'.startOfYear else P0'
  let P := if o.janTable then P1.janOnly else P1
  let communeBp := o.communeBp.getD
    (if o.oecd then P.oecdCommuneBp else if o.euromod then euromodBxlBp c.year else P.communeBp)
  let ads := c.adults
  let joint? := c.isCouple && c.married
  let cohab := c.isCouple && !c.married && (c.bool? "cohabiting").getD false
  -- Income2025 ordinary nonmanual one-third schedule, all 12 equal-pay months:
  -- ONSS2025/3 work-bonus instructions «Travailleurs à temps partiel ...
  -- S = (W/H) x U»; Q3 maximum reference monthly EUR3271.48 gives R=0
  -- above it. The flag certifies that each worker's monthly full-time
  -- reference exceeds the applicable ceiling for all 2025 months.
  -- https://www.socialsecurity.be/employer/instructions/dmfa/fr/2025-3/instructions/deductions/workers_reductions/workbonus.html
  -- SHA256 df862a492baa35477498f5015927e4feaa04c5be680f3f3af371fc8f8f2c2ea6.
  let oneThird := c.year == 2025 &&
    (c.bool? "bePayrollQ32025OneThirdAllWorkersConfirmed").getD false &&
    ads.length > 0 && ads.length <= 2 && c.nChildren == 0 &&
    ads.all (fun a => a.wages > 0 && a.selfEmployment == 0 && a.pension == 0 &&
      25 * a.wages > 327148 && 75 * a.wages >= 1123389)
  -- L29June1981 art.38 §2; ONSS 2025/3 work bonus:
  -- «S = (W/H) x U» and «P = (H/U) x R» for each ordinary employee.
  -- Certified half-time service applies to one or two workers; separate
  -- independent income does not change the wage-service ratio. Each
  -- month's dated table applies. This 2025 flag remains ignored in 2026.
  -- https://www.socialsecurity.be/employer/instructions/dmfa/fr/2025-3/instructions/deductions/workers_reductions/workbonus.html
  -- SHA256 df862a492baa35477498f5015927e4feaa04c5be680f3f3af371fc8f8f2c2ea6.
  -- L29June1981art38§2/ONSS2025/3: S and H/U are wage-service facts;
  -- a separate pension, rent or notice occupation does not change them.
  -- The single-worker dated employer confirmation carries the same stated
  -- half-time, twelve equal-month ordinary employment facts.
  let halfTimeAll := c.year == 2025 && !oneThird &&
    ((c.bool? "beStructuralQ32025HalfTimeAllWorkersConfirmed").getD false ||
     (ads.length == 1 &&
      (c.bool? "beStructural2025DatedHalfTimeSingleConfirmed").getD false)) &&
    ads.length > 0 && ads.length <= 2 &&
    ads.all (fun a => a.wages > 0)
  -- ONSS 2025/3 bonus à l'emploi: «> 3.271,48 | 0,00» and ordinary
  -- category-1 personal rate «13,07 %». This flag certifies a single
  -- ordinary full-time Q3 occupation only, equal pay in July-September,
  -- and the dated Q3 bonus table (zero above its reference ceiling).
  -- Notice pay is a
  -- separate time-based occupation under RD 16.05.2003 art. 2.
  -- https://www.socialsecurity.be/employer/instructions/dmfa/fr/2025-3/instructions/deductions/workers_reductions/workbonus.html
  -- Held official copy SHA256 df862a492baa35477498f5015927e4feaa04c5be680f3f3af371fc8f8f2c2ea6.
  let q3Only := c.year == 2025 &&
    ((c.bool? "bePayroll2025Q3OnlyFullTimeConfirmed").getD false ||
     (c.bool? "bePayroll2025Q3OnlyFullTimeNoticeConfirmed").getD false) &&
    ads.length == 1 &&
    -- Loi 29.06.1981 art. 38 §2: «travailleurs ... redevables d'une
    -- cotisation personnelle de 13,07 %» on ordinary employment wages;
    -- a separate pension or private capital gain does not remove that wage.
    ads.all (fun a => a.wages > 0 && a.selfEmployment == 0)
  -- ONSS 2025/1-4 category1 S0 never exceeds EUR11,233.89/Q; ONSS
  -- 2025/4 bonus table says «> 3.271,48 0,00». A certified full-time
  -- monthly reference above both ceilings has neither low-wage relief.
  -- The separately entered reference is the ordinary hourly-pay basis for
  -- one or two full-year part-time workers; self-employment is independent.
  -- Official Q4 work-bonus https://www.socialsecurity.be/employer/instructions/dmfa/fr/2025-4/instructions/deductions/workers_reductions/workbonus.html
  -- SHA256 1ae6364a49da920e5306163a0225d3f149c38ceed50a5872ede098d6c82b8814.
  let refMonthly : Nat := (c.raw.getObjValAs? Nat
    "bePayroll2025FullTimeReferenceMonthlyEuros").toOption.getD 0
  let refCents : Int := 100 * refMonthly
  let highReference := c.year == 2025 && !oneThird && !halfTimeAll &&
    -- ONSS2025/4: «> 3.271,48 0,00» for the employee work bonus;
    -- the certified single-worker profile uses the same full-time reference.
    ((ads.length == 2 &&
      (c.bool? "bePayroll2025PartTimeReferenceConfirmed").getD false) ||
     (ads.length == 1 &&
      (c.bool? "bePayroll2025SingleWorkerReferenceHoursConfirmed").getD false)) &&
    refCents > 327148 && 3 * refCents > 1123389 &&
    ads.all (fun a => a.wages > 0 && a.pension == 0 &&
      a.wages < 12 * (refMonthly : Int))
  -- CIR92 art7 §1, 2° a), arts13/518; official SPF Finances private letting
  -- guidance, captured 27.11.2026, income2025/AI2026 and income2026/AI2027:
  -- «Le montant imposable est calculé selon la formule : revenu cadastral
  -- indexé x 1,4»; «2,2446 (année de revenus 2025 ...)» and «2,3000
  -- (année de revenus 2026 ...)»; «revenu cadastral indexé ... arrondi à
  -- l'euro supérieur ou inférieur». Its EUR450 example gives EUR1414 in 2025.
  -- https://fin.belgium.be/fr/particuliers/habitation/louer-donner-location/revenus-locatifs/particulier
  -- SHA256 93ee7415bbf075bfad67f4874fe05e5a38b77eafb76331a82b6708f96e1187ee.
  -- The flag certifies sole full-year ownership of one Belgian built unfurnished
  -- dwelling let to a natural person for solely private use. The separate
  -- numeric input is that dwelling's unindexed cadastral income in whole euros;
  -- gross rentalIncome is not the tax base. Other property/use cases are outside.
  let rc : Nat := (c.raw.getObjValAs? Nat
    "bePrivateResidentialUnindexedCadastralEuros").toOption.getD 0
  -- CIR92 art. 126 §1: «le revenu imposable de chaque conjoint est fixé
  -- séparément». A joint-return rental amount needs its legal owner; the
  -- explicit index certifies separate-property ownership by that spouse.
  -- Official Fisconet art. 126, 15-07-2026 / published 29-07-2026:
  -- https://www.minfin.fgov.be/myminfin-rest/fisconetPlus/public/document/e473a9fa-2846-4d43-8ea1-c7353d91c376
  -- SHA256 3a33b99e439b0aebb7bdf968ea46a3893a972e346e965ca37a9059b19d4dc702.
  let privateLettingOwner : Nat := (c.raw.getObjValAs? Nat
    "bePrivateResidentialSeparatePropertyOwnerAdultIndex").toOption.getD 2
  let privateLettingJoint := joint? && ads.length == 2 && privateLettingOwner < 2
  let privateLetting := (c.year == 2025 || c.year == 2026) &&
    (ads.length == 1 || privateLettingJoint) &&
    (c.bool? "bePrivateResidentialLettingBelgiumConfirmed").getD false &&
    rc > 0 && c.rentalIncome > 0 && c.nChildren == 0 &&
    -- CIR 92 art. 7 §1, 2° a): «biens donnés en location à une personne
    -- physique qui ne les affecte ni totalement ni partiellement à l'exercice
    -- de son activité professionnelle»; a separate dividend does not alter
    -- the dwelling's cadastral-income basis. MB 25.02.2021 p.17194, art. 2.
    -- CIR 92 art. 7 §1, 2° a) taxes the built property's indexed
    -- cadastral income for a certified wholly private natural-person tenant;
    -- a separately assessed or exempt share gain is not a property condition.
    -- CIR92 art. 7 §1, 2° a) taxes the certified dwelling's indexed cadastral
    -- income, including when its owner also receives a pension.
    c.interest == 0 &&
    c.charitable == 0 && c.pensionContributions == 0 &&
    (if ads.length == 1 then
       ads.all (fun a => a.wages > 0 && a.selfEmployment == 0)
     else
       (ads.filter (fun a => a.wages > 0)).length == 1 &&
       ads.all (fun a => a.selfEmployment == 0 && a.pension == 0))
  -- CIR 92 art. 7 §1, 2° a): a separately certified amount is already
  -- the taxable net immovable income, not gross rent or cadastral income.
  -- Art. 147 al. 1, 2° then prorates pension relief against total net income.
  -- Official art. 147: https://www.minfin.fgov.be/myminfin-rest/fisconetPlus/public/document/3be0dbf1-e10f-479b-a336-078292dcbc0e
  -- SHA256 a6ab64292cde72b4f93b357159dc768fa5e1fdc7b0de6adc8996a73ee44ba9d0.
  -- The flag certifies one resident adult, one Belgian property and a separately
  -- assessed taxable net immovable amount supplied in rentalIncome.
  let assessedImmovable := (c.year == 2025 || c.year == 2026) &&
    (c.bool? "beAssessedBelgianImmovableNetIncomeConfirmed").getD false &&
    ads.length == 1 && c.rentalIncome > 0 && c.nChildren == 0 &&
    c.interest == 0 && c.dividends == 0 && c.capitalGains == 0 &&
    c.charitable == 0 && c.pensionContributions == 0 &&
    -- CIR92 art. 7 §1, 2° a): the confirmed immovable income remains taxable
    -- when CIR92 art. 36 §2 company-car benefit also supplies wage income.
    ads.all (fun a => a.pension > 0 && a.selfEmployment == 0)
  let rcCoef : Int := if c.year == 2025 then 22446 else 23000
  let propertyTaxableCents : Int := if privateLetting then
      140 * divR .halfUp ((rc : Int) * rcCoef) 10000
    else if assessedImmovable then cents c.rentalIncome else 0
  -- Exact declared hours for ordinary full-year nonmanual employment;
  -- ONSS 2025/3 «S = (W/H) x U», «P = (H/U) x R». No hours are inferred
  -- from cash wages, pensions or business income. The pair flag certifies
  -- adult 1 at 45% and adult 2 at 60%, each with equal monthly wages.
  -- ONSS 2025/3: «S = (W/H) x U», «P = (H/U) x R» for
  -- certified one-third service over twelve equal-pay months; the employer
  -- path uses RD 16 May 2003 arts. 2-3 on the same declared hours.
  -- https://www.socialsecurity.be/employer/instructions/dmfa/fr/2025-3/instructions/deductions/workers_reductions/workbonus.html
  -- Held SHA256 df862a492baa35477498f5015927e4feaa04c5be680f3f3af371fc8f8f2c2ea6.
  let oneThirdService := c.year == 2025 && !q3Only &&
    (c.bool? "bePayrollServiceOneThirdConfirmed").getD false &&
    ads.length > 0 && ads.length <= 2 &&
    (ads.filter (fun a => a.wages > 0)).length == 1 &&
    ads.all (fun a => a.selfEmployment == 0 && a.pension == 0)
  let singleThreeFifths := c.year == 2025 && !q3Only &&
    (c.bool? "bePayrollServiceSingleThreeFifthsConfirmed").getD false &&
    ads.length == 1 &&
    -- L29June1981 art.23: «sur base de la rémunération du travailleur»;
    -- ONSS work bonus S=(W/H)xU,P=(H/U)xR: separate business is not wage service.
    ads.all (fun a => a.wages > 0 && a.pension == 0)
  let pairNineTwentyThreeFifths := c.year == 2025 && !q3Only &&
    (c.bool? "bePayrollServicePairNineTwentiethsThreeFifthsConfirmed").getD false &&
    ads.length == 2 &&
    ads.all (fun a => a.wages > 0 && a.selfEmployment == 0 && a.pension == 0)
  -- ONSS 2025/3: «S = (W/H) x U» and «P = (H/U) x R» for
  -- certified 38% and 50% service in twelve equal-pay months.
  -- https://www.socialsecurity.be/employer/instructions/dmfa/fr/2025-3/instructions/deductions/workers_reductions/workbonus.html
  -- Held SHA256 df862a492baa35477498f5015927e4feaa04c5be680f3f3af371fc8f8f2c2ea6.
  let pairThirtyEightHalf := c.year == 2025 && !q3Only &&
    (c.bool? "bePayrollServicePairNineteenFiftiethsHalfConfirmed").getD false &&
    ads.length == 2 &&
    -- Loi 29 June 1981 art. 23 «sur base de la rémunération du travailleur»:
    -- a separate business result does not change certified wage service.
    ads.all (fun a => a.wages > 0 && a.pension == 0)
  -- RD 16.05.2003 art. 2(2°)(i): a certified five-sixths occupation
  -- has full-time reference S = W/(5/6); ONSS 2025/3 work-bonus service
  -- fraction P = (H/U) x R, with each year's dated monthly tables.
  let pairFiveSixths := c.year == 2025 &&
    (c.bool? "bePayrollServicePairFiveSixthsConfirmed").getD false &&
    ads.length == 2 &&
    ads.all (fun a => a.wages > 0 && a.selfEmployment == 0 && a.pension == 0)
  -- social security and professional income per adult
  let per := ads.zipIdx.map fun (a, i) =>
    let w := cents a.wages
    let (onss, ba0, bb0) := if q3Only then
        let month := hu w 3
        let (a, b) := (P.wbMonths.getD 6 (P.wbMonths.headD (WbSpec.ab wbJan))).month month
        (3 * pctBp onssBp month, 3 * a, 3 * b)
      else if oneThirdService then onssYearDeclaredService w P 1 3
      else if pairFiveSixths then onssYearDeclaredService w P 5 6
      else if singleThreeFifths then onssYearDeclaredService w P 3 5
      else if pairNineTwentyThreeFifths then
        (if i == 0 then onssYearDeclaredService w P 9 20
         else onssYearDeclaredService w P 3 5)
      else if pairThirtyEightHalf then
        (if i == 0 then onssYearDeclaredService w P 19 50
         else onssYearDeclaredService w P 1 2)
      else if halfTimeAll then onssYearHalfTime w P
      else onssYear w P
    let ba := if oneThird || highReference then 0 else ba0
    let bb := if oneThird || highReference then 0 else bb0
    let ssc := onss - ba - bb
    let profW := afterForfait (w - ssc) P
    -- CIR 92 art. 51: «les frais professionnels ... sont fixés forfaitairement» for
    -- profits only before expenses. A certified net taxable business profit has
    -- already accounted for those expenses and must not receive a second forfait.
    -- Official Fisconet, effective income 2025 and held 2026 version:
    -- https://www.minfin.fgov.be/myminfin-rest/fisconetPlus/public/document/c6b4bc10-5577-4d43-8db3-a7b500c0c478
    -- SHA256 53dd891c822c911c324cb9919bc05c69da92dc1dabcfc0568ce39608e0c3fe31.
    let profS := if (c.bool? "selfEmploymentNetTaxableConfirmed").getD false then
      cents a.selfEmployment else afterForfait (cents a.selfEmployment) P
    (w, onss, ba, bb, ssc, profW + profS + cents a.pension)
  let profs := per.map fun (_, _, _, _, _, p) => p
  let profs := if (privateLetting && ads.length == 1) || assessedImmovable then
      profs.map (fun p => p + propertyTaxableCents) else profs
  let nK := c.nChildren
  let u3 := c.childrenUnder 3
  -- income tax position
  let pos0 : Position :=
    if joint? then
      if privateLettingJoint && privateLetting then
        -- CIR92 arts. 87-88 determine the quotient on professional income;
        -- art. 7 §1, 2° a) and art. 126 §1 then add the sole owner's
        -- cadastral income to that spouse's separate taxable amount.
        let professional := joint (profs.getD 0 0) (profs.getD 1 0) nK u3 P
        let t0 := professional.taxable.getD 0 0 +
          (if privateLettingOwner == 0 then propertyTaxableCents else 0)
        let t1 := professional.taxable.getD 1 0 +
          (if privateLettingOwner == 1 then propertyTaxableCents else 0)
        jointPosition t0 t1 nK u3 professional.quotient 0 P
      else joint (profs.getD 0 0) (profs.getD 1 0) nK u3 P
    else match profs with
      | [p] => single p p nK u3 true P
      | [p1, p2] =>
        -- separately taxed adults: the children are declared by the one who runs the household; both readings
        let a := single p1 p1 nK u3 true P
        let b := single p2 p2 nK u3 false P
        let a' := single p1 p1 nK u3 false P
        let b' := single p2 p2 nK u3 true P
        let s1 := combine a b [p1, p2] 0
        let s2 := combine a' b' [p1, p2] 1
        if s2.impotEtat - s2.childCredit < s1.impotEtat - s1.childCredit then s2 else s1
      | _ => single 0 0 0 0 false
  let etat := pos0.impotEtat
  -- CIR 92 art. 147, al. 1, 1°: «lorsque le revenu net se compose exclusivement de pensions»;
  -- art. 152 grants the full base reduction below the indexed 14,900-euro income limit.
  -- AI 2026 (income 2025), Fisconet indexation notice dated 21-01-2025:
  -- «réduction de base ... 2.219,27», income limit 28,780; https://www.minfin.fgov.be/myminfin-rest/fisconetPlus/public/document/934106e5-36bd-4f61-8928-ba9ca100727f
  -- SHA256 c5caa8451f55a5787817763e5e3558ff2d065687c2fc0cad96efdb958ebd3aee.
  -- AI 2027 (income 2026), notice dated 03-08-2026:
  -- «réduction de base ... 2.182,06», income limit 29,490; https://www.minfin.fgov.be/myminfin-rest/fisconetPlus/public/document/042cb526-403e-4f40-9a45-dbccd0a12583
  -- SHA256 68e22103701c037932ade0dd9b72b0d82cc704585a3dcfe3d46166b28f1c8b23.
  -- Art. 151/1: «Lorsque le revenu imposable est compris entre 10.160 euros ... et
  -- 14.900 euros ... ces réductions ne sont accordées qu'à concurrence d'une quotité».
  -- AI 2026 index notice: «réduction additionnelle ... 457,23», limits 19,630 and 28,780.
  -- AI 2027 index notice: «réduction additionnelle ... 467,87», limits 20,110 and 29,490.
  -- Fisconet art. 151/1: https://www.minfin.fgov.be/myminfin-rest/fisconetPlus/public/document/4d270bea-032f-4f4d-b429-96b999442eeb
  -- SHA256 1ffe890aa10d6bbff51fcdef51f03774128f527a68f4eaa5f5f4bff833b7f868.
  -- 2025: art. 152 «un tiers» above base-limit EUR28,780, phased to EUR57,560 (AI2026 notice).
  -- 2026: art. 151/2, effective AI2027, «un tiers multiplié par le rapport» above
  -- EUR60,260, reaching zero at EUR72,310; the first taper is EUR29,490 to EUR58,980.
  -- https://www.minfin.fgov.be/myminfin-rest/fisconetPlus/public/document/407a9861-ffed-42f4-b899-1354e076e60a
  -- SHA256 ea0302965200918f5ef8ea9bda023b14e8baa5375f0977c41c53545dbe8003e0.
  -- Art. 152 historical text: https://www.minfin.fgov.be/myminfin-rest/fisconetPlus/public/document/2cfa6e36-ea9b-4538-9907-d6e0cbb3126c
  -- SHA256 928021b8dd1118db8eda1c167544f06f087dc54d83cd8043a82b5273c82c6727.
  -- Single pure-pension returns use all statutory income bands. Two pension-only spouses
  -- without transfers use per-taxpayer limits and caps below (CIR92 arts. 150 and 153).
  let pensionBase := if c.year == 2025 then 221927 else if c.year == 2026 then 218206 else 0
  let pensionAddition := if c.year == 2025 then 45723 else if c.year == 2026 then 46787 else 0
  let pensionAdditionFullLimit := if c.year == 2025 then 1963000 else if c.year == 2026 then 2011000 else 0
  let pensionFullBaseLimit := if c.year == 2025 then 2878000 else if c.year == 2026 then 2949000 else 0
  -- LSF 16.01.1989 art. 5/2 § 2, 4° a): «la réduction pour pensions et revenus de remplacement»
  -- applies to the progressive principal; § 2, 5° and 7° keep separately taxed interest outside it.
  -- Official Fisconet historical text, modified 07-10-2019, effective from AI 2015:
  -- https://www.minfin.fgov.be/myminfin-rest/fisconetPlus/public/document/c779f105-9c83-4fab-90e6-8d75053e6489
  -- SHA256 be6b125d65055b335eeca05e7714e6c08fcf3de83e2f6cc68f899efb4b9e8277.
  let purePension := (ads.length == 1 || joint?) &&
    (ads.filter (fun a => a.pension > 0)).length == 1 &&
    -- CIR92 art. 147 al. 1, 1° (income 2025/2026): «lorsque le revenu net
    -- se compose exclusivement de pensions». Dependent children do not
    -- remove a single taxpayer's pension reduction. Art. 153 caps it at
    -- the tax after arts. 130-145, including dependent-child allowances.
    -- Fisconet art147 historical versions AI2023 and AI2027, updated 06-08-2026:
    -- https://www.minfin.fgov.be/myminfin-rest/fisconetPlus/public/document/3be0dbf1-e10f-479b-a336-078292dcbc0e
    -- SHA256 a6ab64292cde72b4f93b357159dc768fa5e1fdc7b0de6adc8996a73ee44ba9d0.
    -- Art153 (L08.05.2014, MB28.05.2014), updated 03-08-2023:
    -- https://www.minfin.fgov.be/myminfin-rest/fisconetPlus/public/document/b067344a-71f6-4619-83b6-2a1a148d4003
    -- SHA256 45bf4955432e01659d46e74b7299272d0805876bf28e668219bd3ad157b07860.
    ads.all (fun a => a.wages == 0 && a.selfEmployment == 0) &&
    (ads.length == 1 || nK == 0) &&
    c.dividends == 0 &&
    -- CIR 92 art. 90, al. 1, 1° and 9° (income 2025): «à l'exclusion des opérations de
    -- gestion normale d'un patrimoine privé». This model's 2025 capitalGains field denotes
    -- privately held shares under normal management (see unsupported note below).
    -- Official Fisconet historical text, 2022 version applicable through 2025:
    -- https://www.minfin.fgov.be/myminfin-rest/fisconetPlus/public/document/bf107ac0-e566-46c7-895b-6ac629f8ad7d
    -- SHA256 eecd39d2f9382de07cabd03f7f02919049bc3895f91682164cc6318490083c13.
    (c.capitalGains == 0 || c.year == 2025) &&
    c.rentalIncome == 0 && c.charitable == 0 && c.pensionContributions == 0
  -- CIR 92 art. 147, al. 1, 2° b): «à l'exclusion ... des revenus d'activités»
  -- where a legal pension is received at legal retirement age below the indexed 10,160-euro amount.
  -- AI 2026 notice «19.630»; AI 2027 notice «20.110». The household input flag
  -- pensionLegalAtRetirementAge certifies both legal-pension status and age; other
  -- mixed-income ratios beyond the explicit profiles below are not modelled.
  -- Official Fisconet art. 147: https://www.minfin.fgov.be/myminfin-rest/fisconetPlus/public/document/3be0dbf1-e10f-479b-a336-078292dcbc0e
  -- SHA256 a6ab64292cde72b4f93b357159dc768fa5e1fdc7b0de6adc8996a73ee44ba9d0.
  let mixedLegalPension := ads.length == 1 && pensionBase > 0 &&
    (c.bool? "pensionLegalAtRetirementAge").getD false &&
    ads.any (fun a => a.wages > 0 && a.pension > 0 && a.selfEmployment == 0 &&
      cents a.pension <= pensionAdditionFullLimit) && nK == 0 &&
    c.dividends == 0 && c.capitalGains == 0 && c.rentalIncome == 0 &&
    c.charitable == 0 && c.pensionContributions == 0
  -- CIR 92 art. 147, al. 1, 2° c): «d'une partie des revenus d'activités» where a
  -- legal pension at legal retirement age exceeds indexed EUR19,630 (2025) / EUR20,110
  -- (2026) but does not exceed EUR28,780 / EUR29,490. Its final paragraph excludes
  -- the activity-income share (upper pension limit - pension) / (upper - lower).
  -- Official Fisconet historical text and SHA256 are cited above; year-specific
  -- indexed limits come from the AI2026/AI2027 notices cited with the constants.
  let mixedPartialLegalPension := ads.length == 1 && pensionBase > 0 &&
    (c.bool? "pensionLegalAtRetirementAge").getD false &&
    ads.any (fun a => a.pension > 0 &&
      cents a.pension > pensionAdditionFullLimit && cents a.pension <= pensionFullBaseLimit &&
      ((a.wages > 0 && a.selfEmployment == 0) ||
       (a.wages == 0 && a.selfEmployment > 0 &&
        (c.bool? "selfEmploymentNetTaxableConfirmed").getD false))) && nK == 0 &&
    c.dividends == 0 && c.capitalGains == 0 && c.rentalIncome == 0 &&
    c.charitable == 0 && c.pensionContributions == 0
  let pensionTaxable := sumInts pos0.taxable
  let pensionAmountCents := sumInts (ads.map (fun a => cents a.pension))
  let pensionSingleCovered := purePension && ads.length == 1 && pensionBase > 0
  -- CIR 92 art. 147 al. 1, 2°: «une quotité des montants visés au 1°,
  -- proportionnelle au rapport ... montant net des pensions ... revenu net».
  -- An already assessed immovable amount enters that denominator.
  -- CIR92 art. 147 al. 1, 2°: «proportionnelle au rapport ... montant
  -- net des pensions ... revenu net». CIR92 art. 36 §2 taxable company-car
  -- remuneration does not remove the pension share of that reduction.
  -- This narrow profile covers one pension recipient with a taxable car,
  -- ordinary wage income (including the car's PIT comparison input), and
  -- either no rent or a confirmed already-assessed immovable net amount.
  let mixedPensionCar := ads.length == 1 && pensionBase > 0 &&
    (TaxKernel.K.«adults».arr c.raw).toList.any (fun j =>
      TaxKernel.K.«companyCarListPrice».int j > 0) &&
    ads.any (fun a => a.pension > 0 && a.wages > 0 && a.selfEmployment == 0) &&
    nK == 0 && c.interest == 0 && c.dividends == 0 && c.capitalGains == 0 &&
    c.charitable == 0 && c.pensionContributions == 0 &&
    (c.rentalIncome == 0 || assessedImmovable)
  let mixedAssessedImmovable := (assessedImmovable || mixedPensionCar) && pensionBase > 0
  let pensionArt147Zero := purePension && pensionBase > 0 &&
    pensionTaxable <= pensionFullBaseLimit && etat <= pensionBase
  let pensionAdditionAt := fun (income : Int) =>
    if income <= pensionAdditionFullLimit then pensionAddition else
      hu (pensionAddition * pos (pensionFullBaseLimit - income))
        (pensionFullBaseLimit - pensionAdditionFullLimit)
  let baseTaperUpper := if c.year == 2025 then 5756000 else 5898000
  let pensionBaseAt := fun (income : Int) =>
    if income <= pensionFullBaseLimit then pensionBase
    else if income < baseTaperUpper then
      hu (pensionBase * (baseTaperUpper - pensionFullBaseLimit +
        2 * (baseTaperUpper - income))) (3 * (baseTaperUpper - pensionFullBaseLimit))
    else if c.year == 2025 || income <= 6026000 then hu pensionBase 3
    else if income < 7231000 then
      hu (pensionBase * (7231000 - income)) (3 * (7231000 - 6026000))
    else 0
  let additionAtIncome := pensionAdditionAt pensionTaxable
  let baseAtIncome := pensionBaseAt pensionTaxable
  -- CIR92 art. 150 (AI2010 onward, both income years 2025/2026):
  -- «les réductions et les limites ... sont calculées par contribuable».
  -- Official Fisconet, L22.12.2009 / MB31.12.2009; held version 03-08-2023:
  -- https://www.minfin.fgov.be/myminfin-rest/fisconetPlus/public/document/71abf6e3-b13a-47eb-a46e-fc0f015789d0
  -- SHA256 258fae20db1f9dab1bebcabf86770cff91dd8a0f2091b79c419dc03bb7ff06ad.
  -- Scope: two pension-only spouses, no quotient or exempt-sum transfer,
  -- no children, other income or deductions. Indexed amounts are cited above.
  -- CIR92 art. 150: reductions per taxpayer; unmarried pensioners are assessed separately (art. 126)
  let pensionPairCovered := ads.length == 2 && pensionBase > 0 &&
    pos0.quotient == 0 && nK == 0 &&
    ads.all (fun a => a.pension > 0 && cents a.pension >= P.exemptBase &&
      a.wages == 0 && a.selfEmployment == 0) &&
    c.interest == 0 && c.dividends == 0 && c.capitalGains == 0 &&
    c.rentalIncome == 0 && c.charitable == 0 && c.pensionContributions == 0
  -- CIR92 art. 153 (AI2015 onward): «ne peut excéder la quotité de l'impôt
  -- ... afférente aux revenus à raison desquels elle est accordée».
  -- Official Fisconet, L08.05.2014 / MB28.05.2014; held version 03-08-2023:
  -- https://www.minfin.fgov.be/myminfin-rest/fisconetPlus/public/document/b067344a-71f6-4619-83b6-2a1a148d4003
  -- SHA256 45bf4955432e01659d46e74b7299272d0805876bf28e668219bd3ad157b07860.
  let pensionPairRelief := sumInts (pos0.taxable.map fun income =>
    min (single income income 0 0 false P).impotEtat
      (pensionBaseAt income + pensionAdditionAt income))
  let pensionRelief := if pensionPairCovered then min etat pensionPairRelief
    else if pensionSingleCovered || mixedLegalPension then
      min etat (baseAtIncome + additionAtIncome)
    else if mixedAssessedImmovable then
      min etat (hu ((baseAtIncome + additionAtIncome) * pensionAmountCents)
        pensionTaxable)
    else if mixedPartialLegalPension then
      let activity := pos (pensionTaxable - pensionAmountCents)
      let excluded := hu (activity * (pensionFullBaseLimit - pensionAmountCents))
        (pensionFullBaseLimit - pensionAdditionFullLimit)
      min etat (hu ((baseAtIncome + additionAtIncome) * pensionAmountCents)
        (pensionTaxable - excluded))
    else if pensionArt147Zero then etat else 0
  let pensionArt147Covered := pensionPairCovered || pensionSingleCovered || mixedLegalPension ||
    mixedAssessedImmovable || mixedPartialLegalPension || pensionArt147Zero
  let red := reduit (etat - pensionRelief)
  let reg := regionalTax red
  -- separately taxed movable income (art. 171): dividends above the art. 21, 14° exemption per taxpayer, interest
  let nTaxpayers : Int := if ads.length = 2 then 2 else 1
  let divTaxable := pos (cents c.dividends - P.dividendExempt * nTaxpayers)
  let movable := pctBp movableRate (divTaxable + cents c.interest)
  -- federal credits
  let wbf := sumInts (per.map fun (_, _, ba, bb, _, _) => fiscalWorkBonus ba bb P)
  -- CIR 92 art. 304 § 2, resident: «289ter et 289ter/1 ... le surplus est restitué».
  let federal := pos (red + movable) - wbf - pos0.childCredit
  -- municipal tax (art. 466): on the "impôt total" (federal + regional), less the tax on movable income (al. 2)
  let commune := pctBp communeBp (red + reg)
  -- CSSS (loi 30.03.1994 art. 108): household income = Σ taxable income, joint or individual scale
  let hhIncome := sumInts pos0.taxable
  let hasWage := per.any fun (w, _, _, _, _, _) => w > 0
  -- L30March1994art107(2), current provision effective2022: «sous déduction du montant des pensions,
  -- rentes et allocations en tenant lieu, visées aux articles34 et228,§2,7°bis».
  -- The ordinary pension field remains PIT income; it is excluded only from the CSSS base.
  -- Article 107, 2°: «sous déduction du montant des pensions, rentes et allocations en tenant lieu»;
  -- the exclusion also applies in supported income years 2022-2024. Other art. 107 conditions remain as modelled.
  -- Official Justel consolidation updated 30-12-2025: https://www.ejustice.just.fgov.be/eli/loi/1994/03/30/1994021117/justel
  -- SHA256 57a0192abce2d81ff3564dfbbfaa59825ad5212e2be6bdebbdccc7ad617a32d7;
  -- original and conditions: owners/BE/CSSS_PENSION_SOURCES.json.
  let csssBases := if 2022 <= c.year && c.year <= 2026 then
      (pos0.taxable.zip ads).map fun (t,a) => t - cents a.pension
    else pos0.taxable
  let csss := if !hasWage then 0
    else if joint? then csssJoint (sumInts csssBases)
    else sumInts ((csssBases.zip per).map fun (t, (w, _, _, _, _, _)) => if w > 0 then csssIndividual t else 0)
  let onssTot := sumInts (per.map fun (_, _, _, _, ssc, _) => ssc)
  -- family allowances (Ordonnance du 25 avril 2019 réglant l'octroi des prestations familiales,
  -- Commission communautaire commune de Bruxelles-Capitale, art. 3, 7°, consolidated Justel 20-02-2026,
  -- SHA256 e472da4f2edffa95e273f6c4621da47d1aaa4e3f357ffd5249b8c43fe6ece5a8): «revenus annuels du ménage :
  -- les revenus imposables, liés à l'activité professionnelle exercée, ainsi que les revenus de remplacement
  -- imposables, avant déduction de toute charge professionnelle ... les revenus professionnels d'un travailleur
  -- indépendant sont ceux visés à l'article 11, § 2, de l'arrêté royal n° 38 du 27 juillet 1967 ... multipliés
  -- par une fraction égale à 100/80»
  let mono := ads.length = 1 || (c.isCouple && !c.married && !cohab)
  let famIncome := sumInts ((per.zip ads).map fun ((w, _, _, _, ssc, _), a) =>
    pos (w - ssc) + hu (pos (afterForfait (cents a.selfEmployment) P) * 100) 80 + pos (cents a.pension))
  let (fam, oldReg) := famiris famIncome (c.children.map (·.age)) mono o.frozenAge P
  let unsupported : List String :=
    (if assessedImmovable then ["CIR92 arts7 §1(2°a),147 al.1(2°): confirmed taxable net immovable income included; proportional pension relief"]
     else if privateLetting then ["CIR92 art7 §1(2°a), SPF private residential letting: gross rent excluded from PIT base; indexed unindexed-cadastral income times 1.4 included for the confirmed one-property profile"]
     else if c.rentalIncome ≠ 0 then ["rentalIncome (taxed on indexed cadastral income, art. 7-13: not modelled)"] else []) ++
    (if ads.any (·.pension > 0) && !pensionArt147Covered then ["pension: art. 147 reduction outside the covered pure-pension profile not modelled"] else []) ++
    (if ads.any (·.selfEmployment > 0) then ["self-employed social contributions (INASTI) not modelled"] else []) ++
    (if c.charitable ≠ 0 || c.pensionContributions ≠ 0 then ["federal tax reductions (gifts art. 145/33, pension savings art. 145/16) not modelled"] else []) ++
    (if c.capitalGains ≠ 0 then ["capitalGains: shares held privately, normal management (art. 90, 1°): 0 in 2025"] else []) ++
    (if supportedYear c.year then [] else
      ["income year " ++ toString c.year ++ " not implemented: computed with the parameters of income year " ++ toString P.year]) ++
    (if o.euromod then ["--euromod (EUROMOD J2.0+ convention, not statute): municipal surcharge at EUROMOD's average for Brussels (EUROMOD Country Report Belgium 2022-2025, 2.7.5.1.1 Table 2.68: 6.3 % 2022, 6.2 % 2023-2025) instead of the City of Brussels' rate; ONSS work-bonus table and Famiris barème of 30 June for all twelve months (EUROMOD reference date, Nowcasting prices note Feb 2025, 1.3-1.4)"] else []) ++
    (if c.year = 2022 && o.communeBp.isNone && !o.oecd && !o.euromod then
      ["income year 2022 (AI 2023): City of Brussels municipal rate 6 % carried back from the AI 2024 list (AI 2023 list not reachable)"] else []) ++
    (if o.eurostat then ["--eurostat (Eurostat earn_net ESMS 3.4): ONSS work-bonus table of January for all twelve months; family allowances: the Brussels and transitional amounts are the same for every age 6-11, so the most-generous-within-6-11 rule changes nothing"] else []) ++
    (if c.year = 2022 then
      ["income year 2022: the January-February Famiris barème deducts the art. 35 amount for children born before 01/01/2020 (later barèmes: 01/12/2019); one cut-off used"] else [])
  Out.make c "BE" "EUR" (euros federal) (surtaxes := [("regionalBrussels", euros reg)])
    (localIncomeTax := euros commune) (employeeSocial := euros (onssTot + csss)) (benefits := euros fam)
    (detail := [Out.d "taxableIncome" (euros hhIncome), Out.d "taxableIncomeCents" hhIncome,
      Out.d "taxBeforeCredits" (euros pos0.basic), Out.d "basicTaxCents" pos0.basic,
      Out.d "exemptSumTaxCents" pos0.exemptTax, Out.d "impotEtatCents" etat, Out.d "impotEtatReduitCents" red,
      Out.d "regionalCents" reg, Out.d "municipalCents" commune, Out.d "movableTaxCents" movable,
      Out.d "fiscalWorkBonusCents" wbf, Out.d "childCreditCents" pos0.childCredit,
      Out.d "quotientCents" pos0.quotient, Out.d "childrenToAdult" pos0.childrenTo,
      Out.d "onssCents" (sumInts (per.map fun (_, o, _, _, _, _) => o)),
      Out.d "workBonusACents" (sumInts (per.map fun (_, _, a, _, _, _) => a)),
      Out.d "workBonusBCents" (sumInts (per.map fun (_, _, _, b, _, _) => b)),
      Out.d "csssCents" csss, Out.d "familyAllowanceCents" fam, Out.dBool "famirisTransitional" oldReg,
      Out.d "federalCents" federal, Out.d "communeBp" communeBp,
      Out.dStr "note" (if P.year = 2025 then "Income year 2025, exercice d'imposition 2026; resident of the City of Brussels"
        else "Income year " ++ toString P.year ++ ", exercice d'imposition " ++ toString (P.year + 1) ++
          "; resident of the City of Brussels")])
    (unsupported := unsupported)

def out (c : HouseholdLine) : Out := compute {} c

def country : Country :=
  { code := "BE", name := "Belgium (federal + Brussels-Capital Region + City of Brussels), income year 2025 (AI 2026)",
    currency := "EUR", year := "2025", compute := out, computeWith := fun args c => compute (parseOpts args) c }

end BETax
