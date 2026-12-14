import ChGlobal.Y2026.Pit.Assess

-- Copied from the vendored 1.x `ChTax/Basic.lean` by y2026/tools/pit_copy.py (namespace ChTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Switzerland (federal + canton and City of Zürich), 2025: the household in, the contract out

Layers (family decision for CH, see PROGRESS.md): `incomeTax` = direct federal tax (DBG); `localIncomeTax` =
Zürich Staatssteuer (einfache Staatssteuer × 98 %) + City of Zürich Gemeindesteuer (× 119 %) + Personalsteuer
(24 per adult) [+ Kirchensteuer × 10 % with `--church reformed|catholic`]. `--canton-only` is the literal
CONTRACT38 reading (canton only: no Gemeindesteuer, no Personalsteuer). Employee social contributions: AHV/IV/EO and
ALV (+ NBU with `--nbu BP`); the occupational pension (BVG) is deducted for tax but not counted in
`employeeSocial` (as the OECD does). Benefits: family allowances (FamZG, EG FamZG ZH).

Options: `--oecd` (OECD Taxing Wages conventions: BVG 7.83 % of the wage above 26 460, Berufskosten on the wage
before BVG, 268 per child and month, federal band sum), `--bandsum`, `--canton-only`, `--church reformed|catholic`,
`--nbu BP`, `--ins-literal`, `--estv` (ESTV calculator conventions: NBU 0.4 %, family allowances left out of
taxable income; BVG taken from the input fields `bvg1`/`bvg2`).
Extra input fields: `church` ("reformed"/"catholic"/"none"), `qualifying` (bool: dividends from a ≥ 10 %
participation), `bvg1`/`bvg2` (employee BVG contribution in francs, overriding the statutory minimum),
`buyIn1`/`buyIn2` (pension-fund buy-ins), `noFund1`/`noFund2` (no pension fund: Säule 3a cap 20 % / 36 288),
`capitalWithdrawal` (pension capital paid out to adult 1 this year, DBG Art. 38 / StG ZH § 37).
-/

namespace ChTax26
open TaxKernel

structure Opts where
  oecd : Bool := false
  bandsum : Bool := false
  cantonOnly : Bool := false
  church : Option String := none
  nbuBp : Int := 0
  insLiteral : Bool := false
  /-- family allowances counted in taxable income (DBG Art. 17 Abs. 1); the ESTV calculator leaves them out -/
  allowInIncome : Bool := true
  deriving Repr, Inhabited

def parseOpts : List String → Opts → Opts
  | "--oecd" :: r, o => parseOpts r { o with oecd := true, bandsum := true }
  | "--bandsum" :: r, o => parseOpts r { o with bandsum := true }
  | "--canton-only" :: r, o => parseOpts r { o with cantonOnly := true }
  | "--church" :: c :: r, o => parseOpts r { o with church := some c }
  | "--nbu" :: b :: r, o => parseOpts r { o with nbuBp := (b.toInt?).getD 0 }
  | "--ins-literal" :: r, o => parseOpts r { o with insLiteral := true }
  | "--estv" :: r, o => parseOpts r { o with nbuBp := 40, allowInIncome := false }
  | _ :: r, o => parseOpts r o
  | [], o => o

/-! ## Employee social contributions -/

/-- AHV/IV/EO on wages (Rp): 5.3 %; after the reference age only above the 16 800 allowance. -/
def ahvWageRp (age : Nat) (wage : Int) : Int :=
  let base := if age ≥ referenceAge then pos (wage - ahvRetireeFree) else pos wage
  divR .halfUp (base * ahvEmployeeBp) 100

/-- AHVV Art. 21 sinkende Skala: the AHV rate (bp) for self-employed income `y` (rounded down to 100). -/
def ahvSelfRateBp (y : Int) : Int :=
  if y < 10100 then 435 else
  match (ahvSelfScale.reverse.find? fun (lo, _) => decide (lo ≤ y)) with
  | some (_, r) => r
  | none => 435

/-- Self-employed AHV/IV/EO (Rp): AHV by the scale, IV+EO scaled in the same proportion (IVG Art. 3 Abs. 1 / EOG:
"in gleicher Weise abgestuft"; the IVV/EOV tables round each rate, a convention here). -/
def ahvSelfRp (age : Nat) (selfInc : Int) : Int :=
  let y := (if age ≥ referenceAge then pos (selfInc - ahvRetireeFree) else pos selfInc) / 100 * 100
  if y ≤ 0 then 0 else
  let r := ahvSelfRateBp y
  let total := r + divR .halfUp (r * ivEoSelfBp) ahvSelfBp
  divR .halfUp (y * total) 100

/-- Employment days of adult `i` this year (household key `employmentDays` on the adult; 0 = whole year). -/
def employmentDaysOf (c : HouseholdLine) (i : Nat) : Nat :=
  let xs := (c.raw.getObjValD TaxKernel.K.«adults».name).getArr?.toOption.getD #[]
  TaxKernel.K.«employmentDays».nat ((xs[i]?).getD Lean.Json.null) 0

/-- Insured-earnings ceiling for an employment of `days` days (AVIG Art. 3 Abs. 4: "Bei einer Beschäftigungsdauer
von weniger als einem Jahr wird der jährliche Höchstbetrag des versicherten Verdienstes anteilsmässig angerechnet";
Merkblatt 2.08 Stand 1.1.2025: "148 200 Franken ÷ 360 Tage", "pro Monat 30 Tage"). `days = 0` or ≥ 360: whole year. -/
def alvCeilingDays (days : Nat) : Int :=
  if 0 < days && days < 360 then (uvgMaxInsured * days) / 360 else uvgMaxInsured

/-- ALV (Rp): 1.1 % up to 148 200; not after the reference age (AVIG Art. 2 Abs. 2 lit. c). -/
def alvRp (age : Nat) (wage : Int) (days : Nat := 0) : Int :=
  if age ≥ referenceAge then 0 else divR .halfUp (min (pos wage) (alvCeilingDays days) * alvEmployeeBp) 100

#guard alvRp 40 116200 255 == 115473
#guard alvRp 40 116200 == alvRp 40 116200 360

/-- NBU (Rp) at an insurer-specific rate `bp` (UVG Art. 91 Abs. 2), up to the insured maximum. -/
def nbuRp (bp : Int) (wage : Int) : Int := divR .halfUp (min (pos wage) uvgMaxInsured * bp) 100

/-- Statutory minimum BVG employee contribution (Rappen): half the age credit on the coordinated wage. -/
def bvgStatutoryRp (age : Nat) (wage : Int) (yr : Nat := 2025) : Int :=
  let F := fedFor yr
  if wage ≤ F.bvgEntry then 0 else
  let coord := max F.bvgCoordMin (min wage F.bvgCoordHi - F.bvgCoordLo)
  divR .halfUp (coord * bvgCreditBp age) 200

/-- OECD convention: 7.83 % of the wage above 26 460. -/
def bvgOecdRp (wage : Int) : Int := divR .halfUp (pos (wage - bvgCoordLo) * oecdBvgBp) 100

/-! ## Family allowances -/

/-- Annual allowance for one child (francs). -/
def famAllowance (oecd : Bool) (age : Nat) (yr : Nat := 2025) : Int :=
  let F := fedFor yr
  if oecd then (if age < 16 then 12 * kzOld else if age < 25 then 12 * azMonthly else 0)
  else if age < 12 then 12 * F.kzYoung else if age < 16 then 12 * F.kzOld else if age < 25 then 12 * F.az else 0

/-! ## The household -/

/-- Eigenmietwert (imputed rent of an owner-occupied home), 2026: DBG art. 21 (1) b and StG ZH § 21 (1) b tax it until the
abolition takes effect on 1 January 2029; DBG art. 32 (4) with SR 642.116 art. 5 (2): the flat maintenance deduction is
10 % of it for a building up to ten years old at the start of the period, 20 % for an older one (fedlex.admin.ch, read
3 Dec 2026). Household keys `chEigenmietwert` (the assessed imputed rent, CHF) and `chBuildingAgeYears` (default: over ten).
The net amount enters the income like rent. Not applied: Zürich's 20 % flat deduction for new buildings too (StG ZH § 30
(5)) and its hardship reduction (§ 21 (2) d). -/
def chEmwNet (c : HouseholdLine) : Int :=
  let emw := pos ((c.int? "chEigenmietwert").getD 0)
  if c.year != 2026 || emw == 0 then 0
  else emw - (if (c.int? "chBuildingAgeYears").getD 11 ≤ 10 then emw / 10 else emw / 5)

def personOf (o : Opts) (c : HouseholdLine) (i : Nat) (a : Adult) : Person :=
  let k := toString (i + 1)
  let ahv := ahvWageRp a.age a.wages + ahvSelfRp a.age a.selfEmployment
  let bvg := match c.int? ("bvg" ++ k) with
    | some v => 100 * v
    | none => if o.oecd then bvgOecdRp a.wages else bvgStatutoryRp a.age a.wages c.year
  { age := a.age, wage := a.wages, self := a.selfEmployment, pension := a.pension, ahvRp := ahv,
    -- NBU (non-occupational accident) employee premium: the insurer's rate in basis points, from --nbu / --estv or,
    -- for a global line, the household key chNbuBp (the ESTV calculator assumes 40); deducted with the other contributions.
    alvRp := alvRp a.age a.wages (employmentDaysOf c i), nbuRp := nbuRp (if o.nbuBp != 0 then o.nbuBp else (c.int? "chNbuBp").getD 0) a.wages, bvgRp := bvg,
    buyIn := (c.int? ("buyIn" ++ k)).getD 0 }

/-- Säule 3a cap of a person (BVV 3 Art. 7 Abs. 1). -/
def p3aCap (c : HouseholdLine) (i : Nat) (p : Person) : Int :=
  let earn := p.wage + p.self
  if earn ≤ 0 then 0 else
  let noFund := (c.bool? ("noFund" ++ toString (i + 1))).getD (p.bvgRp = 0 && p.buyIn = 0)
  let F := fedFor c.year
  if noFund then min F.p3aWithout (earn / 5) else F.p3aWith

/-- The household's `pensionContributions` go to Säule 3a, adult 1 first, each up to their cap. -/
def allocate3a (c : HouseholdLine) (ps : List Person) : List Person :=
  let rec go (i : Nat) (left : Int) : List Person → List Person
    | [] => []
    | p :: rest =>
      let x := min (pos left) (p3aCap c i p)
      { p with p3a := x } :: go (i + 1) (left - x) rest
  go 0 c.pensionContributions ps

structure Result where
  fedRp : Int
  fedBeforeRp : Int
  fedTaxable : Int
  zhTaxable : Int
  zhSimpleRp : Int
  cantonRp : Int
  cityRp : Int
  churchRp : Int
  personal : Int
  fedCapRp : Int := 0
  zhCapSimpleRp : Int := 0
  deriving Repr, Inhabited

def churchMult (s : Option String) : Option Multiplier :=
  match s with
  | some "reformed" => some zhChurchReformedMult
  | some "catholic" => some zhChurchCatholicMult
  | _ => none

/-- Assess one return. -/
def assess (o : Opts) (cv : Conv) (church : Option String) (r : Ret) : Result :=
  let fti := taxable cv (fedLayerY (fedFor r.yr)) r
  let before := fedBeforeCreditRp o.bandsum r fti
  let fed := fedFinalRp before r.kidCredits (fedFor r.yr).childCreditRp
  let zti := taxable cv (zhLayerY (fedFor r.yr)) r
  let simple := zhSimpleRp r zti
  let canton := multRp (fedFor r.yr).zhCanton simple
  let city := if o.cantonOnly then 0 else multRp (if r.yr == 2026 then zhCity2026 else zhCityMult) simple
  let ch := match churchMult church with | some m => multRp m simple | none => 0
  let pers := if o.cantonOnly then 0 else zhPersonalTax * r.persons.length
  { fedRp := fed, fedBeforeRp := before, fedTaxable := fti, zhTaxable := zti, zhSimpleRp := simple,
    cantonRp := canton, cityRp := city, churchRp := ch, personal := pers }

def rpToChf (x : Int) : Int := divR .halfUp x 100

/-- FamZG entitlement of a household: an earner at or above the minimum income (Art. 13 Abs. 3, no income test),
or else, as non-employed (Art. 19 Abs. 1bis), a taxable income of at most 45 360 (Art. 19 Abs. 2). -/
def famzgEntitled (yr : Nat) (earnings : List Int) (taxableIncome : Int) (nKids : Nat) : Bool :=
  let F := fedFor yr
  nKids > 0 && (earnings.any (fun e => decide (e ≥ F.famzgMinIncome)) || decide (taxableIncome ≤ F.famzgNonEarnerMax))

def out (o : Opts) (c : HouseholdLine) : Out :=
  let cv : Conv := { berufBeforeBvg := o.oecd, insLiteral := o.insLiteral }
  let ps0 := (c.adults.zipIdx).map fun (a, i) => personOf o c i a
  let ps := allocate3a c ps0
  let n := c.nChildren
  let earner := ps.any fun p => decide (p.wage + p.self ≥ (fedFor c.year).famzgMinIncome)
  let full := sumInts (c.children.map fun k => famAllowance o.oecd k.age c.year)
  let qual := (c.bool? "qualifying").getD false
  let church := match o.church with | some s => some s | none => c.str? "church"
  -- DBG25/33(1)(a); StGZH31(1)(a),2025/2026: interest is a general deduction.
  let privateInterest := pos ((c.int? "chPrivateDebtInterest").getD 0)
  let retsOf (allowTx : Int) : List Ret :=
    match ps with
    | [a, b] =>
      if c.married then
        [{ persons := [a, b], married := true, kidHalves := 2 * n, kidCredits := n, interest := c.interest,
           dividends := c.dividends, qualifying := qual, rental := c.rentalIncome + chEmwNet c, famAllow := allowTx,
           charitable := c.charitable, privateInterest := privateInterest, yr := c.year }]
      else
        -- concubinage: two returns; the higher earner supports the children (Elterntarif, 263 credits, the
        -- allowances); the child deductions are split in half (DBG Art. 35 Abs. 1 lit. a, StG ZH § 34)
        let aFirst := decide (a.wage + a.self + a.pension ≥ b.wage + b.self + b.pension)
        let mk (p : Person) (main : Bool) (inv : Int → Int) : Ret :=
          { persons := [p], married := false, parent := main && n > 0, kidHalves := n,
            kidCredits := if main then n else 0, interest := inv c.interest, dividends := inv c.dividends,
            qualifying := qual, rental := inv (c.rentalIncome + chEmwNet c), famAllow := if main then allowTx else 0,
            charitable := inv c.charitable, privateInterest := inv privateInterest, yr := c.year }
        [mk a aFirst half1, mk b (!aFirst) half2]
    | _ =>
      let p := ps.headD {}
      -- DBG Art. 33 Abs. 1 lit. g, Art. 35 Abs. 1 lit. c, Art. 36 Abs. 2; StG ZH § 31, § 35 Abs. 2: a household stated
      -- as married with one adult listed is still a couple in undivided marriage (married tariff and deductions).
      [{ persons := [p], married := c.married, parent := n > 0, kidHalves := 2 * n, kidCredits := n, interest := c.interest,
         dividends := c.dividends, qualifying := qual, rental := c.rentalIncome + chEmwNet c, famAllow := allowTx,
         charitable := c.charitable, privateInterest := privateInterest, yr := c.year }]
  -- FamZG Art. 19 Abs. 1bis-2: a household whose earners all stay below the minimum income counts as
  -- non-employed and gets the allowances only if its taxable income (here: federal, before the allowances)
  -- does not exceed 1.5 x the maximum full AHV old-age pension
  let allow := if famzgEntitled c.year (ps.map fun p => p.wage + p.self) (sumInts ((retsOf 0).map fun r => taxable cv (fedLayerY (fedFor r.yr)) r)) n then full else 0
  let allowTx := if o.allowInIncome then allow else 0
  let rets := retsOf allowTx
  let res := rets.map (assess o cv church)
  let s (f : Result → Int) := sumInts (res.map f)
  -- capital withdrawal (adult 1), separate annual tax
  let cap := (c.int? "capitalWithdrawal").getD 0
  -- 2026-11-30: DBG Art. 38 Abs. 2 ("zu einem Fünftel der Tarife nach Artikel 36 Absätze 1, 2 und 2bis erster
  -- Satz") and StG ZH § 37 Abs. 1 with § 35 Abs. 2 (Verheiratetentarif for a single person living with children): an
  -- unmarried adult 1 who supports the children (alone, or the higher earner of an unmarried pair, as the returns above)
  -- takes the married tariff on the capital benefit; from 2026
  let capParent : Bool := decide (c.year ≥ 2026) && !c.married && decide (n > 0) &&
    (match ps with | [a, b] => decide (a.wage + a.self + a.pension ≥ b.wage + b.self + b.pension) | _ => true)
  let capFedRp := fedCapitalRp (c.married || capParent) cap c.year
  let capSimple := zhCapitalSimpleRp (c.married || capParent) cap c.year
  let capLocalRp := multRp (fedFor c.year).zhCanton capSimple + (if o.cantonOnly then 0 else multRp (if c.year == 2026 then zhCity2026 else zhCityMult) capSimple)
    + (match churchMult church with | some m => multRp m capSimple | none => 0)
  let fedRp := s (·.fedRp) + capFedRp
  let localRp := s (·.cantonRp) + s (·.cityRp) + s (·.churchRp) + 100 * s (·.personal) + capLocalRp
  -- AHVG5/8; official2025notice1.2025section2/2026leaflet2.02section4:
  -- self-employed amounts are booked once by the 2300 family, outside employeeSocial.
  let social := rpToChf (sumInts (ps.map fun p => p.ahvRp + p.alvRp + p.nbuRp -
    (if (c.year == 2025 || c.year == 2026) && p.age >= 18 && p.age < 64
     then ahvSelfRp p.age p.self else 0)))
  let unsup := (if c.capitalGains ≠ 0 then ["capitalGains: private capital gains are tax-free (DBG Art. 16 Abs. 3)"] else [])
    ++ (if ps.any (fun p => decide (p.self > 0)) then
         ["self-employment: AHV contributions on the reported amount (no AHVV Art. 9 Abs. 4 grossing-up), IV/EO scale proportional"] else [])
    ++ (if !earner && n > 0 then ["family allowances as a non-employed household (FamZG Art. 19): no EL assumed; income test on federal taxable income"] else [])
    ++ (if yearSupported c.year then [] else [s!"tax year {c.year} not implemented: 2025 law applied"])
    -- Y2026 (builder 2)
    ++ (if c.year = 2026 then ["Steuerperiode 2026: DBG married tariff 2026 (Art. 36 Abs. 2 at switzerland-law HEAD), Elternabzug CHF263 confirmed for2026 by DBG Art.36 Abs.2bis (Fedlex versions1January/2September2026); recipient and maintenance conditions unchanged; City of Zürich Steuerfuss 119% confirmed for 2026 (GR 2025/391, council decision 11 December 2025, Ziffer 3); BVG monetary limits confirmed for2026 by BVG Arts.7-9 and AHV/IV-BSV-SECO publication (1January2026); pension-plan allocation and eligibility assumptions unchanged; Zürich monthly family allowance amounts confirmed for2026 by EG FamZG ZH §4 (current Nachtrag127) and FamZG Art.5 (2026); annual income limits confirmed by FamZG Arts.13(3),19(2) and BSV2026 figures; recipient, education and monthly eligibility remain unverified"] else [])
    ++ ["wealth tax not modelled", "Fahrkosten/Verpflegung (DBG Art. 26 lit. a/b) not claimed", "BVG risk premiums not included"]
  Out.make c "CH" "CHF" (rpToChf fedRp) (localIncomeTax := rpToChf localRp) (employeeSocial := social)
    (benefits := allow)
    (detail := [Out.d "fedTaxable" (s (·.fedTaxable)), Out.d "fedTaxBeforeChildCreditRp" (s (·.fedBeforeRp)),
      Out.d "fedTaxRp" fedRp, Out.d "zhTaxable" (s (·.zhTaxable)), Out.d "zhSimpleTaxRp" (s (·.zhSimpleRp)),
      Out.d "cantonTaxRp" (s (·.cantonRp)), Out.d "cityTaxRp" (s (·.cityRp)), Out.d "churchTaxRp" (s (·.churchRp)),
      Out.d "personalTax" (s (·.personal)), Out.d "capitalFedRp" capFedRp, Out.d "capitalLocalRp" capLocalRp,
      Out.d "bvgEmployee" (rpToChf (sumInts (ps.map (·.bvgRp)))), Out.d "pillar3a" (sumInts (ps.map (·.p3a))),
      Out.d "ahvIvEoRp" (sumInts (ps.map (·.ahvRp))), Out.d "alvRp" (sumInts (ps.map (·.alvRp))),
      Out.d "nbuRp" (sumInts (ps.map (·.nbuRp))), Out.d "returns" rets.length,
      Out.d "familyAllowances" allow])
    (unsupported := unsup)

def country : Country :=
  { code := "CH", name := "Switzerland (federal + canton and City of Zürich)", currency := "CHF", year := "2022-2025",
    compute := out {}, computeWith := fun args c => out (parseOpts args {}) c }

end ChTax26

-- B5 statute tests: begin (Rappen; expected values by arithmetic from the anchored rates (Anchors.lean) and the quoted provisions; not the model's output)
-- provenance: statute (AHVG Art. 8 Abs. 1 "8,1 Prozent", income "auf die nächsten 100 Franken abgerundet", via anchor anchor_ChTax26_ahvSelf; IVG Art. 3 Abs. 1 1,4 % and EOG Art. 27 Abs. 2 0,5 %: 10,0 % in all from 60 500 Franken; AHVV Art. 6quater Abs. 1: from the reference age 65 only above the Freibetrag of 16 800 Franken): self-employed income 60 500 / 60 550 / 100 000 Franken at 40; 100 000 at 66
#guard ChTax26.ahvSelfRp 40 60500 == 605000
#guard ChTax26.ahvSelfRp 40 60550 == 605000
#guard ChTax26.ahvSelfRp 40 100000 == 1000000
#guard ChTax26.ahvSelfRp 66 100000 == 832000
-- provenance: statute (BVG Art. 7 Abs. 1 entry "mehr als 22 680 Franken", Art. 8 Abs. 1 coordinated wage "von 26 460 bis und mit 90 720 Franken", BVV 2 Art. 5 minimum "3780 Franken", Art. 16 Altersgutschriften 7 / 10 / 15 / 18 % (25-34 / 35-44 / 45-54 / 55-65), employee half (Art. 66 Abs. 1), via anchor anchor_ChTax26_bvgCreditBp): 2026, wage 50 000 at ages 24 / 30 / 40 / 50 / 60 / 65; 22 680 and 22 681 at 30; 200 000 at 40
#guard ChTax26.bvgStatutoryRp 24 50000 2026 == 0
#guard ChTax26.bvgStatutoryRp 30 50000 2026 == 82390
#guard ChTax26.bvgStatutoryRp 40 50000 2026 == 117700
#guard ChTax26.bvgStatutoryRp 50 50000 2026 == 176550
#guard ChTax26.bvgStatutoryRp 60 50000 2026 == 211860
#guard ChTax26.bvgStatutoryRp 65 50000 2026 == 0
#guard ChTax26.bvgStatutoryRp 30 22680 2026 == 0
#guard ChTax26.bvgStatutoryRp 30 22681 2026 == 13230
#guard ChTax26.bvgStatutoryRp 40 200000 2026 == 321300
-- provenance: statute (AHVV Art. 21 Abs. 1, sinkende Beitragsskala: AHV 4,35 % from 10 100 Franken, 4,45 % from 17 600, 4,55 % from 23 000 ... 7,55 % from 58 000, the full 8,1 % from 60 500 (AHVG Art. 8 Abs. 1), via anchors anchor_A11_ChTax26_ahvSelfScale, anchor_ChTax26_ahvSelf): AHV part (bp) at income 10 100 / 17 599 / 17 600 / 23 000 / 57 999 / 58 000 / 60 499 / 60 500
#guard ChTax26.ahvSelfRateBp 10100 == 435
#guard ChTax26.ahvSelfRateBp 17599 == 435
#guard ChTax26.ahvSelfRateBp 17600 == 445
#guard ChTax26.ahvSelfRateBp 23000 == 455
#guard ChTax26.ahvSelfRateBp 57999 == 725
#guard ChTax26.ahvSelfRateBp 58000 == 755
#guard ChTax26.ahvSelfRateBp 60499 == 755
#guard ChTax26.ahvSelfRateBp 60500 == 810
-- B5 statute tests: end
