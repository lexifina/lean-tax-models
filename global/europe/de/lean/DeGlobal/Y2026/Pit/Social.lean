import DeGlobal.Y2026.Pit.Years

-- Copied from the vendored 1.x `DeTax/Social.lean` by y2026/tools/pit_copy.py (namespace DeTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Employee social contributions 2025 (Sozialversicherung)

For each adult, on a year of earnings paid evenly over twelve months:

* **Beschäftigte** (SGB IV § 7): Rentenversicherung 9,3 % and Arbeitslosenversicherung 1,3 % up to the BBG of
  96 600 €; Krankenversicherung 7,3 % + half the average Zusatzbeitrag (1,25 %) and Pflegeversicherung 1,8 %
  (+ 0,6 % childless from 23; − 0,25 % for each child under 25 from the second to the fifth) up to 66 150 €.
* **Geringfügige Beschäftigung** (Minijob, SGB IV § 8 (1) Nr. 1: at most 556 € a month = 6 672 € a year): no
  employee contribution; we assume the employee has asked to be exempt from RV (SGB VI § 6 (1b)), as most do.
* **Übergangsbereich** (SGB IV § 20 (2), (2a); SGB V § 249 (3)): 556,01 € to 2 000 € a month: the employee's share
  is computed on the reduced base `OG / (OG − G) × (AE − G)` = 2 000 / 1 444 × (AE − 556).
* **Rentner** (statutory pension, KVdR): KV 7,3 % + 1,25 % (SGB V § 249a) and the full PV 3,6 % (SGB XI § 59 (1)),
  with wages first under the KV ceiling.
* **Selbständige** whose self-employment is their main activity (more than any wage above the Minijob limit, above
  the family-insurance limit of 535 € a month, no statutory pension): voluntary GKV at the ermäßigter Beitragssatz
  14,0 % (no Krankengeld, SGB V § 243) plus the full Zusatzbeitrag 2,5 %, and PV 3,6 % (+ 0,6 %), on the profit
  between the minimum base 14 980 € (SGB V § 240 (4)) and 66 150 €. Rental and capital income, which
  SGB V § 240 also counts for voluntary members, are left out.

Simplifications (stated): annual instead of monthly computation (the BBG and the Übergangsbereich are monthly in
law; with equal monthly pay the result is the same up to cent rounding); employees over 66 with a pension, and all
over 67, past the Regelaltersgrenze, pay no RV/AV (SGB VI § 5 (4), SGB III § 28 (1) Nr. 1); no Saxony PV rule; the
average Zusatzbeitrag for every insurer; no private health insurance; no Midijob for apprentices.
Each annual amount is rounded half up to the cent.
-/

namespace DeTax26

/-- One adult's contributions, in cents. -/
structure Sv where
  rv : Int := 0
  av : Int := 0
  kv : Int := 0
  pv : Int := 0
  /-- Tax-free employer share of RV (EStG § 3 Nr. 62), needed for § 10 (3) Satz 5. -/
  rvEmployer : Int := 0
  /-- Of `kv`, the part deductible under § 10 (1) Nr. 3 (after the 4 % cut where Krankengeld can be due). -/
  kvBasis : Int := 0
  /-- Of `kv`, `kvBasis` and `pv`, the parts on wages. -/
  kvWage : Int := 0
  kvBasisWage : Int := 0
  pvWage : Int := 0
  /-- § 10 (4) Höchstbetrag that applies to this person (euros). -/
  hb4 : Int := P.hb10_4Employee
  minijob : Bool := false
  /-- Of the total, the KV/PV on the statutory pension and the voluntary KV/PV on self-employment (cents). -/
  onPension : Int := 0
  onSelfEmployment : Int := 0
  onVoluntaryOther : Int := 0
  kvTaxFreeSubsidy : Int := 0 -- EStG §3 Nr.14, §10(2) Nr.1
  onAgriculturalPension : Int := 0 -- ALG §68; EStG §10(1) Nr.2(a)
  /-- Employer contributions by branch (cents): SGB VI §§ 168, 172; SGB III § 346; SGB V §§ 249, 249b; SGB XI § 58. -/
  erRv : Int := 0
  erAv : Int := 0
  erKv : Int := 0
  erPv : Int := 0
  /-- SGB XI §55(3): childless surcharge included in `pv`, tracked here for the referee split. -/
  pvKinderlos : Int := 0
  /-- 0 regular, 1 Minijob, 2 Übergangsbereich, 3 pensioner only, 4 self-employed (voluntary GKV), 5 none. -/
  kind : Nat := 5
  deriving Repr

def Sv.total (s : Sv) : Int := s.rv + s.av + s.kv + s.pv
def Sv.erTotal (s : Sv) : Int := s.erRv + s.erAv + s.erKv + s.erPv

/-- `bp` basis points of `baseC` cents, rounded half up to the cent. -/
def bpOf (bp baseC : Int) : Int := rndHalf (bp * baseC) 10000

/-- A rate in hundredths of a basis point (round 4: PV rates). -/
def bpOf100 (r baseC : Int) : Int := rndHalf (r * baseC) 1000000

/-- The employee's PV rate in basis points (SGB XI § 55 (3), § 58 (1)): `childless` (and aged 23 or more, born
1940 or later) adds 0,6 points; a parent with `under25` children under 25 gets 0,25 points off for each child from
the second to the fifth. `full`: the whole 3,6 % (pensioners, self-employed) instead of the employee half. -/
-- SGB XI §55(3)S2: "vor dem 1. Januar 1940 geboren wurden".
-- Use the active rule year and the existing end-of-year age convention;
-- the fixed age86 boundary only corresponds to2025. Comparison flag g
-- retains its declared treatment. Generated from owners/DE/PV_COHORT29_INPUT.json.
def pvRateP (P : YP) (full : Bool) (age : Int) (childless : Bool) (under25 : Int) (g : Bool := false) : Int :=
  let base := if full then P.pvFull100 else P.pvEmp100
  if childless then (if age ≥ 23 ∧ (P.year - age ≥ 1940 ∨ g) then base + P.pvKl100 else base)
  else base - P.pvAb100 * (min (pos (under25 - 1)) 4)

def pvRateBp (full : Bool) (age : Int) (childless : Bool) (under25 : Int) (g : Bool := false)
    (yr : Int := 2025) : Int := pvRateP (ypFor yr) full age childless under25 g

/-- January–September 2022 reduced base (SGB IV §20(2a) pre-01Oct2022, DRV GRA§163). -/
def transitionBaseC (lower upper factor wageC : Int) : Int :=
  let gap := upper - lower
  rndHalf
    (factor * ct lower * gap + (upper * 10000 - lower * factor) * (wageC - ct lower))
    (gap * 10000)

def transitionMonthlyBaseC (P : YP) (wageC : Int) : Int :=
  transitionBaseC P.minijobMonat P.uebergangOG P.faktorF wageC

def transition2022Monthly (P : YP) (wages : Int) : Int × Int :=
  let wageC := rndHalf (ct wages) 12
  (wageC, transitionMonthlyBaseC P wageC)

def transition2022Share (halfRate100 wageC baseC : Int) : Int :=
  12 * (2 * bpOf100 halfRate100 baseC - bpOf100 halfRate100 wageC)

/-- Contributions of one adult. `childless`: no child ever (we take: none in the household); `under25`: the
household's children under 25. Amounts in euros. -/
def svPersonP (P : YP) (age wages selfEmp pension : Int) (childless : Bool) (under25 : Int) (g : Bool := false) (beforeOctober2022 : Bool := false) (miniPensionInsured : Bool := false)
    (voluntaryOther : Option Int := none) (voluntaryRate : Int := 0) (voluntaryFundRate : Int := 0)
    (principalSelfEmployment : Option Bool := none) : Sv :=
  let wC := ct wages
  -- Regelaltersgrenze (SGB VI § 235 (2)): 66 years for those born in 1958, 66 and 2 months for 1959. Aged 67 or
  -- more at the end of 2025 (born 1958 or earlier), a person was past it all year: no AV (SGB III § 28 (1) Nr. 1)
  -- and, drawing an old-age pension, no RV (SGB VI § 5 (4) Nr. 1); a 66-year-old is taken as insured all year.
  -- `g`: GETTSIM 1.3 readings, for the referee comparison only (no exemption after the Regelaltersgrenze, pension
  -- under its own KV ceiling, the childless surcharge also for those born before 1940)
  let avFree : Bool := age ≥ 67 ∧ !g
  let rvFree : Bool := age ≥ 67 ∧ pension > 0 ∧ !g
  let pvEmp := pvRateP P false age childless under25 g
  -- SGB V §5(5) sentences 1–2; BT18/4095 pp.70–71: principal activity
  -- "von der wirtschaftlichen Bedeutung und dem zeitlichen Aufwand her ...
  -- deutlich übersteigt". A confirmed status controls both year keys.
  let incomeEstimate : Bool := selfEmp > 12 * P.familienversicherungMonat &&
    (wages ≤ 12 * P.minijobMonat || selfEmp > wages) && pension ≤ 0
  let selfMain := if !g && (P.year == 2025 || P.year == 2026) && pension <= 0 then
      -- SGB V §§10(1),240(4); Selbstzahler §2(1): profit alone does not establish contributory membership.
      if wages == 0 && pension == 0 then voluntaryOther.isSome else principalSelfEmployment.getD incomeEstimate
    else incomeEstimate
  -- wages
  let (rv, av, kv, kvBasis, pv, pvKl, rvEmp, erRv, erAv, erKv, erPv, kvBaseUsedC, kind) :
      Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Nat :=
    if wages ≤ 12 * P.minijobMonat then
      -- BVV §§1(1),(2),2(1): confirmed 2025/2026 insurance, monthly shares.
      -- Older years retain their previous annual calculation pending dated sources.
      let monthlyInsured := miniPensionInsured && !g && (P.year == 2025 || P.year == 2026)
      let mRv := if wages > 0 then
        if monthlyInsured then 12 * rndHalf (1500 * wC) 120000 else bpOf 1500 wC
        else 0
      let mKv := if wages > 0 && !selfMain then bpOf 1300 wC else 0
      -- SGB VI §§163(8),168(1)1b; BVV §2(1): on the minimum base,
      -- subtract the rounded employer share; otherwise round the worker share.
      let mRvWorker := if wages > 0 && !rvFree && miniPensionInsured && !g then
        if !monthlyInsured then max 0 (bpOf (2 * P.rvEmployeeBp) (max wC (ct (12 * 175))) - mRv)
        else if wC ≤ ct (12 * 175) then
          max 0 (12 * rndHalf (2 * P.rvEmployeeBp * ct (12 * 175)) 120000 - mRv)
        else 12 * rndHalf ((2 * P.rvEmployeeBp - 1500) * wC) 120000
        else 0
      (mRvWorker, 0, 0, 0, 0, 0, 0, mRv, 0, mKv, 0, 0, if wages > 0 then 1 else 5)
    else
      let regular := wages > 12 * P.uebergangOG
      -- SGB IV § 20 (2a) Satz 6, effective 01.10.2022: the employee base is
      -- OG/(OG-G) * (AE-G); before that date the old allocation (2×BE−AE) applies.
      -- The separate beforeOctober2022 branch retains the earlier contribution allocation.
      let baseAN : Int := if regular then wC
        else rndHalf (P.uebergangOG * (wC - ct (12 * P.minijobMonat))) (P.uebergangOG - P.minijobMonat)
      let rvBase := min baseAN (ct P.bbgRV)
      let kvBase := min baseAN (ct P.bbgKV)
      let oldTransition := beforeOctober2022 && !regular -- SGB IV §20(2a) pre-01Oct2022
      let (oldWageC, oldBaseC) := transition2022Monthly P wages
      let rv := if rvFree then 0 else if oldTransition then
        transition2022Share (P.rvEmployeeBp * 100) oldWageC oldBaseC else bpOf P.rvEmployeeBp rvBase
      let av := if avFree then 0 else if oldTransition then
        transition2022Share (P.avEmployeeBp * 100) oldWageC oldBaseC else bpOf P.avEmployeeBp rvBase
      let kvRate := P.kvEmployeeBp + P.kvZusatzBp / 2
      let kv := if oldTransition then
        transition2022Share (P.kvEmployeeBp * 100) oldWageC oldBaseC +
        transition2022Share (P.kvZusatzBp * 50) oldWageC oldBaseC else bpOf kvRate kvBase
      -- § 10 (1) Nr. 3 a Satz 4: 4 % less when Krankengeld can be due (employees)
      let kvBasis := kv - bpOf P.kvKrankengeldCutBp kv
      -- the contribution base `BE` of SGB IV § 20 (2a) Satz 1 (in the Übergangsbereich
      -- BE = F × G + (OG/(OG−G) − G/(OG−G) × F) × (AE − G), F = 0,6683 for 2025: 28 % / 41,9 %)
      let beC : Int := if regular then min wC (ct P.bbgRV)
        else (P.faktorF * ct (12 * P.minijobMonat)) / 10000
          + ((P.uebergangOG * 10000 - P.minijobMonat * P.faktorF) * (wC - ct (12 * P.minijobMonat)))
            / ((P.uebergangOG - P.minijobMonat) * 10000)
      -- PV: in the Übergangsbereich the employee's half (and the child reductions) is computed on the reduced base
      -- (SGB XI § 58 (5) with SGB V § 249 (3)); the childless surcharge, a raise of the member's rate that "tragen
      -- die Beschäftigten" (SGB XI § 58 (1) Satz 3, § 55 (3)), on the contribution base BE itself
      let surcharge := childless ∧ age ≥ 23 ∧ (P.year - age ≥ 1940 ∨ g)
      let pv := if oldTransition then -- SGB XI §58(5) pre-01Oct2022 monthly allocation
        transition2022Share P.pvEmp100 oldWageC oldBaseC +
          (if surcharge then 12 * bpOf100 P.pvKl100 oldBaseC else 0)
        else if regular then bpOf100 pvEmp kvBase
        else bpOf100 (if childless then P.pvEmp100 else pvEmp) kvBase
          + (if surcharge then bpOf100 P.pvKl100 (min beC (ct P.bbgKV)) else 0)
      -- SGB XI §55(3): childless surcharge tracked separately for referee split
      let pvKl := if surcharge then
        if oldTransition then 12 * bpOf100 P.pvKl100 oldBaseC
        else if regular then bpOf100 P.pvKl100 kvBase
        else bpOf100 P.pvKl100 (min beC (ct P.bbgKV))
        else 0
      -- the employer's RV share (tax-free, EStG § 3 Nr. 62): the total on BE less the employee's share; after the
      -- Regelaltersgrenze the employer still pays its half (SGB VI § 172 (1))
      -- SGB VI§172(1): "die Hälfte des Beitrags"; after01Oct2022 also in
      -- the Übergangsbereich on BE (DRV GRA§172,02Feb2024,§7.2).
      -- RV_EXEMPT_ROUND28_LAW_READY.json records2025/2026sources/conditions.
      -- BVV§2(1),(2): double the rounded half-rate contribution before
      -- subtracting the employee share. Both-year official source proof:
      -- RV_ROUND_STAGE28_LAW_READY.json; no new rate/base/eligibility.
      let rvEmp := if rvFree then bpOf P.rvEmployeeBp beC
        else 2 * bpOf P.rvEmployeeBp beC - rv
      let kvBeC := min beC (ct P.bbgKV)
      let avEmp := if avFree then bpOf P.avEmployeeBp beC else 2 * bpOf P.avEmployeeBp beC - av
      let kvEmp := if selfMain then 0 else 2 * bpOf kvRate kvBeC - kv
      let pvEmpShare := if selfMain then 0 else if regular then bpOf100 P.pvEmp100 kvBase
        else 2 * bpOf100 P.pvEmp100 kvBeC - bpOf100 P.pvEmp100 kvBase
      (rv, av, if selfMain then 0 else kv, if selfMain then 0 else kvBasis, if selfMain then 0 else pv,
       if selfMain then 0 else pvKl, rvEmp,
       rvEmp, avEmp, kvEmp, pvEmpShare, if selfMain then 0 else kvBase, if regular then 0 else 2)
  -- statutory pension (KVdR): KV half rate + half Zusatz, full PV, under what is left of the KV ceiling
  let penBase := if g then min (ct pension) (ct P.bbgKV) else min (ct pension) (pos (ct P.bbgKV - kvBaseUsedC))
  let kvP := if pension > 0 then bpOf (P.kvEmployeeBp + P.kvZusatzBp / 2) penBase else 0
  let pvP := if pension > 0 then bpOf100 (pvRateP P true age childless under25 g) penBase else 0
  -- self-employed as main activity: voluntary GKV

  -- SGB V §240; GKV Selbstzahler §§3(1b),(3),5(2): confirmed
  -- voluntary coverage and fully supplied, year-allocated receipts only.
  let explicitVoluntary := voluntaryOther.isSome && !g
  let other := if explicitVoluntary then voluntaryOther.getD 0 else 0
  let seBase := min (max (ct (selfEmp + other + (if wages > 12 * P.minijobMonat then wages else 0))) P.mindestBemessungJahrC) (ct P.bbgKV)
  let healthRate := if explicitVoluntary then voluntaryRate else P.kvErmaessigtBp + P.kvZusatzBp
  -- GKV Selbstzahler §9(1),(1a): round monthly base and fund portions separately.
  let monthlyHealth (base : Int) : Int := 12 * (rndHalf ((healthRate - voluntaryFundRate) * base) 120000 + rndHalf (voluntaryFundRate * base) 120000)
  let monthlyCare (base : Int) : Int := 12 * rndHalf (pvRateP P true age childless under25 g * base) 12000000
  let kvS := if explicitVoluntary then monthlyHealth seBase else if selfMain then bpOf healthRate seBase else 0
  -- GKV 2026 income catalogue p.5: voluntary-care base includes minijob pay; health base excludes it.
  let careBase := if explicitVoluntary && wages > 0 then min (max (ct (selfEmp + other + wages)) P.mindestBemessungJahrC) (ct P.bbgKV) else seBase
  let pvS := if explicitVoluntary then monthlyCare careBase else if selfMain then bpOf100 (pvRateP P true age childless under25 g) seBase else 0
  -- GKV §§3,5: attribute the minimum-capped business-only amount first;
  -- the remainder of the combined contribution is shown as other income.
  let selfOnlyBase := min (max (ct selfEmp) P.mindestBemessungJahrC) (ct P.bbgKV)
  let selfPart := if selfEmp <= 0 then 0 else if explicitVoluntary then
    monthlyHealth selfOnlyBase + monthlyCare selfOnlyBase
    else kvS + pvS
  let kind' : Nat := if kind = 5 ∧ pension > 0 then 3 else if kind = 5 ∧ explicitVoluntary ∧ selfEmp == 0 then 6 else if kind = 5 ∧ (selfMain || explicitVoluntary) then 4 else kind
  -- SGB XI §55(3): childless surcharge on pension and self-employment PV
  let surchargeP := childless ∧ age ≥ 23 ∧ (P.year - age ≥ 1940 ∨ g)
  let pvKlP := if surchargeP && pension > 0 then bpOf100 P.pvKl100 penBase else 0
  let pvKlS := if surchargeP && (selfMain || explicitVoluntary) then
    if explicitVoluntary then 12 * rndHalf (P.pvKl100 * careBase) 12000000
    else bpOf100 P.pvKl100 seBase
    else 0
  -- the voluntary contribution of a main self-employment is on the wages too (`seBase`): the wages' share of it
  let onWage (x : Int) : Int := if selfMain && !explicitVoluntary && wages > 12 * P.minijobMonat then
    rndHalf (x * wages) (max 1 (selfEmp + other + wages)) else 0
  { rv, av, kv := kv + kvP + kvS, pv := pv + pvP + pvS, rvEmployer := rvEmp,
    pvKinderlos := pvKl + pvKlP + pvKlS, -- SGB XI §55(3)
    kvBasis := kvBasis + kvP + kvS, kvWage := kv + onWage kvS, kvBasisWage := kvBasis + onWage kvS, pvWage := pv + onWage pvS,
    hb4 := if selfMain || explicitVoluntary then P.hb10_4 else P.hb10_4Employee,
    onPension := kvP + pvP, onSelfEmployment := selfPart,
    onVoluntaryOther := if explicitVoluntary then max 0 (kvS + pvS - selfPart) else 0,
    erRv, erAv, erKv, erPv,
    minijob := kind = 1, kind := kind' }

/-- Weighted mix of two periods' contributions (`a` for `ma` months, `b` for 12 - `ma`), each computed as a year. -/
def Sv.mix (a b : Sv) (ma : Int) : Sv :=
  let w (x y : Int) : Int := rndHalf (ma * x + (12 - ma) * y) 12
  { a with
    rv := w a.rv b.rv
    av := w a.av b.av
    kv := w a.kv b.kv
    pv := w a.pv b.pv
    pvKinderlos := w a.pvKinderlos b.pvKinderlos
    rvEmployer := w a.rvEmployer b.rvEmployer
    kvBasis := w a.kvBasis b.kvBasis
    onPension := w a.onPension b.onPension
    onSelfEmployment := w a.onSelfEmployment b.onSelfEmployment
    onVoluntaryOther := w a.onVoluntaryOther b.onVoluntaryOther
    kvTaxFreeSubsidy := w a.kvTaxFreeSubsidy b.kvTaxFreeSubsidy
    onAgriculturalPension := w a.onAgriculturalPension b.onAgriculturalPension
    erRv := w a.erRv b.erRv
    erAv := w a.erAv b.erAv
    erKv := w a.erKv b.erKv
    erPv := w a.erPv b.erPv
    minijob := a.minijob && b.minijob
    kind := if a.kind = b.kind then a.kind else 2 }

/-- Contributions of one adult for year `yr` (2022: January-September and October-December rules, 9 : 3). -/
def svPerson (age wages selfEmp pension : Int) (childless : Bool) (under25 : Int) (g : Bool := false)
    (yr : Int := 2025) (miniPensionInsured : Bool := false)
    (voluntaryOther : Option Int := none) (voluntaryRate : Int := 0) (voluntaryFundRate : Int := 0)
    (principalSelfEmployment : Option Bool := none) : Sv :=
  if yr = 2022 then
    -- SGB IV §20(2a): Jan–Sep uses pre-01Oct2022 allocation (beforeOctober2022=true);
    -- Oct–Dec uses the new formula. SGB III §454(2),(3) AV continuation retained.
    let first := svPersonP y2022a age wages selfEmp pension childless under25 g true miniPensionInsured voluntaryOther voluntaryRate voluntaryFundRate principalSelfEmployment
    let last := svPersonP y2022b age wages selfEmp pension childless under25 g false miniPensionInsured voluntaryOther voluntaryRate voluntaryFundRate principalSelfEmployment
    -- SGB III §454(2),(3), with historical SGB IV §134 (01Oct2022):
    -- AV insurance continues for the same employment after September.
    let last := if wages > 12 * y2022a.minijobMonat &&
      wages ≤ 12 * y2022b.minijobMonat then { last with av := first.av, erAv := first.erAv } else last
    Sv.mix first last 9
  else svPersonP (ypFor yr) age wages selfEmp pension childless under25 g false miniPensionInsured voluntaryOther voluntaryRate voluntaryFundRate principalSelfEmployment

end DeTax26

-- B2 statute tests: begin (2025, cents; expected values hand-computed from the rates and ceilings quoted in Params.lean; not the model's output)
-- provenance: statute (SGB VI § 158 / BeitrSV 2025: RV 18,6 %, employee half 9,3 %; SGB III § 341: AV 2,6 %, half 1,3 %; SVBezGrV 2025 § 4 (1) Nr. 1 BBG RV/AV "96 600 Euro jährlich", § 2 (2) KV/PV "66 150 Euro"; PBAV 2025 § 1 (1) PV 3,6 %, employee 1,8 %; SGB XI § 55 (3) "0,6 Beitragssatzpunkten" for the childless, "0,25 Beitragssatzpunkten" for each child from the second to the fifth under 25, quoted): wages 50 000 and 100 000 euros
#guard (DeTax26.svPerson 40 50000 0 0 false 1).rv == 465000
#guard (DeTax26.svPerson 40 50000 0 0 false 1).av == 65000
#guard (DeTax26.svPerson 40 50000 0 0 false 1).pv == 90000
#guard (DeTax26.svPerson 40 100000 0 0 false 1).rv == 898380
#guard (DeTax26.svPerson 40 96601 0 0 false 1).rv == 898380
#guard (DeTax26.svPerson 40 100000 0 0 false 1).av == 125580
#guard (DeTax26.svPerson 40 100000 0 0 false 1).pv == 119070
#guard (DeTax26.svPerson 30 50000 0 0 true 0).pv == 120000
#guard (DeTax26.svPerson 40 50000 0 0 false 3).pv == 65000
#guard (DeTax26.svPerson 40 50000 0 0 false 5).pv == 40000
#guard (DeTax26.svPerson 40 50000 0 0 false 6).pv == 40000
-- B2 statute tests: end

-- B7 statute tests: begin (euro cents, 2026; expected values by arithmetic from the anchored SGB V § 241 rate (DeGlobal/Anchors.lean) and the quoted provisions; not the model's output)
/- SGB V § 241: allgemeiner Beitragssatz 14,6 %, the employee bears half (§ 249 Abs. 1): 7,3 %; § 242a with the BMG notice
   for 2026: durchschnittlicher Zusatzbeitragssatz 2,9 %, half 1,45 %. Below the 2026 KV ceiling (69 750 EUR) each further
   10 000 EUR of wages costs the employee 8,75 % = 875 EUR (87 500 cents) of KV. -/
-- provenance: statute (SGB V §§ 241, 242a, 249 (1), via anchor anchor_DeTax26_P_kvEmployeeBp)
#guard (DeTax26.svPersonP DeTax26.y2026 40 40000 0 0 false 0).kv - (DeTax26.svPersonP DeTax26.y2026 40 30000 0 0 false 0).kv == 87500
#guard (DeTax26.svPersonP DeTax26.y2026 40 60000 0 0 false 0).kv - (DeTax26.svPersonP DeTax26.y2026 40 50000 0 0 false 0).kv == 87500
-- B7 statute tests: end

-- B9 statute tests: begin (contributions 2026, wrong-number detection)
/- B9 (euro cents, 2026): SGB VI § 168 (1) Nr. 1b (law/sgb_6___172_20261211.txt with § 172 (3)): the employer of a Minijob
with pension insurance pays 15 % of the pay, the employee the rest of 18,6 %; § 163 (8): at least on 175 Euro a month;
SGB V § 249b (law/sgb_5___249b_20261211.txt) 13 % employer health flat rate. Minijob 6 000 a year (500 a month): employer RV
15 % = 900,00, employee 18,6 % - 15 % = 3,6 % = 216,00, employer KV 13 % = 780,00; 1 800 a year (150 a month): employee
18,6 % x 175 - 15 % x 150 = 32,55 - 22,50 = 10,05 a month -> 120,60, employer 270,00.
SGB III § 28 (1) Nr. 1 (AV-frei after the month the Regelaltersgrenze is reached) and SGB VI § 5 (4) Nr. 1 (RV-frei with a
Vollrente wegen Alters after it), § 235 (2): aged 67 at the end of 2026 (born 1959: 66 years 2 months, reached in 2025) with a
pension, wages 40 000: AV 0, RV 0; aged 66 (born 1960: 66 years 4 months, reached in 2027): AV 1,3 % = 520,00, RV 9,3 % =
3 720,00; aged 67 without a pension: RV 3 720,00. -/
-- provenance: statute (SGB VI §§ 163 (8), 168 (1) Nr. 1b, 172 (3); SGB V § 249b, law/sgb_6___172_20261211.txt, law/sgb_5___249b_20261211.txt)
#guard (DeTax26.svPersonP DeTax26.y2026 40 6000 0 0 false 0 (miniPensionInsured := true)).erRv == 90000
#guard (DeTax26.svPersonP DeTax26.y2026 40 6000 0 0 false 0 (miniPensionInsured := true)).rv == 21600
#guard (DeTax26.svPersonP DeTax26.y2026 40 6000 0 0 false 0 (miniPensionInsured := true)).erKv == 78000
#guard (DeTax26.svPersonP DeTax26.y2026 40 1800 0 0 false 0 (miniPensionInsured := true)).rv == 12060
#guard (DeTax26.svPersonP DeTax26.y2026 40 1800 0 0 false 0 (miniPensionInsured := true)).erRv == 27000
-- provenance: statute (SGB III § 28 (1) Nr. 1, SGB VI §§ 5 (4) Nr. 1, 235 (2), via anchor anchor_DeTax26_P_avEmployeeBp)
#guard (DeTax26.svPersonP DeTax26.y2026 67 40000 0 12000 false 0).av == 0 && (DeTax26.svPersonP DeTax26.y2026 67 40000 0 12000 false 0).rv == 0
#guard (DeTax26.svPersonP DeTax26.y2026 66 40000 0 12000 false 0).av == 52000 && (DeTax26.svPersonP DeTax26.y2026 66 40000 0 12000 false 0).rv == 372000
#guard (DeTax26.svPersonP DeTax26.y2026 67 40000 0 0 false 0).rv == 372000
-- B9 statute tests: end
