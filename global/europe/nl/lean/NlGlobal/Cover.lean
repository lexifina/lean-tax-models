import NlGlobal.Y2026.Model
import TaxKernel.Keys
import TaxKernel.KeyRead
import NlGlobal.FamilyIds

/-!
# Netherlands: optional inputs read on top of the released model (2025 and 2026 keys)

Without the keys below every family and the PIT line are the released ones (`unlessF_off`); the added family returns
nothing. Statute (wetten.overheid.nl texts geldend 2025-01-01, `nl/law/`; 2026: `y2026/research/src/nl/`):
* **Eigen woning (box 1).** Wet IB 2001 art. 3.112 (eigenwoningforfait: 0 / 0,10 / 0,20 / 0,25 / 0,35 % by WOZ band;
  above € 1.330.000 (2026: € 1.350.000) € 4.655 (€ 4.725) plus 2,35 %), art. 3.120 (aftrekbare kosten: rente on the
  eigenwoningschuld, art. 3.119a, which must meet the aflossingseis, art. 3.119c), art. 3.123a (aftrek wegens geen of
  geringe eigenwoningschuld: 76 2/3 % of forfait less costs in 2025, 71.867 % in 2026), art. 2.10 lid 2-3 (aftrekbare
  kosten eigen woning are a grondslagverminderende post: tax raised by 12,02 % (2026: 11,94 %) of the part above the
  third bracket, € 76.817 (€ 78.426)). The net income is booked as box-1 income of the partner with the highest
  wages (art. 2.17 lets partners allocate).
* **Box 3 peildatumarbitrage.** Wet IB 2001 art. 5.24 lid 1: other assets moved into bank balances before 1 January
  and back within the three-month period are treated as not moved, unless business reasons are shown.
* **Auto van de zaak.** Wet LB 1964 art. 13bis, Wet IB 2001 art. 3.145: 22 % of the catalogue value a year; a
  zero-emission car 17 % (2026: 18 %) of the first € 30.000; nil at no more than 500 km private use; less the
  employee's own contribution; werkgeversheffing Zvw (Zvw art. 42-43) on it.
* **Erfbelasting.** Natuurschoonwet 1928 art. 7 (an estate ranked under the act: no erfbelasting on its value when
  open to the public, on one third when not); Successiewet 1956 (a debt acknowledged by the deceased to the heir as
  a gift on paper is deductible, and the claim not taxed again, only when interest of at least 6 % was paid each
  year); the heir's part of a community of property follows the deceased's share of the community.
* **Vennootschapsbelasting.** Wet Vpb 1969 art. 15b (net interest deductible up to the higher of 24,5 % of the fiscal
  EBITDA and € 1.000.000; from 2025 no threshold for a body letting real estate to third parties), art. 8ba-8bb (a
  downward transfer-pricing adjustment, such as deemed interest on an interest-free group loan, only to the extent
  the other side includes the corresponding amount).
* **Overdrachtsbelasting.** Wet BRV art. 15 lid 1 onderdeel h (splitsing) and l (kavelruil): exempt when the
  conditions are met.
* **Pensioen in eigen beheer.** Wet LB 1964 art. 19b (a surrendered pension right is loon in that year), AWR art. 30i
  (revisierente 20 %).
-/

namespace NlGlobal.Cover
open TaxKernel TaxKernel.Global Lean

def jv (j : Json) (k : String) : Json := j.getObjValD k
def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok Json.null => false | .ok _ => true | .error _ => false
def num (j : Json) (k : String) : Int := intField j k
def str (j : Json) (k : String) : String := strField j k
def arr (j : Json) (k : String) : List Json := (arrField j k).toList
def setI (j : Json) (k : String) (v : Int) : Json := j.setObjVal! k (toJson v)
def addI (j : Json) (k : String) (d : Int) : Json := if d == 0 then j else setI j k (num j k + d)
def mapAdults (h : Json) (f : Nat → Json → Json) : Json :=
  h.setObjVal! TaxKernel.K.«adults».name (Json.arr (((TaxKernel.K.«adults».arr h).toList).zipIdx.map (fun (a, i) => f i a)).toArray)
def bp (x r : Int) : Int := x * r / 10000
def anyKey (j : Json) (ks : List String) : Bool := ks.any (has j)
abbrev Line := List String → Json → Json
def hh (g : CanonGlobal) : Json := g.household.raw
def adults (g : CanonGlobal) : List Json := (TaxKernel.K.«adults».arr (hh g)).toList
def person (pj : Json) (i : Nat) : Json := ((TaxKernel.K.«persons».arr (jv pj TaxKernel.K.«detail».name)).toList).getD i Json.null
def addAdult (h : Json) (i : Nat) (k : String) (x : Int) : Json :=
  mapAdults h fun n a =>
    if n != i then a else
    let updated := addI a k x
    -- WetLB10(1)-(2),13bis(1),bothyears: "Loon is al hetgeen ... wordt genoten".
    -- Taxable car and other wage adjustments also increase an already exact
    -- wage base; leaving wagesExact unchanged would suppress the adjustment.
    -- Dated original law/hashes: ownnlb/X90b5426e_law.json and X0205d793_law.json.
    if k == "wages" && x != 0 then
      match a.getObjValD TaxKernel.K.«wagesExact».name with
      | .num v =>
        let cents := v.mantissa * 100 / (10 : Int) ^ v.exponent
        updated.setObjVal! TaxKernel.K.«wagesExact».name (.num ⟨cents + x * 100, 2⟩)
      | _ => updated
    else updated
/-- income tax + premies volksverzekeringen (employeeSocial less the Zvw bijdrage, which eigen-woning income does not bear) -/
def taxPrem (pj : Json) : Int := jsonIncomeTax pj + TaxKernel.K.«employeeSocial».int pj - TaxKernel.K.«zvwBijdrage».int (jv pj TaxKernel.K.«detail».name)

structure Yr where
  y : Nat
  pit : Line
  forfaitTop : Int
  forfaitFixed : Int
  hillenNum : Int
  hillenDen : Int
  beperkBp : Int
  thirdBracket : Int
  evBp : Int
  zvwEr : Contribution

def y25 : Yr where
  y := 2025
  pit := NlGlobal.pitLine
  forfaitTop := 1330000
  forfaitFixed := 4655
  hillenNum := 230
  hillenDen := 300
  beperkBp := 1202
  thirdBracket := 76817
  evBp := 1700
  zvwEr := NlGlobal.Social.c0
def y26 : Yr where
  y := 2026
  pit := NlGlobal.Y2026.pitLine26
  forfaitTop := 1350000
  forfaitFixed := 4725
  -- Wet IB3.123a(2),2026: "gelijk aan 71,867% van het verschil".
  -- https://wetten.overheid.nl/BWBR0011353/2026-01-01
  -- held ownnl/iack_2026.html.gz,uncompressed SHA256
  -- b0175b1a1366e6458285dd18ad2a8e8620a0e9c1e9910a69817a612fbf6903f1.
  -- 2025 remains art3.123a "76 2/3%"; dated originals: ownnlb/Xc0d4f186_hillen.json.
  hillenNum := 71867
  hillenDen := 100000
  beperkBp := 1194
  thirdBracket := 78426
  evBp := 1800
  zvwEr := NlGlobal.Y2026.Social.c0

/-- art. 3.112 eigenwoningforfait -/
def forfait (Y : Yr) (woz : Int) : Int :=
  if woz ≤ 12500 then 0 else if woz ≤ 25000 then bp woz 10 else if woz ≤ 50000 then bp woz 20
  else if woz ≤ 75000 then bp woz 25 else if woz ≤ Y.forfaitTop then bp woz 35
  else Y.forfaitFixed + bp (woz - Y.forfaitTop) 235

/-- concept `lawAsOf` (CXX): the date whose law applies, read on the line, the household or the company (absent: the law of the tax year) -/
def lawAsOf (g : CanonGlobal) : String :=
  TaxKernel.K.«lawAsOf».str g.raw (TaxKernel.K.«lawAsOf».str g.household.raw (TaxKernel.K.«lawAsOf».str (g.raw.getObjValD TaxKernel.K.«company».name) "9999-12-31"))
def lawBeforeD (g : CanonGlobal) (d : String) : Bool := decide (lawAsOf g < d)

/-- Wet LB10(1): "al hetgeen uit een dienstbetrekking of een vroegere
 dienstbetrekking wordt genoten"; Wfsv8(1),(3): national insurance follows
 Box1 with its annual ceiling. For both2025/2026, separate ordinary termination
 and company-directed payments are added. An explicit formerEmploymentPayment
 declares the aggregate and has priority. Existing legacy classification applies
 only to the company-directed component; it does not exempt a separate payment.
 Wet IB8.1/8.11 and Wfsv16 keep former pay outside current-work income and
 employee-insurance wages. Dated originals, hashes and conditions:
 ownnlb/X91d07643_law.json; original URLs and hashes also below at sevCharges. -/
def formerPay (g : CanonGlobal) (a : Json) : Int :=
  if TaxKernel.K.«formerEmploymentPayment».has a then pos (TaxKernel.K.«formerEmploymentPayment».int a)
  else pos (TaxKernel.K.«terminationPayment».int a) +
    (if TaxKernel.K.«pre2014StamrechtRule».bool a || lawBeforeD g "2014-04-01" then 0
     else pos (TaxKernel.K.«severanceToOwnCompany».int a))
def formerPayOn (g : CanonGlobal) (a : Json) : Bool :=
  decide (0 < formerPay g a)

/-! ## Eigen woning -/
def homeKeys : List String := ["ownHomeMortgageInterest"]

def wozOf (g : CanonGlobal) : Int :=
  match g.assets.find? (fun a => a.kind == .home) with
  | some a => if a.assessed ≥ 0 then a.assessed else a.value
  | none => 0

def topAdult (h : Json) : Nat :=
  (((TaxKernel.K.«adults».arr h).toList).zipIdx.foldl (fun (best : Int × Nat) (a, i) => if TaxKernel.K.«wages».int a > best.1 then (TaxKernel.K.«wages».int a, i) else best) (-1, 0)).2

def homeCharges (Y : Yr) (args : List String) (g : CanonGlobal) : List Charge :=
  let h := hh g
  -- WetIB3.110/3.112(1),both2025/2026: "voordelen uit eigen woning"
  -- arise from the declared principal home even without deductible interest.
  -- Art3.123a(1): "geen of geringe eigenwoningschuld" expressly includes
  -- debt-free homes. Absent interest means no declared deductible expense;
  -- retain the existing home classification, valuation and interest calculation.
  -- Original dated articles, full hashes and profile: ownnlb/X58b2bbbe_law.json.
  -- WetIB3.111(1): "de belastingplichtige ... zijn huishouden". The home's
  -- declared owner must refer to an adult present in this household input.
  let declaredHome := (g.assets.find? (fun a => a.kind == .home)).any
    (fun a => a.person < g.household.adults.length)
  if !TaxKernel.K.«ownHomeMortgageInterest».has h && !declaredHome then [] else
  let f := forfait Y (wozOf g)
  let qual := !TaxKernel.K.«ownHomeDebtQualifies».has h || TaxKernel.K.«ownHomeDebtQualifies».bool h
  let i := if qual then pos (TaxKernel.K.«ownHomeMortgageInterest».int h) else 0
  let e := if f > i then (f - i) - (f - i) * Y.hillenNum / Y.hillenDen else f - i
  let k := topAdult h
  -- WetIB3.1(2)(b),(e),3.110,3.120(1)(a),8.8; both2025/2026:
  -- "Belastbare inkomsten uit eigen woning zijn de voordelen uit eigen woning
  -- verminderd met de op die voordelen drukkende aftrekbare kosten";
  -- "de renten van schulden die behoren tot de eigenwoningschuld";
  -- credit "maximaal het bedrag van de gecombineerde inkomensheffing".
  -- Former pay is assessed separately by sevCharges. Include that SAME existing
  -- classified pay in both housing counterfactuals so the marginal home charge
  -- combines with severance on one Box1 assessment/credit base. No pay or
  -- mortgage qualification, allocation, annual figure or employer Zvw changes.
  -- Official2025-07-01 /2026-01-01 URLs/full hashes/originals/conditions:
  -- ownnl/X4a472ae1_law.json (Netherlands national).
  let xs := (adults g).zipIdx.filter (fun (a, _) => formerPayOn g a)
  let hBase := xs.foldl (fun acc (a, i) => addAdult acc i "pension" (formerPay g a)) h
  let pj := Y.pit args hBase
  let h' := addAdult hBase k "pension" e
  let pj' := Y.pit args h'
  let p' := person pj' k
  -- WetIB2.10(3)(b),2025/2026: MKB relief is a rate-limited deduction only
  -- "mits het gezamenlijke bedrag van de met de ondernemersaftrek verminderde
  -- winst ... positief is". Negative MKB on a loss is not such a deduction;
  -- otherwise subtracting its negative limit charge invents tax on a loss.
  -- Official2025-07-19/2026-02-21 article2.10, URLs/full hashes/original words:
  -- ownnl/negative_mkb_home_law.json. Existing year-specific rates retained.
  let dOld := TaxKernel.K.«zelfstandigenaftrek».int p' + pos (TaxKernel.K.«mkbWinstvrijstelling».int p') + TaxKernel.K.«persoonsgebondenAftrek».int p'
  let b := TaxKernel.K.«box1».int p'
  let extra := bp (min (dOld + i) (pos (b + dOld + i - Y.thirdBracket))) Y.beperkBp
    - bp (min dOld (pos (b + dOld - Y.thirdBracket))) Y.beperkBp
  -- WetIB3.120(1)(a): "de renten van schulden die behoren tot de eigenwoningschuld";
  -- Wfsv8(1): "het belastbare inkomen uit werk en woning"; WetIB8.3-8.6
  -- allocate the credit between income tax and national-insurance components.
  -- WetIB8.8: "maximaal het bedrag van de gecombineerde inkomensheffing".
  -- Both2025/2026 dated official pages, original words and full-page hashes:
  -- ownnl/X5802248f_law.json. Existing qualified debt, period and owner-home
  -- inputs are retained; this change only allocates the assessment adjustment.
  let dt := jsonIncomeTax pj' - jsonIncomeTax pj + extra
  -- Exclude the counterfactual Zvw component and restore the original one
  -- before rounding the revised personal-social assessment to whole euros.
  let cents := fun (j : Json) (k : String) =>
    match j.getObjValD k with
    | .num n => n.mantissa * 100 / (10 : Int) ^ n.exponent
    | _ => (0 : Int)
  -- WetIB8.8 and Wfsv8: reconcile against the already-rounded separate
  -- former-pay charge; rounding two independent marginal deltas can leave
  -- positive or negative one euro when the combined assessment is zero.
  -- Keep the original household's individual Zvw unchanged (not the artificial
  -- Zvw attached to the internal former-pay pension counterfactual).
  let pj0 := Y.pit args h
  let premNet := fun j => cents j "employeeSocial" - cents (jv j TaxKernel.K.«detail».name) "zvwBijdrage"
  let sevDelta := numToInt ⟨premNet pj - premNet pj0, 2⟩
  let socialAfter := premNet pj' + cents (jv pj0 TaxKernel.K.«detail».name) "zvwBijdrage"
  let dp := numToInt ⟨socialAfter, 2⟩ - numToInt ⟨cents pj0 "employeeSocial", 2⟩ - sevDelta
  [flatCharge .pit "Inkomstenbelasting: inkomsten uit eigen woning (box 1)" dt (base := e)
     (statute := s!"Wet IB 2001 art. 3.112 (forfait {f}), 3.119a, 3.120, 3.123a, 2.10 lid 2-3 (aftrekbeperking), 8.3, 8.8"),
   flatCharge .sscEmployee "Premies volksverzekeringen: inkomsten uit eigen woning" dp (base := e) (level := .social)
     (statute := "Wfsv art.8(1),(3): owner-home Box1 assessment income; WetIB arts.8.4-8.6,8.8: national-insurance credit allocation and cap; individual Zvw component unchanged")]

/-! ## Box 3 peildatumarbitrage (art. 5.24) -/
def arbCharges (Y : Yr) (args : List String) (g : CanonGlobal) : List Charge :=
  let h := hh g
  let x := pos (TaxKernel.K.«nlPeildatumShiftToBank».int h)
  if !TaxKernel.K.«nlPeildatumShiftToBank».has h || TaxKernel.K.«nlPeildatumBusinessReasons».bool h || TaxKernel.K.«pre2023PeildatumRule».bool h || x == 0 then [] else
  let h' := addI (TaxKernel.K.«nlBank».addInt h (-x)) "nlOtherAssets" x
  [flatCharge .pit "Inkomstenbelasting box 3: peildatumarbitrage" (taxPrem (Y.pit args h') - taxPrem (Y.pit args h)) (base := x)
     (statute := "Wet IB 2001 art. 5.24 lid 1")]

/-! ## Auto van de zaak (art. 13bis en art. 36c Wet LB 1964) -/
/-- Parse ISO date "YYYY-MM-DD" to (year, month, day). -/
def parseIsoDate (s : String) : Option (Int × Int × Int) :=
  match s.splitOn "-" with
  | [yS, mS, dS] =>
    match yS.toInt?, mS.toInt?, dS.toInt? with
    | some y, some m, some d => if m ≥ 1 && m ≤ 12 && d ≥ 1 && d ≤ 31 then some (y, m, d) else none
    | _, _, _ => none
  | _ => none

/-- Zero-emission bijtelling for one month (1..12) of `yr` given cohort year `cYr` (art. 13bis lid 2 & lid 18):
returns `(evRateBp, capEur)` where `capEur < 0` means uncapped (hydrogen, art. 13bis lid 2). -/
def nlEvCohort (yr : Int) (evBpDefault : Int) (hydrogen : Bool) (cYr : Int) : Int × Int :=
  let (rBp, cap) :=
    if cYr ≤ 2020 then (800, 45000)
    else if cYr == 2021 then (1200, 40000)
    else if cYr == 2022 then (1600, 35000)
    else if cYr == 2023 || cYr == 2024 then (1600, 30000)
    else if cYr == 2025 then (1700, 30000)
    else if yr ≤ 2025 then (1700, 30000)
    else (evBpDefault, 30000)
  (rBp, if hydrogen then -1 else cap)

def nlEvAnnual (Y : Yr) (lp : Int) (hydrogen : Bool) (acq : Option (Int × Int × Int)) : Int :=
  let yr : Int := Int.ofNat Y.y
  let monthGross (rBp cap : Int) : Int :=
    if cap < 0 then bp lp rBp else bp (min lp cap) rBp + bp (pos (lp - cap)) 2200
  match acq with
  | none =>
    let (rBp, cap) := nlEvCohort yr Y.evBp hydrogen yr
    monthGross rBp cap
  | some (y0, m0, _) =>
    if y0 ≥ yr then
      let (rBp, cap) := nlEvCohort yr Y.evBp hydrogen yr
      monthGross rBp cap
    else
      -- art. 13bis lid 18: 60-month lock runs from the 1st day of the month following first admission (y0, m0),
      -- covering months where `(yr - y0) * 12 + (m - m0) ≤ 60`.
      let sum12 := ((List.range 12).map (fun (k : Nat) =>
        let m : Int := Int.ofNat k + 1
        let elapsed := (yr - y0) * 12 + (m - m0)
        let (rBp, cap) := if elapsed ≤ 60 then nlEvCohort yr Y.evBp hydrogen y0 else nlEvCohort yr Y.evBp hydrogen yr
        monthGross rBp cap)).foldl (· + ·) 0
      sum12 / 12

def bijtelling (Y : Yr) (a : Json) : Int :=
  let lp := TaxKernel.K.«carListPrice».int a
  if lp ≤ 0 || (TaxKernel.K.«carPrivateKm».has a && TaxKernel.K.«carPrivateKm».int a ≤ 500) then 0 else
  let fuel := TaxKernel.K.«carFuelType».str a
  let hydrogen := fuel == "hydrogen"
  let ev := fuel == "electric" || hydrogen || (TaxKernel.K.«carCo2».has a && TaxKernel.K.«carCo2».int a == 0)
  let acq := if TaxKernel.K.«carAcquiredDate».has a then parseIsoDate (TaxKernel.K.«carAcquiredDate».str a) else none
  let yr : Int := Int.ofNat Y.y
  let gross :=
    match acq with
    | some (y0, m0, _) =>
      -- art. 13bis lid 1b: > 15 years since first admission -> 35 %
      let full15 := y0 + 15 < yr || (y0 + 15 == yr && m0 == 1)
      if full15 then bp lp 3500
      else if y0 + 15 == yr then
        -- transitions to > 15 years after month m0
        let oldMonths : Int := 12 - m0
        let preRate := if y0 ≤ 2016 then 2500 else 2200
        let baseNonEv := (m0 * bp lp preRate + oldMonths * bp lp 3500) / 12
        if ev then (m0 * nlEvAnnual Y lp hydrogen acq + oldMonths * bp lp 3500) / 12 else baseNonEv
      else if ev then nlEvAnnual Y lp hydrogen acq
      -- art. 36c lid 1: first admission on or before 31 December 2016 (and ≤ 15 years old) -> 25 %
      else if y0 ≤ 2016 then bp lp 2500
      else bp lp 2200
    | none =>
      if ev then nlEvAnnual Y lp hydrogen none else bp lp 2200
  pos (gross - pos (TaxKernel.K.«carEmployeeContribution».int a))

def carCharges (Y : Yr) (soc : List Family) (args : List String) (g : CanonGlobal) : List Charge :=
  let h := hh g
  let xs := (adults g).zipIdx.filter (fun (a, _) => TaxKernel.K.«carListPrice».has a)
  if xs.isEmpty then [] else
  let h' := xs.foldl (fun acc (a, i) => addAdult acc i "wages" (bijtelling Y a)) h
  let tot := isum (xs.map (fun (a, _) => bijtelling Y a))
  -- Wfsv16(1),2025/2026: "het loon en de gage overeenkomstig de Wet op de
  -- loonbelasting 1964" includes WetLB13bis(1) private-use remuneration.
  -- Arts27/36 charge the applicable premiums on that same wage; existing
  -- insurance, fund selection, AOW exclusion, assessed Whk and annual cap apply.
  -- Reassess each adult's employer base once, including Zvw, then take the
  -- marginal charge. This also covers a car-only insured remuneration profile.
  -- Dated official bodies, annual publications and SHA256: ownnlb/X0205d793_law.json.
  -- https://wetten.overheid.nl/BWBR0017745/2025-01-01 and /2026-01-01.
  let g' : CanonGlobal := { g with household := { g.household with
    adults := g.household.adults.zipIdx.map fun (a, i) =>
      { a with wages := a.wages + bijtelling Y ((adults g).getD i Json.null) } } }
  let before := soc.flatMap (fun f => f.run args g [])
  let employer := (soc.flatMap (fun f => f.run args g' [])).map fun c =>
    -- L057 (reviewer D18): the same premium in the run without the benefit is picked by its typed charge id
    -- (NlGlobal.Social.contribChargeId / whkChargeId) and the typed adult index (D21; payroll: none), not by its printed label
    let old := isum ((before.filter (fun b => b.chargeId.isSome && b.chargeId == c.chargeId && b.adult == c.adult)).map (·.due))
    flatCharge c.oecd (c.tax ++ " op bijtelling") (c.due - old) (base := tot)
      (event := c.event) (level := c.level) (bearer := c.bearer)
      (statute := c.statute ++ "; Wfsv16(1),WetLB13bis(1): taxable private-use car benefit in the same employer premium base")
  -- WetLB13bis(1), WetIB3.145,8.3-8.6, Wfsv8(1),(3), both2025/2026:
  -- "premie-inkomen ... het belastbare inkomen uit werk en woning".
  -- The recognised car wage changes income tax and national insurance under
  -- their own credit allocations; keep each adjustment in its statutory head.
  -- Zvw43(5): "verminderd met het loon, bedoeld in artikel 42". Exclude the
  -- counterfactual personal Zvw here: personalZvwCharges handles that ceiling.
  -- Existing car valuation, insurance profile and annual figures are retained.
  -- Netherlands national; dated official URLs, hashes, original words and
  -- conditions: ownnlb/X87376726_headallocation_law.json and its source manifests.
  let pj := Y.pit args h
  let pj' := Y.pit args h'
  let cents := fun (j : Json) (k : String) =>
    match j.getObjValD k with
    | .num n => n.mantissa * 100 / (10 : Int) ^ n.exponent
    | _ => (0 : Int)
  let premNet := fun j => cents j "employeeSocial" - cents (jv j TaxKernel.K.«detail».name) "zvwBijdrage"
  let dp := numToInt ⟨premNet pj', 2⟩ - numToInt ⟨premNet pj, 2⟩
  [flatCharge .pit "Inkomstenbelasting: bijtelling auto van de zaak" (jsonIncomeTax pj' - jsonIncomeTax pj) (base := tot)
     (statute := "Wet LB1964 art.13bis; WetIB2001 arts.3.145,8.3: taxable current car wage and income-tax credit allocation"),
   flatCharge .sscEmployee "Premies volksverzekeringen: bijtelling auto van de zaak" dp (base := tot) (level := .social)
     (statute := "Wfsv8(1),(3); WetIB8.4-8.6: national-insurance base, ceiling and credit allocation; personal Zvw adjustment computed separately under Zvw43(5)")]
    ++ employer.filter (fun c => c.due != 0)

/-! ## Pensioen in eigen beheer: afkoop -/
def pebCharges (Y : Yr) (args : List String) (g : CanonGlobal) : List Charge :=
  let h := hh g
  let xs := (adults g).zipIdx.filter (fun (a, _) => TaxKernel.K.«pensionSurrenderLumpSum».has a)
  if xs.isEmpty then [] else
  let h' := xs.foldl (fun acc (a, i) => addAdult acc i "pension" (pos (TaxKernel.K.«pensionSurrenderLumpSum».int a))) h
  let tot := isum (xs.map (fun (a, _) => pos (TaxKernel.K.«pensionSurrenderLumpSum».int a)))
  [flatCharge .pit "Inkomstenbelasting: afkoop pensioenaanspraak" (taxPrem (Y.pit args h') - taxPrem (Y.pit args h)) (base := tot)
     (statute := "Wet LB 1964 art. 19b (loon)"),
   flatCharge .pit "Revisierente" (bp tot 2000) (base := tot) (statute := "AWR art. 30i (20 %)")]

/-! ## Ontslagvergoeding naar eigen vennootschap (stamrecht) -/
def sevCharges (Y : Yr) (soc : List Family) (args : List String) (g : CanonGlobal) : List Charge :=
  let h := hh g
  let xs := (adults g).zipIdx.filter (fun (a, _) => formerPayOn g a)
  if xs.isEmpty then [] else
  -- Wet IB art.8.1(1)(e), 2025/2026: "met tegenwoordige arbeid is genoten";
  -- art.8.11(1): "De arbeidskorting geldt ... die arbeidsinkomen geniet".
  -- Genuine former-employment severance is Box 1 income, not arbeidsinkomen.
  -- The existing pension field carries non-current Box 1 pay internally;
  -- its individual Zvw contribution is excluded by taxPrem below.
  -- 2025 https://wetten.overheid.nl/jci1.3:c:BWBR0011353&g=2025-07-01
  -- nl/law/ib2001_g2025.html SHA25602dd013826869b6940ec4adb7a2a330079fb5252a90d032d6578eb88be8e8f3c
  -- 2026 https://wetten.overheid.nl/BWBR0011353/2026-01-01
  -- y2026/research/src/nl/wetib-2.10-2026.html SHA256e51ffd0438652c4d22aa7007564693dac6c927d1ce356701fe68bf896c3a6786
  -- Wfsv art.8(1),(3), 2025/2026: "het belastbare inkomen uit werk en woning";
  -- ceiling: "het als eerste vermelde bedrag in kolom II van de tarieftabel".
  -- The dated official Wfsv copies/hashes are recorded below at art.16.
  let h' := xs.foldl (fun acc (a, i) => addAdult acc i "pension" (formerPay g a)) h
  let pj := Y.pit args h
  let pj' := Y.pit args h'
  let dt := jsonIncomeTax pj' - jsonIncomeTax pj
  -- Preserve cents until the individual Zvw component has been removed;
  -- rounding both components first can add a unit above Wfsv art.8(3)'s ceiling.
  let cents := fun (j : Json) (k : String) =>
    match j.getObjValD k with
    | .num n => n.mantissa * 100 / (10 : Int) ^ n.exponent
    | _ => (0 : Int)
  let premNet := fun j => cents j "employeeSocial" - cents (jv j TaxKernel.K.«detail».name) "zvwBijdrage"
  let dp := numToInt ⟨premNet pj' - premNet pj, 2⟩
  let tot := isum (xs.map (fun (a, _) => formerPay g a))
  [flatCharge .pit "Loonbelasting/inkomstenbelasting: ontslagvergoeding" dt
     (base := tot)
     (statute := "Wet LB 1964 art.10; Wet IB 2001 art.8.1(1)(e),8.11: genuine former-employment pay excluded from arbeidsinkomen"),
   flatCharge .sscEmployee "Premies volksverzekeringen: ontslagvergoeding" dp
     (base := tot) (level := .social)
     (statute := "Wfsv art.8(1),(3): Box 1 assessment income and annual national-insurance ceiling; Wet IB art.8.1(1)(e),8.11")]
  -- Wfsv art.16(2)(a), 2025/2026: "Tot het loon behoren niet ... hetgeen uit
  -- een vroegere dienstbetrekking ... wordt genoten", with listed exceptions
  -- for employee-insurance benefits, wachtgeld and Toeslagenwet payments.
  -- This input denotes genuine ordinary severance, not those benefits or a
  -- current-employment component. Wk art.1.10(1) surcharge follows Aof.
  -- https://wetten.overheid.nl/BWBR0017745/2025-01-01
  -- ownnl/age_rule_wfsv_2025-01-01.html SHA25659b4fa26ce46d43ba855e8a3a14124fb1a1caf2013a4aa0fce7b7c4dd54aec6c
  -- https://wetten.overheid.nl/BWBR0017745/2026-01-01
  -- owners/NL/wfsv-2026.html SHA256b15ee46d10d89fe71da0793f7be60f7503841c79dcf62deed73cb9e173154c99
  -- Wk1.10 official2025/2026 copies and hashes: Social.lean age-rule comment.
  -- Zvw remains the year's existing employer charge, marginal to ordinary wages.
  ++ (let d := isum (xs.map fun (a, _) =>
        -- Zvw42(5),43(3),2025/2026: one annual ceiling also covers the
        -- WetLB13bis car pay already charged by carCharges above.
        let prior := TaxKernel.K.«wages».int a + bijtelling Y a
        Y.zvwEr.amount (prior + formerPay g a) - Y.zvwEr.amount prior)
      [flatCharge .sscEmployer "Werkgeverspremies op ontslagvergoeding" d (level := .social) (bearer := .employer)
         (statute := "Wfsv art.16(2)(a): ordinary former-employment severance excluded from employee-insurance wages; Wet kinderopvang art.1.10(1): surcharge follows Aof; Zvw art.42-43: existing employer contribution and ceiling retained")])

/-- Zvw43(5),2025/2026: "verminderd met het loon, bedoeld in artikel 42".
Ordinary employer-covered former pay and private-use car remuneration consume
annual room for personal pension/business contributions. They are not themselves
personal contribution income,43(2)(a)(1). Reassess only this component with both
employer bases together; keep its existing insurance/profile and refund rules.
National Netherlands; dated official URLs, original words and SHA256:
ownnlb/pension_severance_zvw_law.json, ownnl/X14_refund_law.json.
https://wetten.overheid.nl/BWBR0018450/2025-01-01 and /2026-01-01. -/
def personalZvwCharges (Y : Yr) (args : List String) (g : CanonGlobal) : List Charge :=
  let xs := (adults g).zipIdx.filter (fun (a, _) =>
    formerPay g a > 0 || bijtelling Y a > 0)
  if xs.isEmpty then [] else
  let h := hh g
  let h' := xs.foldl (fun acc (a, i) =>
    addAdult acc i "wages" (formerPay g a + bijtelling Y a)) h
  let cents := fun (j : Json) =>
    match (jv j TaxKernel.K.«detail».name).getObjValD TaxKernel.K.«zvwBijdrage».name with
    | .num n => n.mantissa * 100 / (10 : Int) ^ n.exponent
    | _ => (0 : Int)
  let delta := numToInt ⟨cents (Y.pit args h') - cents (Y.pit args h), 2⟩
  if delta == 0 then [] else
  [flatCharge .sscEmployee "Persoonlijke Zvw: gezamenlijke jaargrens" delta
    (level := .social)
    (statute := "Zvw43(2)(a)(1),43(3),(5),50: employer-covered severance and taxable car pay reduce the remaining annual personal contribution base; existing withholding refund profile retained")]

/-! ## Erfbelasting adjustments -/
def trKeys : List String := ["natuurschoonwetValue", "paperGiftClaim", "maritalCommunityValue"]
def transfersX (g : CanonGlobal) : List (Transfer × Json) :=
  let rs := (TaxKernel.K.«transfers».arr g.raw).toList
  g.transfers.zipIdx.map (fun (t, i) => (t, rs.getD i Json.null))
def trOverride (g : CanonGlobal) : Bool := (transfersX g).any (fun (_, r) => anyKey r trKeys)
def trValue (t : Transfer) (r : Json) : Int :=
  let v0 := if TaxKernel.K.«maritalCommunityValue».has r then
      bp (bp (TaxKernel.K.«maritalCommunityValue».int r) (TaxKernel.K.«deceasedShareBp».int r)) (if TaxKernel.K.«heirShareBp».has r then TaxKernel.K.«heirShareBp».int r else 10000)
    else t.value
  let nsw := min v0 (pos (TaxKernel.K.«natuurschoonwetValue».int r))
  let v1 := v0 - (if TaxKernel.K.«nswOpenToPublic».bool r then nsw else nsw * 2 / 3)
  let paper := pos (TaxKernel.K.«paperGiftClaim».int r)
  v1 + (if paper > 0 && TaxKernel.K.«paperGiftInterestBp».int r < 600 then paper else 0)
def trG (g : CanonGlobal) : CanonGlobal :=
  { g with transfers := (transfersX g).map (fun (t, r) => if anyKey r trKeys then { t with value := trValue t r } else t) }

/-! ## Vennootschapsbelasting adjustments -/
def coJ (g : CanonGlobal) : Json := jv g.raw TaxKernel.K.«company».name
def ctKeys : List String := ["fiscalEbitda", "deemedInterestDeduction"]
def ctOverride (g : CanonGlobal) : Bool := g.entity == .company && anyKey (coJ g) ctKeys
def ctG (g : CanonGlobal) : CanonGlobal :=
  let j := coJ g
  let lim := max (bp (TaxKernel.K.«fiscalEbitda».int j) 2450) (if TaxKernel.K.«realEstateLettingEntity».bool j && !TaxKernel.K.«pre2025InterestThresholdRule».bool j then 0 else 1000000)
  let disallow := if TaxKernel.K.«fiscalEbitda».has j then pos (g.company.interestExpense - lim) else 0
  let deemed := if TaxKernel.K.«correspondingInclusionAbroad».bool j || TaxKernel.K.«pre2022InformalCapitalRule».bool j || lawBeforeD g "2022-01-01" then pos (TaxKernel.K.«deemedInterestDeduction».int j) else 0
  { g with company := { g.company with addBacks := g.company.addBacks + disallow, profit := g.company.profit - deemed } }

/-! ## Overdrachtsbelasting exemptions -/
def wbrKeys : List String := ["transferTaxExemption"]
def wbrOverride (g : CanonGlobal) : Bool := ((TaxKernel.K.«purchases».arr g.raw).toList).any (fun r => TaxKernel.K.«transferTaxExemption».has r)
def wbrG (g : CanonGlobal) : CanonGlobal :=
  let rs := (TaxKernel.K.«purchases».arr g.raw).toList
  { g with purchases := (g.purchases.zipIdx.filter (fun (_, i) =>
      let r := rs.getD i Json.null
      !(TaxKernel.K.«transferTaxExemption».has r && TaxKernel.K.«exemptionConditionsMet».bool r))).map (·.1) }

/-! ## Assembly -/
def unlessF (f : Family) (p : CanonGlobal → Bool) (alt : List String → CanonGlobal → List Charge → List Charge) : Family :=
  { f with run := fun args g prev => if p g then alt args g prev else f.run args g prev }
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem unlessF_off (f : Family) (p : CanonGlobal → Bool)
    (alt : List String → CanonGlobal → List Charge → List Charge) (args : List String) (g : CanonGlobal)
    (prev : List Charge) (h : p g = false) : (unlessF f p alt).run args g prev = f.run args g prev := by
  simp [unlessF, h]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L005 witness: the hypothesis `p g = false` is satisfiable (any predicate that is false on a household line). -/
example : ∃ (p : CanonGlobal → Bool) (g : CanonGlobal), p g = false :=
  ⟨fun g => g.entity == .company, { id := "w", household := { id := "w" } }, by decide⟩

def overrideF (f : Family) : Family :=
  if (f.id == some NlGlobal.FamilyIds.fam4300Erfbelasting) then unlessF f trOverride (fun args g prev => f.run args (trG g) prev)
  else if (f.id == some NlGlobal.FamilyIds.fam1200Vennootschapsbelasting) then unlessF f ctOverride (fun args g prev => f.run args (ctG g) prev)
  else if (f.id == some NlGlobal.FamilyIds.fam4400TransferDuties) then unlessF f wbrOverride (fun args g prev => f.run args (wbrG g) prev)
  else f

def extraFamily (Y : Yr) (soc : List Family) : Family :=
  { name := "1100 optional inputs (eigen woning, peildatum, auto van de zaak, pensioen)", covers := [],
    run := fun args g _ => if g.entity == .company then [] else
      homeCharges Y args g ++ arbCharges Y args g ++ carCharges Y soc args g ++ pebCharges Y args g ++ sevCharges Y soc args g ++ personalZvwCharges Y args g }

def wrap (Y : Yr) (m : GlobalModel) : GlobalModel :=
  { m with
      route := fun g =>
        let c := m.route g
        let xs := (adults g).zipIdx.filter (fun (a, _) => formerPayOn g a)
        let h' := xs.foldl (fun acc (a, i) => addAdult acc i "wages" (formerPay g a)) c.raw
        { c with raw := c.raw.setObjVal! TaxKernel.K.«_assessedSeveranceHousehold».name (if xs.isEmpty then Json.null else h') },
      pit := fun args c =>
        let pj := m.pit args c
        match parseCanon (c.raw.getObjValD TaxKernel.K.«_assessedSeveranceHousehold».name) with
        | .error _ => pj
        | .ok adj =>
          let adjusted := m.pit args { adj with id := c.id, year := c.year }
          pj.setObjVal! TaxKernel.K.«benefits».name (toJson (TaxKernel.K.«benefits».int adjusted)),
      families := m.families.map overrideF ++ [extraFamily Y (m.families.filter ((·.id == some NlGlobal.FamilyIds.fam22003000EmployerContributions)))] }

def model25 : GlobalModel := wrap y25 NlGlobal.model
def model26 : GlobalModel := wrap y26 NlGlobal.Y2026.model
def dated : DatedModel := { base := model25, years := [model26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard forfait y25 400000 == 1400
#guard forfait y25 1430000 == 7005
#guard forfait y26 1350000 == 4725
#guard bijtelling y25 (Json.mkObj [("carListPrice", toJson (50000 : Int)), ("carFuelType", Json.str "electric")]) == 9500

end NlGlobal.Cover


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : NlGlobal.Cover.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : NlGlobal.Cover.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : NlGlobal.Cover.bp 10000 1 = 1 := by decide
-- B1 helper tests: end
