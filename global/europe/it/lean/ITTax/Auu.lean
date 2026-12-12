import ITTax.Params
import TaxKernel.WellFormed

/-!
# INPS employee contributions and the assegno unico universale (AUU)

**INPS** (ordinary employee): 9,49 % of pay up to the massimale, plus 1 % on the part above the first pensionable
band (`Params`). Simplifications: the band is applied to the annual total (INPS applies it month by month, 1/12 of
the band, with a year-end equalisation, so the annual result is the same for steady pay); the massimale applies to
workers first insured after 1995 only. In 2025/2026 the household calculation
uses `ITTax.EmployeeScheme.adjustCigs` to keep employee CIGS outside the pension
ceiling; this base schedule remains the starting point for its IVS calculation.

**AUU** (D.Lgs. 230/2021 art. 4): a monthly amount per child set by the family's ISEE. ISEE = ISR / scala
(DPCM 159/2013 art. 2, art. 4, Allegato 1). The contract household has no assets, so the patrimonial part (ISP) is
0, and the ISEE is computed from the 2025 incomes (the real ISEE of 2025 uses the incomes of 2023: art. 4 c. 1
DPCM 159/2013 "secondo anno precedente"). Both choices are the OECD's convention; see FINDINGS.
Tabella 1 uses inclusive ISEE bands in 2022. Later years use an indexed continuous approximation (art. 4 c. 11).
-/

namespace ITTax
open TaxKernel

def inpsContribution : Contribution :=
  { name := "INPS", sched := Schedule.ofList [(0, inpsRate), (inpsBand, inpsRate + inpsExtra)], ceiling := inpsMax,
    round := Rule.unitHalfUp }

-- provenance: property (well-formedness of the parameter record)
theorem inpsContribution_valid : TaxKernel.Contribution.wf inpsContribution = true := by decide

def inps (wages : Int) : Int := if wages ≤ 0 then 0 else inpsContribution.amount wages

/-- JRC CR Italy 2022–25, Table 2.17 «Monthly Minimum ... Employees»: «Min 912.05 985.96
1037.58 1047.55»; §4.2.2 «we apply the minimum contribution on an annual basis».
Comparison mode only: D.L. 463/1983 art. 7(1) governs pension credit, not a universal payroll floor. -/
def comparisonEmployeePay (year : Nat) (wages : Int) : Int :=
  if wages ≤ 0 then wages else
    let monthly : Int := match year with
      | 2022 => 91205 | 2023 => 98596 | 2024 => 103758 | 2025 => 104755 | _ => 0
    max wages (12 * monthly)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard comparisonEmployeePay 2022 0 == 0
#guard comparisonEmployeePay 2025 1257059 == 1257060
#guard comparisonEmployeePay 2025 1257061 == 1257061
#guard comparisonEmployeePay 2026 1257059 == 1257059

/-- INPS by year (`Params.inpsBandY`, `Params.esoneroBp13`): the contribution with that year's band and massimale,
less the IVS exemption for pay of at most 13 × 2.692 (13 × 1.923 for the extra point) a year in 13 equal
instalments, the exemption = pay × (points summed over the 13 periods) / 13, to the cent. -/
def inpsY (y : Nat) (oecd : Bool) (wages : Int) (em : Bool := false) : Int :=
  if wages ≤ 0 then 0
  else if y ≥ 2025 then inps wages
  else
    let c : Contribution := { name := "INPS", sched := Schedule.ofList [(0, inpsRate), (inpsBandY y, inpsRate + inpsExtra)],
                              ceiling := inpsMaxY y, round := Rule.unitHalfUp }
    let gross := c.amount wages
    let ex := if wages ≤ 13 * cuneoCap2692 then
        divR .halfUp (wages * esoneroBp13 y (decide (wages ≤ 13 * cuneoCap1923)) oecd em) (13 * BP) else 0
    gross - ex

/-- A 2022-terms amount pair `(full, floor)` at a 2022-terms ISEE `i` scaled by `s` (the ISEE is `i/s`), as an
exact numerator over `(auuHi - auuLo) * s`. -/
def auuNum (p : Int × Int) (iNum s : Int) : Int :=
  -- amount = full - (full - floor) * clamp((i - lo)/(hi - lo)), with i = iNum / s
  let w := (auuHi - auuLo) * s
  let t := max 0 (min w (iNum - auuLo * s))
  p.1 * w - (p.1 - p.2) * t

/-- D.Lgs. 230/2021 art. 4 cc. 1–3, 8, Tabella 1 (G.U. 3-1-2022), «IMPORTI MENSILI»:
«da 15.000,01 a 15.100»: 174,5 / 84,8 / 84,7 / 29,9. Bands include the upper limit. -/
def auuTable2022 (amounts : Int × Int) (isee : Int) : Int :=
  let width := eur 100
  let upper := auuLo + ((max 0 (isee - auuLo) + width - 1) / width) * width
  10 * divR .halfUp (auuNum amounts upper 1) ((auuHi - auuLo) * 10)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard auuTable2022 auuMinor (eur 15000) == 17500
#guard auuTable2022 auuAdult (eur 15000 + 1) == 8480
#guard auuTable2022 auuThird (eur 15100) == 8470
#guard auuTable2022 auuBothWork (eur 15100 + 1) == 2980
#guard auuTable2022 auuMinor (eur 40000 + 1) == 5000

/-- One family's AUU for the year, cents. `isee` in cents. Children: `ages`; `bothWork`: art. 4 c. 8. -/
def auuYear (ages : List Nat) (isee : Int) (bothWork : Bool) (y : Nat := 2025) (oecd em : Bool := false) : Int :=
  -- 2022-terms ISEE i = isee / F = isee * Fden / Fnum, kept as the fraction iNum / s with s = Fnum
  let fnum := auuFnumY y
  let iNum := isee * auuFden
  let s := fnum
  let w := (auuHi - auuLo) * s
  let minors := ages.filter (· < 18)
  let adults := ages.filter (fun a => 18 ≤ a ∧ a < 21)
  let n := minors.length + adults.length
  let amountNum (amounts : Int × Int) :=
    -- D.Lgs. 230/2021 art. 4 Tabella 1; JRC CR Italy 2022–25 §2.5.18.2 Table 2.12 interpolates instead.
    if y = 2022 && !em then auuTable2022 amounts isee * w else auuNum amounts iNum s
  let perChild (a : Nat) (idx : Nat) : Int :=
    let base := amountNum (if a < 18 then auuMinor else auuAdult)
    -- c. 1: +50 % under one year; and for children aged 1-3 in families with three or more children (ISEE <= 40.000)
    let young := if y < auuYoungFrom then 0 else if a < 1 then base / 2
                 else if a < 3 ∧ n ≥ 3 ∧ iNum ≤ auuHi * s then base / 2 else 0
    let third := if idx ≥ 2 then amountNum auuThird else 0
    let bw := if bothWork ∧ a < 18 then amountNum auuBothWork else 0
    base + young + third + bw
  let eligible := (ages.filter (· < 21))
  let total := (eligible.zipIdx.map fun (a, i) => perChild a i).foldl (· + ·) 0
  -- D.Lgs. 230/2021 arts. 1(1), 4: «beneficio economico attribuito, su base mensile».
  let monthly := divR .halfUp (total * fnum) (w * auuFden)
  monthly * auuMonthsY y (oecd || em)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard auuYear [8] (eur 15050) false 2022 == 174500
#guard auuYear [8] (eur 15050) false 2022 true == 209400
#guard auuYear [8] (eur 15050) false 2022 false true == 209700

/-- JRC J2.0+ IT_2022–IT_2025 isee_it: «(yem - tsceepi_s -tsceesf_s) * 0.2», UpLim «3000#y»;
the ISR has LowLim 0 at household level, not at individual level (DPCM 159/2013 art. 4 comparator). -/
def comparisonWageIsr (netPay : List Int) : Int :=
  pos (netPay.foldl (fun total pay => total + pay - min iseeDipCap (divR .halfUp pay 5)) 0)

/-- D.Lgs. 230/2021 art. 7(2) «sottraendo ... la quota di Reddito di cittadinanza relativa ai figli».
JRC IT_2022–23 bsamm_it/bau_it, zero assets and housing costs, minor dependants and eligible residence:
«1 + (0.4*(nPersInUnit#4-1)) + (0.2*(nPersInUnit#3))», cap «2.1» without disability;
ISEE «9360#y», owner income threshold «6000#y» times scale, positive minimum «480#y»;
«bsamm_s*(dlg01_s/dlg00_s)». Annual cents; this does not establish actual statutory receipt. -/
def comparisonMinorRdcShare (adults minors : Nat) (isee income : Int) : Int :=
  let childWeight : Int := 20 * (minors : Int)
  let scale : Int := min 210 (100 + 40 * ((adults - 1 : Nat) : Int) + childWeight)
  let gap := eur 6000 * scale / 100 - income
  if adults == 0 || minors == 0 || isee > eur 9360 || gap ≤ 0 then 0
  else divR .halfUp (max (eur 480) gap * childWeight) scale

/-- ISEE (cents) from the household's incomes: `incomes` per adult is (reddito for ISEE, employment income,
pension income); children have no income. -/
def isee (adults : List (Int × Int × Int)) (nChildren : Nat) (magB : Int) (year : Nat := 2025)
    (comparisonIncrease : Option Int := none) (comparisonIsr : Option Int := none) : Int :=
  let red := comparisonIsr.getD (adults.foldl (fun acc (r, dip, pen) =>
      let fr := if dip > 0 then min iseeDipCap (dip / 5) else if pen > 0 then min iseePenCap (pen / 5) else 0
      acc + pos (r - fr)) 0)
  let members := adults.length + nChildren
  -- AUU-specific ISEE from 1 January 2026: L.199/2025 art.1(208),
  -- "0,1 ... due figli, 0,25 ... tre figli, 0,40 ... quattro figli e 0,55 ... almeno cinque figli".
  -- https://www.normattiva.it/uri-res/N2Ls?urn:nir:stato:legge:2025-12-30;199~art1!vig=2026-11-26
  -- Official January/November2026 texts agree; applies to the specified family benefits, including AUU.
  -- Earlier years retain DPCM159/2013 Allegato1(a): "0,2 ... tre figli, 0,35 ... quattro figli,
  -- 0,5 ... almeno cinque figli". This remains the current-income, zero-asset household profile.
  let magA : Int := if year = 2026 then
      (if nChildren = 2 then 10 else if nChildren = 3 then 25 else if nChildren = 4 then 40 else if nChildren ≥ 5 then 55 else 0)
    else if nChildren = 3 then 20 else if nChildren = 4 then 35 else if nChildren ≥ 5 then 50 else 0
  let scala := scalaBase members + comparisonIncrease.getD (magA + magB)
  divR .halfUp (red * 100) scala

end ITTax
