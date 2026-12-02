import TrTax.Legacy

/-! # Türkiye 2026: the 1.x wage tax, minimum-wage exemption, premiums, stamp duty and declaration with 2026 values

The 1.x parameters (`TrTax/Params.lean`) are constants without a year, so the 2026 model re-states `TrTax/Basic.lean`
(same steps, same readings R1 and R2) on these 2026 values (research pit and
RESEARCH_ERRATA 2026-11-22):
* GVK m. 103 tariffs for 2026 income: Gelir Vergisi Genel Tebliği (Seri No: 332), RG 31.12.2025 (5. mükerrer):
  "190.000 TL'ye kadar % 15; 400.000 TL'nin 190.000 TL'si için 28.500 TL, fazlası % 20" ...; wages
  "(ücret gelirlerinde 1.500.000 TL'nin 400.000 TL'si için 70.500 TL), fazlası % 27"; 5.300.000 TL fourth band limit.
* Minimum wage 2026: 1 101 TL a day, 33 030 TL a month (Asgari Ücret Tespit Komisyonu Kararı 2025/1, RG 26.12.2025).
* 5510 s. 82 (1) as amended by Kanun 7566 md. 24 (from 1.1.2026): ceiling 9 x the minimum wage (297 270 TL a month).
* Employee premiums: MYÖ 9 % (Kanun 7566 changes only the total and the employer share), GSS 5 % and İSK 1 % (not
  amended by 7566; other acts not checked: B).
* GVK m. 21 rent exemption 58 000 TL (GVGT 332); its loss limit = the wage tariff's third band, 1 500 000 TL; GVK m. 86
  (1) (b) declaration limit = the fourth band, 5 300 000 TL.
* Not re-read for 2026 and kept: stamp duty 7,59 per mille (DVK (1) sayılı tablo IV-1 (b)), the 15 % lump-sum expense
  (GVK m. 74), the GVK m. 23 (18) exemption wording. -/

namespace TrGlobal.Y2026.Pit
open TaxKernel TrTax

def tariffTL26 : Schedule := Schedule.ofList [(0, 1500), (190000, 2000), (400000, 2700), (1000000, 3500), (5300000, 4000)]
def wageTariffTL26 : Schedule := Schedule.ofList [(0, 1500), (190000, 2000), (400000, 2700), (1500000, 3500), (5300000, 4000)]
/- The printed cumulative amounts of GVGT 332 (TL): 28 500 at 190 000, 70 500 at 400 000, 232 500 at 1 000 000 and
1 737 500 at 5 300 000 (general); wages 367 500 at 1 500 000 and 1 697 500 at 5 300 000. -/
#guard tariffTL26.ticks 190000 / BP = 28500 ∧ tariffTL26.ticks 400000 / BP = 70500
#guard tariffTL26.ticks 1000000 / BP = 232500 ∧ tariffTL26.ticks 5300000 / BP = 1737500
#guard wageTariffTL26.ticks 1500000 / BP = 367500 ∧ wageTariffTL26.ticks 5300000 / BP = 1697500
def tariff26 : Schedule := tariffTL26.mapLo (· * KR)
def wageTariff26 : Schedule := wageTariffTL26.mapLo (· * KR)
def minWage26 : Int := 3303000
def ssCeiling26 : Int := minWage26 * 18 / 2
#guard ssCeiling26 = 29727000
def rentExemptTL26 : Int := 58000
def rentExemptLimitTL26 : Int := 1500000
def wageDeclLimitTL26 : Int := 5300000

-- 5510 provisional art. 14(a): eligible SGDP employee share is 30% / 4 = 7.5%; GVK art. 63(2).
def premium26 (g : Int) (employeeRate : Int := rateEmployee) : Int :=
  divR .halfUp (min g ssCeiling26 * employeeRate) BP
def wageT26 (x : Int) : Int := wageTariff26.ticks x / BP
def genT26 (x : Int) : Int := tariff26.ticks x / BP
def mwBase26 : Int := minWage26 - premium26 minWage26

def monthFig26 (w : Int) (m : Int) (housing : Int := 0) (employeeRate : Int := rateEmployee) : Month :=
  let cumBase := fun (k : Int) => (List.range (Int.toNat k)).foldl (fun s (i : Nat) =>
    let month := (i : Int) + 1
    let cash := monthOf w month
    s + (cash + monthOf housing month - premium26 cash employeeRate)) 0
  let cash := monthOf w m
  let g := cash + monthOf housing m
  let p := premium26 cash employeeRate
  let cum := cumBase m
  let prev := cumBase (m - 1)
  let own := wageT26 cum - wageT26 prev
  let mw := wageT26 (m * mwBase26) - wageT26 ((m - 1) * mwBase26)
  { gross := g, prem := p, base := g - p, cum, taxGross := own, exempt := min own mw,
    stamp := divR .halfUp (pos (g - minWage26) * stampNum) stampDen }

def wageYear26 (wTL : Int) (housingTL : Int := 0) (employeeRate : Int := rateEmployee) : WageYear :=
  if wTL ≤ 0 && housingTL ≤ 0 then ⟨0, 0, 0, 0, 0, 0⟩ else
  let w := pos wTL * KR
  let ms := months.map (fun month => monthFig26 w month (housingTL * KR) employeeRate)
  { premiums := sumInts (ms.map (·.prem)), base := sumInts (ms.map (·.base)),
    taxGross := sumInts (ms.map (·.taxGross)), exempt := sumInts (ms.map (·.exempt)),
    tax := sumInts (ms.map fun x => pos (x.taxGross - x.exempt)), stamp := sumInts (ms.map (·.stamp)) }

def rentNet26 (rentTL grossTL : Int) (seFiler : Bool := false) : Int :=
  if rentTL ≤ 0 then 0 else
  let ex := if !seFiler && grossTL ≤ rentExemptLimitTL26 then min rentTL rentExemptTL26 else 0
  let taxable := (rentTL - ex) * KR
  taxable - divR .down (taxable * rentLumpRate) BP

def person26 (wTL seTL rentTL : Int) (housingTL : Int := 0) (employeeRate : Int := rateEmployee) : Person :=
  let wy := wageYear26 wTL housingTL employeeRate
  let gross := wTL + housingTL + seTL + rentTL
  let rn := rentNet26 rentTL gross (seTL != 0)
  let se := pos seTL * KR
  let other := rn + se
  let decl := wy.base > wageDeclLimitTL26 * KR
  let dt := if other ≤ 0 then 0 else
    if decl then pos (genT26 (wy.base + other) - genT26 wy.base) else genT26 other
  { wage := wy, rent := rn, se, wagesDeclared := decl, declTax := dt }

/-- `TrTax.out` with the 2026 person; one more unsupported line names the values kept from 2025. -/
def out26WithHousing (c : Canon) (housingValues : List Int) (employeeRates : List Int := [])
    (rentOwner : Option Nat := none) : Out :=
  let rentShares := TrTax.homeRentalShares c rentOwner
  let ps := (c.adults.zip rentShares).zipIdx.map fun ((a, r), idx) =>
    person26 a.wages a.selfEmployment r (housingValues.getD idx 0) (employeeRates.getD idx rateEmployee)
  let wageTax := sumInts (ps.map (·.wage.tax))
  let decl := sumInts (ps.map (·.declTax))
  let stamp := sumInts (ps.map (·.wage.stamp))
  let prem := sumInts (ps.map (·.wage.premiums))
  let unsup :=
    (if c.interest != 0 then ["interest: final withholding at rates set by presidential decision (GVK geçici 67); not modelled"] else []) ++
    (if c.dividends != 0 then ["dividends: half exempt (GVK art. 22 (3)) with withholding under art. 94 at a rate set by presidential decision not reached; not modelled"] else []) ++
    (if c.capitalGains != 0 then ["capitalGains: listed shares taxed by withholding under GVK geçici 67 at rates set by presidential decision; not modelled"] else []) ++
    (if c.adults.any (·.pension != 0) then ["pension: SGK pension treatment not modelled"] else []) ++
    (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: taken as net income (GVK art. 66-68 expenses unknown); Bağ-Kur premiums (SSK art. 4/1-b) not modelled"] else []) ++
    (if c.charitable != 0 || c.pensionContributions != 0 then ["charitable/pensionContributions: GVK art. 63 (3) and 89 deductions not modelled"] else []) ++
    ["2026: GSS 5 % and İSK 1 % employee rates, stamp duty 7,59 per mille and the GVK m. 23 (18) wording kept from 2025 (not re-read for 2026)"]
  Out.make c "TR" "TRY" (toTL (wageTax + decl)) (surtaxes := [("stampDutyOnWages", toTL stamp)])
    (employeeSocial := toTL prem)
    (detail := TrTax.professionalWithholdingDetail c ++ [Out.d "wageTaxBase" (toTL (sumInts (ps.map (·.wage.base)))),
                Out.d "wageTaxBeforeExemption" (toTL (sumInts (ps.map (·.wage.taxGross)))),
                Out.d "minimumWageExemption" (toTL (sumInts (ps.map (·.wage.exempt)))),
                Out.d "wageTax" (toTL wageTax), Out.d "declaredIncomeTax" (toTL decl),
                Out.d "taxableIncome" (toTL (sumInts (ps.map fun p => p.wage.base + p.rent + p.se))),
                Out.dStr "note" "individual assessment; no child relief: GVK art. 31 has disability amounts only; art. 32 (asgari geçim indirimi) is among the repealed provisions (193-mulga)"])
    (unsupported := unsup)

def out26 (c : Canon) : Out := out26WithHousing c []

def k26 : Country :=
  { TrTax.country with year := "2026", compute := out26, computeWith := fun _ c => out26 c }

def evidence : String :=
  "GVK m. 103 tariffs 2026 (GVGT 332, RG 31.12.2025), minimum wage 33 030 TL (AÜTK 2025/1), 5510 s. 82 ceiling 9 x (Kanun 7566 md. 24), rent exemption 58 000 TL; employee MYÖ 9 % unchanged; GSS 5 %, İSK 1 %, stamp duty 7,59 per mille kept (not re-read); Y2026/Pit.lean"

/- A minimum-wage earner (12 x 33 030 = 396 360 TL): the exemption takes all the wage tax. -/
def hMw : Canon := { id := "a", adults := [{ age := 35, wages := 396360 }] }
#guard (k26.computeWith [] hMw).incomeTax = 0
/- Year boundary: 396 360 TL in 2025 is above the 2025 minimum wage (312 066 TL): wage tax is due. -/
#guard (TrTax.country.computeWith [] hMw).incomeTax > 0
/- Employee premiums 15 % below the ceiling: 59 454 TL in both years. -/
#guard (k26.computeWith [] hMw).employeeSocial = 59454
#guard (TrTax.country.computeWith [] hMw).employeeSocial = 59454
/- Ceiling: 4 000 000 TL a year (333 333 TL a month) is above 9 x 33 030 = 297 270 TL: premiums 15 % x 12 x 297 270 =
535 086 TL in 2026; in 2025 the ceiling is 7,5 x 26 005,50 = 195 041,25: 15 % x 12 x 195 041,25 = 351 074 TL. -/
def hHi : Canon := { id := "a", adults := [{ age := 35, wages := 4000000 }] }
#guard (k26.computeWith [] hHi).employeeSocial = 535086
#guard (TrTax.country.computeWith [] hHi).employeeSocial = 351074
/- Rent exemption: 58 000 TL of rent alone is exempt in 2026 (only 47 000 TL in 2025). -/
def hRent : Canon := { id := "a", adults := [{ age := 60 }], rentalIncome := 58000 }
#guard (k26.computeWith [] hRent).incomeTax = 0
#guard (TrTax.country.computeWith [] hRent).incomeTax > 0
/- General tariff on 1 000 000 TL of self-employment income: 232 500 TL in 2026; 2025: 185 000 + 35 % x 200 000 =
255 000 TL. -/
def hSe : Canon := { id := "a", adults := [{ age := 45, selfEmployment := 1000000 }] }
#guard (k26.computeWith [] hSe).incomeTax = 232500
#guard (TrTax.country.computeWith [] hSe).incomeTax = 255000
/- GVK arts. 21(2), 74(3), 85(2), 103: self-employment return bars residential rent exemption (670 000 TL base),
while standalone residential rent below the art. 103 wage bracket 3 limit keeps the exemption. -/
def hSeRent : Canon := { id := "a", adults := [{ age := 45, selfEmployment := 500000 }], rentalIncome := 200000 }
#guard (k26.computeWith [] hSeRent).incomeTax = 143400
#guard (TrTax.country.computeWith [] hSeRent).incomeTax = 149900
def hRentOnly200k : Canon := { id := "a", adults := [{ age := 45 }], rentalIncome := 200000 }
#guard (k26.computeWith [] hRentOnly200k).incomeTax = 18105

end TrGlobal.Y2026.Pit
