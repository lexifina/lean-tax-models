import CoGlobal.Y2026.Pit.Params

-- Copied from the vendored 1.x `CoTax/Basic.lean` by y2026/tools/pit_copy.py (namespace CoTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Colombia 2025: impuesto sobre la renta of a resident individual (cédula general, pensiones, dividendos)

Unit: the individual (ET art. 7: "Las personas naturales ... son contribuyentes"; spouses are taxed separately).
Steps (ET art. 330-336, 241, 242, 254-1):
1. cédula general: labour income (wages; self-employment as rentas de trabajo no laborales) + capital income
   (interest, rent), less INCR = mandatory pension and health contributions (art. 55, 56);
2. less exempt income and deductions limited to 40 % and 1.340 UVT (art. 336 num. 3): the 25 % labour exemption
   (art. 206 num. 10, max 790 UVT) and the dependants' deduction (art. 387: 10 % of gross labour income, max
   32 UVT a month); plus 72 UVT per dependant (max 4) outside the limit (art. 336 num. 3 inc. 2);
3. cédula de pensiones: pensions less the monthly 1.000 UVT exemption (art. 206 num. 5, 337);
4. cédula de dividendos: dividends from profits taxed at company level (art. 242 inc. 1, 331);
5. art. 241 table on the sum (art. 331), less the dividend discount of art. 254-1.
W5 pattern A (2026-11-20; input `"w5Contrib": false` restores the earlier outputs; not applied with `--oecd`):
* pension rate 16 % from 2008 (Decreto 4982 de 2007 art. 1, D.O. 46.854: "la tasa de cotización al Sistema General
  de Pensiones será del 16% del ingreso base de cotización"), employee 25 % (Ley 797 de 2003 art. 7, Ley 100 art. 20:
  "Los empleadores pagarán el 75% de la cotización total y los trabajadores el 25% restante") = 4 %;
* base capped at 25 SMMLV (Ley 797 art. 5, Ley 100 art. 18: "El límite de la base de cotización será de veinticinco
  (25) salarios mínimos"), for pension and health ("las cotizaciones al sistema de salud se hagan sobre la misma base");
* Fondo de Solidaridad Pensional (Ley 797 art. 7 last para. and art. 8, Ley 100 art. 27): 1 % from 4 SMMLV, plus 0.2 /
  0.4 / 0.6 / 0.8 / 1 % from 16 / 17 / 18 / 19 / 20 SMMLV; part of the mandatory pension contribution, so INCR (art. 55);
* SMMLV 2025 = 1.423.500 (Decreto 1572 de 2024 art. 1, D.O. 52.980; repealed for 2026 by Decreto 1469 de 2025).
Texts: Global law `colombia/act/2003/reforma-pensional` (Ley 797 as in force to 2025-12-31); decrees from the
Colpensiones normogram (official, `co/law/w5/`). Ley 2381 de 2024 (art. 94: from 1 July 2025) has its own FSP rules:
not applied (its articles are not in the Global law copy; entry into force in 2025 not established here). The 1-SMMLV
floor of art. 18 and the PILA rounding to the hundred pesos are not applied (monthly amounts rounded to the peso).
Children count as dependants for the parent with the larger labour income (the statute lets one taxpayer claim each
dependant; the model's choice is stated in `detail.dependantsClaimedBy`).
-/

namespace CoTax26
open TaxKernel

def u (n : Int) : Int := n * uvt
-- Y2026 (builder 2): UVT conversions at the line's tax year
def uY (y : Nat) (n : Int) : Int := n * uvtFor y

/-- Art. 241 tax in pesos on a base in pesos: the printed table with thresholds and fixed amounts converted at the UVT
(the statute writes "Base Gravable en UVT"; exact rational arithmetic, rounded half-up to the peso at the end). -/
def art241Pesos : List CumRow := art241.map fun r => { r with lo := u r.lo, base := u r.base }
def tax241 (base : Int) : Int := divR .halfUp (cumTicks art241Pesos base) BP
-- Y2026 (builder 2)
def art241PesosY (y : Nat) : List CumRow := art241.map fun r => { r with lo := uY y r.lo, base := uY y r.base }
/-- ET art.241, current DIAN compilation and Ley2010/2019 art.34 original table image read26November2026:
"Rangos en UVT / Desde / hasta": 0 to1090; >1090 to1700; >1700 to4100; >4100 to8670;
>8670 to18970; >18970 to31000; >31000 en adelante. An exact upper endpoint belongs to its preceding row.
https://normograma.dian.gov.co/dian/compilacion/docs/graficas/ley_2010_2019_obj_1.gif
ImageSHA256 dbd5a0e1f6fc32dfd26248b2c4a157b77cab915b8f16803e8cfae1b1df27c375.
2026 UVT: Res.DIAN000238/2025 art.1: "cincuenta y dos mil trescientos setenta y cuatro pesos ($52.374)",
"que regira durante el ano2026". Exact rational pre-declaration COP calculation retained; declaration
and UVT absolute-value approximations under ET868 require separate integration. Older year behavior retained. -/
def tax241Y (y : Nat) (base : Int) : Int :=
  let rows := art241PesosY y
  let applicable := if y = 2026 then rows.filter (fun r => r.lo == 0 || decide (r.lo < base)) else rows
  divR .halfUp (cumTicks applicable base) BP

/-- Employee contributions on a wage (pesos): pension 3,875 % (Ley 100 art. 20 as read), health 4 % (art. 204).
No ceiling/floor applied: the 25-SMMLV cap and 1-SMMLV floor (art. 18) and the solidarity fund (art. 20, 27) need the
2025 SMMLV, not reached. -/
def pensionContribAt (rateTenthBp : Int) (w : Int) : Int := divR .halfUp (pos w * rateTenthBp) 100000
def pensionContrib (w : Int) : Int := pensionContribAt pensionRateEmployeeTenthBp w

/-- OECD Taxing Wages convention (`--oecd`; Taxing Wages 2025, Part II, Colombia chapter): health and pension
contributions "are not classified as taxes but as a NTCP since more than 50% goes to private sector", while "the
employee's contributions to pensions and health are included in the model as non-taxable income": employeeSocial = 0,
the contributions still excluded from income; and the chapter's employee pension rate "4.0% of the employee's monthly
earnings" (16 % x 25 %, the 2008 one-point increase that the model's statute reading lacks). -/
def oecdPensionTenthBp : Int := 4000
def healthContrib (w : Int) : Int := divR .halfUp (pos w * healthRateEmployee) BP

/-! ### W5 pattern A: 16 % pension rate, 25-SMMLV cap, Fondo de Solidaridad Pensional -/
def smmlv2025 : Int := 1423500
/-- FSP rate in tenths of a basis point for a monthly base `ibc` (Ley 797 arts. 7-8). -/
def fspTenthBp (ibc : Int) : Int :=
  (if ibc ≥ 4 * smmlv2025 then 1000 else 0) +
  (if ibc ≥ 20 * smmlv2025 then 1000 else if ibc ≥ 19 * smmlv2025 then 800 else if ibc ≥ 18 * smmlv2025 then 600
   else if ibc ≥ 17 * smmlv2025 then 400 else if ibc ≥ 16 * smmlv2025 then 200 else 0)
/-- Annual (pension incl. FSP, health) of a wage, monthly base = wage / 12 capped at 25 SMMLV. -/
def w5Contribs (w : Int) : Int × Int :=
  let ibc := min (pos w / 12) (25 * smmlv2025)
  (12 * divR .halfUp (ibc * (4000 + fspTenthBp ibc)) 100000, 12 * divR .halfUp (ibc * healthRateEmployee) BP)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard fspTenthBp (4 * smmlv2025) = 1000 ∧ fspTenthBp (16 * smmlv2025) = 1200 ∧ fspTenthBp (25 * smmlv2025) = 2000
#guard (w5Contribs (12 * 1000000)).1 = 12 * 40000 ∧ (w5Contribs (12 * 100000000)).1 = 12 * 2135250

structure Person where
  incr : Int
  grossGeneral : Int
  exempt25 : Int
  depDed : Int
  limited : Int
  depExtra : Int
  general : Int
  pension : Int
  dividends : Int
  tax : Int
  divDiscount : Int
  social : Int
  deriving Repr

def person (pRate : Int) (wage se interest rent pension dividends : Int) (deps : Nat) (w5 : Bool := false) (y : Nat := 2025) : Person :=
  -- Y2026 (builder 2): `y` = the line's tax year (UVT)
  let pc := if w5 then (w5Contribs wage).1 else pensionContribAt pRate wage
  let hc := if w5 then (w5Contribs wage).2 else healthContrib wage
  let incr := pc + hc
  let labour := pos wage + pos se
  let gross := labour + pos interest + pos rent
  let afterIncr := pos (gross - incr)
  let depDed := if deps > 0 && wage > 0 then min (divR .down (pos wage * depRate) BP) (12 * uY y depCapUVTMonth) else 0
  let labourNet := pos (labour - incr - depDed)
  let ex25 := min (divR .down (labourNet * exempt25Rate) BP) (uY y exempt25CapUVT)
  let limit := min (divR .down (afterIncr * limitRate) BP) (uY y limitCapUVT)
  let limited := min (ex25 + depDed) limit
  let depExtra := if wage > 0 then uY y depExtraUVT * (min deps depExtraMax : Nat) else 0
  let general := pos (afterIncr - limited - depExtra)
  let pens := pos (pension - 12 * uY y pensionExemptUVTMonth)
  let divs := pos dividends
  let base := general + pens + divs
  let t := tax241Y y base
  let disc := if divs > uY y divDiscountFromUVT then divR .halfUp ((divs - uY y divDiscountFromUVT) * divDiscountRate) BP else 0
  let social := incr + divR .halfUp (pos pension * healthRatePensioner) BP
  { incr, grossGeneral := gross, exempt25 := ex25, depDed, limited, depExtra, general, pension := pens,
    dividends := divs, tax := pos (t - min disc t), divDiscount := min disc t, social }

def out (args : List String) (c : HouseholdLine) : Out :=
  let oecd := args.contains "--oecd"
  let pRate := if oecd then oecdPensionTenthBp else pensionRateEmployeeTenthBp
  let w5 := !oecd && (c.bool? "w5Contrib").getD true
  let n := c.adults.length
  let sh := fun (x : Int) => if n == 2 then [half1 x, half2 x] else [x]
  let deps := c.childrenUnder (depChildMaxAge + 1)
  -- dependants claimed by the adult with the larger wage (first adult on a tie)
  let claimant : Nat := match c.adults with
    | [a, b] => if b.wages > a.wages then 1 else 0
    | _ => 0
  let rows := (((c.adults.zip (sh c.interest)).zip (sh c.rentalIncome)).zip (sh c.dividends))
  let ps := (rows.zipIdx).map fun ((((a, i), r), d), k) =>
    person pRate a.wages a.selfEmployment i r a.pension d (if k == claimant then deps else 0) w5 c.year
  let tax := sumInts (ps.map (·.tax))
  let unsup :=
    (if w5 then ["contributions: the 1-SMMLV minimum base (Ley 100 art. 18) and PILA rounding not applied; Ley 2381 de 2024 FSP rules not applied"] else
    ["solidarity pension fund (Ley 100 art. 20, 27: 1 % from 4 SMMLV) and the 25-SMMLV contribution cap: 2025 SMMLV not reached",
     "pension contribution at 25 % of 15,5 % (Ley 100 art. 20 as read); the 2008 one-point increase decree was not reached"]) ++
    (if c.interest != 0 then ["interest: componente inflacionario (ET art. 38-41) not deducted"] else []) ++
    (if c.rentalIncome != 0 then ["rentalIncome: costs and expenses (ET art. 336 num. 4) unknown; gross rent taxed"] else []) ++
    (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: taken as rentas de trabajo no laborales with the 25 % exemption (art. 206 par. 5); contributions of independents (40 % IBC) not modelled"] else []) ++
    (if c.capitalGains != 0 then ["capitalGains: listed shares below 3 % of a company are not income (ET art. 36-1); taken as 0"] else []) ++
    (if c.charitable != 0 || c.pensionContributions != 0 then ["charitable/pensionContributions: ET art. 126-1, 257 not modelled"] else []) ++
    -- Y2026 (builder 2)
    (if c.year = 2026 then ["año gravable 2026: UVT 52.374 (Res. DIAN 000238 de 2025); ET art.241 tariff and 2026 UVT independently read from current DIAN compilation, Ley2010/2019 art.34 table and Res.DIAN000238/2025 art.1; exact upper endpoints assigned to preceding tariff row; remaining allowances/base qualifications require separate review; exact rational COP before declaration rounding under ET868; SMMLV 2026 not read: FSP thresholds and the 25-SMMLV cap at the 2025 SMMLV"] else []) ++
    ["ET art. 336 num. 5 (1 % of e-invoiced purchases, max 240 UVT) not modelled",
     "subsidio familiar (cajas de compensación; regional cuota monetaria) not modelled"] ++
    (if oecd then ["--oecd: OECD Taxing Wages conventions (contributions as NTCP: employeeSocial 0; employee pension 4 %)"] else [])
  Out.make c "CO" "COP" tax (employeeSocial := if oecd then 0 else sumInts (ps.map (·.social)))
    (detail := [Out.d "taxableIncome" (sumInts (ps.map fun p => p.general + p.pension + p.dividends)),
                Out.d "rentaLiquidaCedulaGeneral" (sumInts (ps.map (·.general))),
                Out.d "incr" (sumInts (ps.map (·.incr))),
                Out.d "exempt25" (sumInts (ps.map (·.exempt25))),
                Out.d "dependantsDeduction" (sumInts (ps.map (·.depDed))),
                Out.d "dependantsExtra72UVT" (sumInts (ps.map (·.depExtra))),
                Out.d "limitedExemptAndDeductions" (sumInts (ps.map (·.limited))),
                Out.d "dividendDiscount" (sumInts (ps.map (·.divDiscount))),
                Out.d "dependantsClaimedBy" (claimant + 1), Out.d "uvt" (uvtFor c.year)])
    (unsupported := unsup)

def country : Country :=
  { code := "CO", name := "Colombia (impuesto sobre la renta, personas naturales residentes)", currency := "COP",
    year := "2025", compute := out [], computeWith := out }

end CoTax26

-- B4 unit-scaled statute tests: begin (expected values: arithmetic on the band starts / rates printed in the law and the unit value fixed by the DIAN resolution / decreto supremo, both quoted; not the model's output)
-- provenance: statute (law/et/estatuto_tributario_obj_20.transcription.txt: "ET art. 241 table (image estatuto_tributario_obj_20.gif): 0-1090 0%; >1090-1700 19%; >1700-4100 28% + 116 UVT; >4100-8670 33% + 788 UVT; >8670-18970 35% + 2296 UVT; >18970-31000 37% + 5901 UVT; >31000 39% + 10352 UVT", quoted; unit value law/dian_res_0238_2025.txt: "Fijar en cincuenta y dos mil trescientos setenta y cuatro pesos ($52.374) el valor de la Unidad de Valor Tributario -UVT que regirá durante el año 2026", quoted): the law's row formula at each start x 52,374 pesos - 1 / = / + 1 (an exact upper endpoint stays in its row: "hasta") and 10 % above 31,000 UVT; the tax is within half a peso of the exact amount (ticks = 10,000 x pesos)
#guard (10000 * CoTax26.tax241Y 2026 57087659 - 0).natAbs ≤ 5000
#guard (10000 * CoTax26.tax241Y 2026 57087660 - 0).natAbs ≤ 5000
#guard (10000 * CoTax26.tax241Y 2026 57087661 - 1900).natAbs ≤ 5000
#guard (10000 * CoTax26.tax241Y 2026 89035799 - 60701464100).natAbs ≤ 5000
#guard (10000 * CoTax26.tax241Y 2026 89035800 - 60701466000).natAbs ≤ 5000
#guard (10000 * CoTax26.tax241Y 2026 89035801 - 60753842800).natAbs ≤ 5000
#guard (10000 * CoTax26.tax241Y 2026 214733399 - 412707117200).natAbs ≤ 5000
#guard (10000 * CoTax26.tax241Y 2026 214733400 - 412707120000).natAbs ≤ 5000
#guard (10000 * CoTax26.tax241Y 2026 214733401 - 412707123300).natAbs ≤ 5000
#guard (10000 * CoTax26.tax241Y 2026 454082579 - 1202559410700).natAbs ≤ 5000
#guard (10000 * CoTax26.tax241Y 2026 454082580 - 1202559414000).natAbs ≤ 5000
#guard (10000 * CoTax26.tax241Y 2026 454082581 - 1202507043500).natAbs ≤ 5000
#guard (10000 * CoTax26.tax241Y 2026 993534779 - 3090589736500).natAbs ≤ 5000
#guard (10000 * CoTax26.tax241Y 2026 993534780 - 3090589740000).natAbs ≤ 5000
#guard (10000 * CoTax26.tax241Y 2026 993534781 - 3090589743700).natAbs ≤ 5000
#guard (10000 * CoTax26.tax241Y 2026 1623593999 - 5421808850300).natAbs ≤ 5000
#guard (10000 * CoTax26.tax241Y 2026 1623594000 - 5421808854000).natAbs ≤ 5000
#guard (10000 * CoTax26.tax241Y 2026 1623594001 - 5421756483900).natAbs ≤ 5000
#guard (10000 * CoTax26.tax241Y 2026 1785953400 - 6054958140000).natAbs ≤ 5000
-- B4 unit-scaled statute tests: end

-- B6 statute tests: begin (pesos, tax year 2026, UVT $52.374 (Res. DIAN 000238/2025 art. 1); expected values by arithmetic from the anchored UVT (CoGlobal/Anchors.lean) and ET art. 241; not the model's output)
/- ET art. 241 (UVT): 0 to 1 090: 0 %; > 1 090 to 1 700: 19 % of the excess over 1 090; > 1 700 to 4 100: 28 % of the
   excess over 1 700 + 116 UVT. 1 090 UVT = 57 087 660; 1 700 UVT = 89 035 800; 116 UVT = 6 075 384.
   57 087 660: 0; + 100: 19; 1 400 UVT (73 323 600): 310 x 19 % = 58,9 UVT = 3 084 828,6 -> 3 084 829;
   1 700 UVT (upper endpoint of the 19 % row): 610 x 19 % = 115,9 UVT = 6 070 146,6 -> 6 070 147;
   1 700 UVT + 100: 6 075 384 + 28 = 6 075 412; 3 000 UVT (157 122 000): 6 075 384 + 28 % x 68 086 200 = 25 139 520 -/
-- provenance: statute (ET art. 241 with the 2026 UVT, via anchor anchor_CoTax26_uvtFor_2026)
#guard CoTax26.tax241Y 2026 57087660 == 0
#guard CoTax26.tax241Y 2026 57087760 == 19
#guard CoTax26.tax241Y 2026 73323600 == 3084829
#guard CoTax26.tax241Y 2026 89035800 == 6070147
#guard CoTax26.tax241Y 2026 89035900 == 6075412
#guard CoTax26.tax241Y 2026 157122000 == 25139520
/- The UVT conversion itself (uY): 1 090 UVT = 57 087 660; 1 700 UVT = 89 035 800 pesos in 2026. -/
-- provenance: statute (Res. DIAN 000238/2025 art. 1 UVT $52.374, via anchor anchor_CoTax26_uvtFor_2026)
#guard CoTax26.uY 2026 1090 == 57087660
#guard CoTax26.uY 2026 1700 == 89035800
-- B6 statute tests: end
