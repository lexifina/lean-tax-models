import TaxKernel.World
import TaxKernel.WellFormed

/-!
# Nicaragua 2025: IR de rentas del trabajo (Ley 822, Ley de Concertacion Tributaria)

Sources (DGI Nicaragua documents, Internet Archive copies: dgi.gob.ni answers "Request Rejected" to scripts and the
Asamblea's Normaweb has no index reachable; not bypassed):
* Ley 822, La Gaceta No. 241 of 17-12-2012 (`dgi.gob.ni/documentos/GACETA_241_Ley_822_Ley_de_Concert._Tributaria.pdf`,
  capture 2013-01-23, sha256 c00a85dfa4136...): art. 21 (deductions: social-security contributions, pension-fund
  contributions, 25 % of education/health/professional expenses capped at C$ 20.000 from 2017), art. 23 (tarifa
  progresiva: 0.01-100.000 0 %; 100.000,01-200.000 15 %; 200.000,01-350.000 C$ 15.000 + 20 %; 350.000,01-500.000
  C$ 45.000 + 25 %; 500.000,01 a mas C$ 82.500 + 30 %, "sobre exceso de").
* Ley 891, La Gaceta No. 240 of 18-12-2014 (capture 2015-04-20, sha256 d5fb156a4233...), Articulo quinto: "Se derogan
  ... a. Ultimo parrafo del articulo 23" (the clause that would have lowered the tariff one point a year from 2016).
Later reforms (Ley 987 of 2019 and after) were not reached: access B.
* Art. 19 (Exenciones objetivas) num. 2 (same Gaceta, src/ley822_g241.txt sha256 017bb80b…): "El décimo tercer mes, o
  aguinaldo, hasta por la suma que no exceda lo dispuesto por el Código del Trabajo" is exempt (W5 review pass 2). The
  contract's annual wage does not say whether it includes the décimo tercer mes: input `niThirteenthMonth` (default
  false: no aguinaldo in `wages`); true = `wages` is thirteen equal monthly salaries, the thirteenth exempt (one month's
  salary, the Código del Trabajo amount, is taken as wages / 13; the Código's text itself was not read).
-/

namespace NiTax
open TaxKernel

/-- Ley 822 art. 23 (Gaceta 241/2012): impuesto base + porcentaje sobre exceso de. -/
def art23 : List CumRow :=
  [⟨0, 0, 0⟩, ⟨100000, 0, 1500⟩, ⟨200000, 15000, 2000⟩, ⟨350000, 45000, 2500⟩, ⟨500000, 82500, 3000⟩]
def art23Bands : Schedule := Schedule.ofList [(0, 0), (100000, 1500), (200000, 2000), (350000, 2500), (500000, 3000)]

-- provenance: property (well-formedness of the parameter record)
theorem art23Bands_valid : TaxKernel.Schedule.wf art23Bands = true := by decide
/-- Art. 21 num. 1: 25 % of education, health and professional-service expenses, "hasta alcanzar un monto de veinte
mil cordobas (C$20,000.00) en el ano 2017". -/
def expenseRate : Int := 2500
def expenseCap : Int := 20000

structure Person where
  base : Int
  tax : Int
  deriving Repr

def person (wage inss expenses : Int) : Person :=
  let ded := pos inss + min (divR .down (pos expenses * expenseRate) BP) expenseCap
  let base := pos (pos wage - ded)
  { base, tax := divR .halfUp (cumTicks art23 base) BP }

/-- Ley 822 art. 52 (Gaceta 241, 17.12.2012; kept by Ley 891 and Ley 987): rentas de actividades económicas of
taxpayers with gross receipts up to C$12 000 000 pay on the net income by the table 0.01-100 000: 10 %; 100 000.01-
200 000: 15 %; 200 000.01-350 000: 20 %; 350 000.01-500 000: 25 %; above 500 000: 30 % (the rate of the stratum on
the whole net income; above C$12 000 000 of receipts the general 30 %, the same top rate). Each adult's net
`selfEmployment`. Not read: the 1 % minimum payment (art. 61) and the cuota fija of small traders (arts. 245-253). -/
def businessTax (net : Int) : Int :=
  let x := pos net
  let bp : Int := if x ≤ 100000 then 1000 else if x ≤ 200000 then 1500 else if x ≤ 350000 then 2000 else if x ≤ 500000 then 2500 else 3000
  divR .down (x * bp) BP
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard businessTax 626719 = 188015 ∧ businessTax 1662500 = 498750 ∧ businessTax 21875 = 2187

def out (c : HouseholdLine) : Out :=
  let n := c.adults.length
  let sh := fun (x : Int) => if n == 2 then [half1 x, half2 x] else [x]
  -- 2026-11-30: Decreto 975 art. 11(2) as reformed by Decreto 06-2019 (held `ni/law/decreto_06_2019_leybook22702.txt`):
  -- Régimen Integral worker share "A cargo del trabajador: 4.75%" (IVM) + "A cargo del Trabajador 2.25%" (EM) = 7 %; art. 16:
  -- "no existirá límite máximo". The employer family already takes the Régimen Integral; without `niInss` the 2026 key now
  -- takes 7 % of the wages (deductible, Ley 822 art. 21 num. 2) instead of 0.
  let inss := (c.int? "niInss").getD (divR .down (700 * sumInts (c.adults.map fun a => pos a.wages)) BP) -- in force since 1.2.2019 (INSS Resolución 1/325): every year key
  let exps := (c.int? "niExpenses").getD 0
  let thirteen := (c.bool? "niThirteenthMonth").getD false
  let taxableWage (w : Int) : Int := if thirteen then w - divR .down (pos w) 13 else w
  /- W5 review pass 2: art. 21 num. 2 deducts each person's own contributions from that person's rentas del trabajo; the
  household total `niInss` is allotted in proportion to wages (the first adult takes the remainder), not halved (a
  halved total gave a one-earner couple half its deduction). -/
  let wsum := sumInts (c.adults.map fun a => pos a.wages)
  let inssShares : List Int :=
    if n != 2 then [inss] else if wsum = 0 then sh inss else
      let w1 := pos ((c.adults.getD 1 default).wages)
      let s2 := divR .down (inss * w1) wsum
      [inss - s2, s2]
  let ps := ((c.adults.zip inssShares).zip (sh exps)).map fun ((a, s), e) => person (taxableWage a.wages) s e
  let unsup :=
    ["INSS employee contribution (Ley de Seguridad Social and its regulation, not reached): pass niInss (annual household total, allotted by wages; deductible, art. 21 num. 2) or the base is overstated; employeeSocial = niInss",
     "Ley 822 as of Ley 891 (2014); later reforms (Ley 987/2019 and after) not reached",
     "art. 21 num. 1 expenses need niExpenses; taken as 0",
     "art. 19 num. 2 décimo tercer mes exempt only with niThirteenthMonth (wages = 13 equal salaries); default: none in wages"] ++
    (if c.adults.any (·.selfEmployment != 0) then
      if (c.int? "niBusinessGrossIncome").getD 0 > 0 then
        ["selfEmployment: IR de actividades económicas (Ley 822 art. 52/55) compared against PMD (arts. 61-62, Ley 987); cuota fija (arts. 245-253) not modelled"]
      else
        ["selfEmployment: IR de actividades económicas by the art. 52 table on the net income; the 1 % minimum payment (art. 61) and the cuota fija regime (arts. 245-253) not read"]
    else []) ++
    (if c.interest != 0 || c.dividends != 0 || c.rentalIncome != 0 then ["capital income (rentas de capital, arts. 80-89): charged by the global families, not in this line"] else []) ++
    (if c.capitalGains != 0 then ["capitalGains: 15 % (art. 87 num. 2, Ley 987) on the net gain; later amendments of the rate not read"] else []) ++
    (if c.adults.any (·.pension != 0) then ["pensions: not modelled"] else [])
  -- Ley 822 arts. 52, 55, 61-62 (art. 61-62 as reformed by Ley 987, La Gaceta 41, 28 Feb 2019):
  -- when niBusinessGrossIncome > 0, apply 30% flat IR if gross > C$12,000,000 else art. 52 slab table,
  -- and take max(IR, PMD) where PMD = 1% (other) / 2% (principal) / 3% (large) of gross income.
  let busGross := (c.int? "niBusinessGrossIncome").getD 0
  let busClass := (c.str? "niTaxpayerClass").getD "other"
  let busIr :=
    if busGross > 12000000 then sumInts (c.adults.map fun a => divR .down (pos a.selfEmployment * 3000) BP)
    else sumInts (c.adults.map fun a => businessTax a.selfEmployment)
  let busPmdBp : Int := if busClass == "large" then 300 else if busClass == "principal" then 200 else 100
  let bus := if busGross > 0 then max busIr (divR .down (busGross * busPmdBp) BP) else busIr
  -- Ley 822 arts. 82-83, 87 num. 2 (Ley 987): 15 % on capital gains; `capitalGains` is the year's net gain
  let gains := divR .down (pos c.capitalGains * 1500) BP
  Out.make c "NI" "NIO" (sumInts (ps.map (·.tax)) + bus + gains) (employeeSocial := pos inss)
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (·.base)))])
    (unsupported := unsup)

def country : Country :=
  { code := "NI", name := "Nicaragua (IR rentas del trabajo, Ley 822)", currency := "NIO", year := "2025",
    compute := out }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person 100000 0 0).tax == 0
#guard (person 200000 0 0).tax == 15000

end NiTax

/- W5 review pass 2: 13 salaries of 10,000 (wages 130,000), no INSS: the thirteenth is exempt (art. 19 num. 2), base
120,000, tax 15 % x 20,000 = 3,000; without the input the base is 130,000 and the tax 4,500. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (NiTax.person (130000 - 130000 / 13) 0 0).tax = 3000 ∧ (NiTax.person 130000 0 0).tax = 4500


/- O6b (2026-12-13), exact-value pins of the 2026 household line, expected values by hand from Ley 822 (Normaweb text,
law/ni_ley822_normaweb.html) and Ley 987 (law/ni_ley987_normaweb.html):
* art. 52: gross income > C$ 12 000 000 -> 30 % on the whole net income: 450,000 x 30 % = 135,000; gross exactly
  12,000,000 -> table: 450,000 x 25 % = 112,500 against PMD 1 % x 12,000,000 = 120,000 -> 120,000 (arts. 61-62, max).
* arts. 61-62 (Ley 987, « Del tres por ciento (3%), para los grandes contribuyentes »; 2 % principales; 1 % others):
  net 10,000 (tax 1,000), gross 3,456,789: principal 69,135.78 -> 69,135; other 34,567.89 -> 34,567; large 103,703.67 -> 103,703.
* INSS worker share 4.75 % + 2.25 % = 7 % (INSS Resolución 1/325, scan in exchange/law/NI): 1,234,567 x 7 %
  = 86,419.69 -> 86,419.
* art. 19 num. 2 (décimo tercer mes exempt; wages = 13 equal salaries): 1,300,000 - 1,300,000/13 = 1,200,000;
  art. 23: 82,500 + 30 % x 700,000 = 292,500.
* art. 87 num. 2 (15 %): capitalGains 1,234,567 x 15 % = 185,185.05 -> 185,185. -/
-- provenance: statute (Ley 822 arts. 19, 23, 52, 61-62, 87 as reformed by Ley 987; arithmetic above)
#guard (NiTax.out { id := "x", year := 2026, adults := [{ wages := 0, selfEmployment := 450000 }], raw := Lean.Json.mkObj [("niBusinessGrossIncome", 12000001)] }).incomeTax == 135000
#guard (NiTax.out { id := "x", year := 2026, adults := [{ wages := 0, selfEmployment := 450000 }], raw := Lean.Json.mkObj [("niBusinessGrossIncome", 12000000)] }).incomeTax == 120000
#guard (NiTax.out { id := "x", year := 2026, adults := [{ wages := 0, selfEmployment := 10000 }], raw := Lean.Json.mkObj [("niBusinessGrossIncome", 3456789), ("niTaxpayerClass", "principal")] }).incomeTax == 69135
#guard (NiTax.out { id := "x", year := 2026, adults := [{ wages := 0, selfEmployment := 10000 }], raw := Lean.Json.mkObj [("niBusinessGrossIncome", 3456789)] }).incomeTax == 34567
#guard (NiTax.out { id := "x", year := 2026, adults := [{ wages := 0, selfEmployment := 10000 }], raw := Lean.Json.mkObj [("niBusinessGrossIncome", 3456789), ("niTaxpayerClass", "large")] }).incomeTax == 103703
#guard (NiTax.out { id := "x", year := 2026, adults := [{ wages := 1234567 }] }).employeeSocial == 86419
#guard (NiTax.out { id := "x", year := 2026, adults := [{ wages := 1300000 }], raw := Lean.Json.mkObj [("niThirteenthMonth", true), ("niInss", 0)] }).incomeTax == 292500
#guard (NiTax.out { id := "x", year := 2026, capitalGains := 1234567, raw := Lean.Json.mkObj [("niInss", 0)] }).incomeTax == 185185
