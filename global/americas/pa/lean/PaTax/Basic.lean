import TaxKernel.World
import TaxKernel.WellFormed

/-!
# Panama 2025: Impuesto sobre la Renta of a natural person (Codigo Fiscal art. 700), territorial system

Source: Ley 8 de 15 de marzo de 2010 "Que reforma el Codigo Fiscal ..." (Gaceta Oficial 26489-A), Legispan PDF
`asamblea.gob.pa/APPS/LEGISPAN/PDF_NORMAS/2010/2010/2010_573_0634.PDF` (Internet Archive capture 2010-03-31; sha256
a16dd0858fc0d400...), art. 10: "El articulo 700 del Codigo Fiscal queda asi: ... Hasta B/.11,000.00 0%; De mas de
B/.11,000.00 hasta B/.50,000.00 El 15% por el excedente de B/.11,000.00 ...; De mas de B/.50,000.00 Pagaran
B/.5,850.00 por los primeros B/.50,000.00 y una tarifa del 25% sobre el excedente". The territorial source rule
(registry: territorial system) was not read in the Codigo Fiscal, so `foreignIncome` is ignored and listed as
unsupported. Amendments to art. 700 after 2010
were not checked (the Codigo Fiscal consolidation, Gaceta Oficial and DGI sites gave no text to scripts): access B.
W5 pattern A (2026-11-20): Caja de Seguro Social. Ley 462 de 18 de marzo de 2025 (Gaceta Oficial Digital 30238 of
18/03/2025, gacetaoficial.gob.pa; page 51 read by OCR, `pa/law/w5/`), art. 84: "El articulo 101 de la Ley 51 de 2005
queda asi: ... 1. La cuota pagada por los empleados, la cual sera el equivalente a 9.75 % de sus sueldos" (the employer
share rises in steps; the employee share is the 9.75 % of Ley 51 before the reform, so all of 2025). No ceiling in art.
101. Not deducted from the art. 700 base (the Codigo Fiscal deductions were not read). Seguro Educativo (Decreto de
Gabinete 168 de 1971) and the thirteenth month's own CSS quota were not reached. Input `"w5Contrib": false` drops it.
-/

namespace PaTax
open TaxKernel

/-- Código Fiscal art. 700 (Ley 8/2010 art. 10), in balboas, national annual net-income tariff:
"Pagarán B/.5,850.00 por los primeros B/.50,000.00 y una tarifa del 25% sobre el excedente de B/.50,000.00".
Held official G.O.26489-A, 15 March2010, page7; https://gacetas.procuraduria-admon.gob.pa/26489-a_43324.pdf
Local copy: exchange/law/PA/pa_go26489a_ley8_2010_adj35.pdf
SHA256 b1dc0b044d5c0fe3d33f962faddbc77226218ed19ea5980ca3018f5782236023.
2025/2026 share this tariff. Supplied income is treated as annual taxable income before unread deductions;
this function does not calculate the allocation of withholding across ordinary and thirteenth-month payroll. -/
def art700 : List CumRow := [⟨0, 0, 0⟩, ⟨11000, 0, 1500⟩, ⟨50000, 5850, 2500⟩]
def art700Bands : Schedule := Schedule.ofList [(0, 0), (11000, 1500), (50000, 2500)]

-- provenance: property (well-formedness of the parameter record)
theorem art700Bands_valid : TaxKernel.Schedule.wf art700Bands = true := by decide

structure Person where
  base : Int
  tax : Int
  deriving Repr

/-- National annual assessment: selfEmployment supplies signed net domestic taxable business income,
after the taxpayer's legally deductible documented costs of that activity. It can offset other annual
taxable income before the overall floor at zero. It is not a prior-year loss carryforward or a change
to the employer's wage-withholding base. Foreign/exempt-source and personal costs are not deductible here.
Código Fiscal art.695 (Ley8/2010 art.5), G.O.26489-A15March2010, PDFp3:
"Renta gravable del contribuyente es la diferencia o saldo que resulta al deducir de su renta bruta o
ingresos generales los ingresos de fuente extranjera, los ingresos exentos y/o no gravables, así como
los costos, gastos y erogaciones deducibles." Art.697 (Ley8 art.6): "ocasionados en la producción de la
renta y en la conservación de su fuente"; excludes "gastos, costos o pérdidas" of foreign/exempt income.
Art.697 par.4 (Ley8 art.8, PDFp4) requires attribution proved to DGI and proportionate taxable-source costs.
Official URL: https://gacetas.procuraduria-admon.gob.pa/26489-a_43324.pdf
Held: exchange/law/PA/pa_go26489a_ley8_2010_adj35.pdf
SHA256 b1dc0b044d5c0fe3d33f962faddbc77226218ed19ea5980ca3018f5782236023.
Continuing unindexed net-income definition applied to 2025 and2026. Gross receipts/cost documentation and
allocation eligibility are input facts, not verified by the model. rentalIncome supplies the signed current-year
net result of ordinary domestic taxable rent after legally deductible verified costs, assigned to the same taxpayer.
Exempt/foreign rent, private or capital expenses, and prior-year losses are not qualifying inputs; cost verification
and loss carryforwards remain uncomputed. The art.700 rates and thresholds cited above apply to the resulting annual net base. -/
def person (wage se rent : Int) (pensionPaid : Int := 0) : Person :=
  -- 2 Dec 2026: Ley 10 de 1993 art. 6 as replaced by Ley 8 de 2010 art. 139 (official Legispan copy): «Cuando se
  -- trate de aportes individuales provenientes de planes individuales, la porción deducible de los aportes anuales,
  -- no podrá ser superior al diez por ciento (10%) del ingreso anual bruto del contribuyente o a la suma anual de
  -- quince mil balboas (B/.15,000.00), lo que resulte menor». The household's pensionContributions are read as the
  -- first adult's contributions to an authorised private pension plan; gross income here is wages plus positive
  -- business and rental results.
  let gross := pos wage + pos se + pos rent
  let pensionDeduction := min (pos pensionPaid) (min (gross / 10) 15000)
  let base := pos (pos wage + se + rent - pensionDeduction) -- Código Fiscal arts.695,697: aggregate signed current-year taxable business/rental net results
  { base, tax := divR .halfUp (cumTicks art700 base) BP }

/-- Ley 51/2005 art. 101 (1) as replaced by Ley 462/2025 art. 84: employee 9.75 % of wages. -/
def cssEmployee (w : Int) : Int := divR .halfUp (975 * pos w) BP

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cssEmployee 50000 = 4875

/-- Decreto de Gabinete 168/1971, artículo Primero, numeral 2, as replaced by Ley 13/1987 art. 1:
"Del 1.25% de los salarios básicos recibidos que será aportado por los empleados del Sector público y privado."
Official Legispan copy, Ley13 of28 July1987, G.O.20858 of5 August1987, effective on promulgation (art.10).
PDF: https://s3-legispan.asamblea.gob.pa/legispan/NORMAS/1980/1987/LEY/Administrador%20Legispan_20858_1987_8_5_ASAMBLEA%20LEGISLATIVA_13/law.pdf
SHA256 9530ec87a9c7cf2a604a6dd94e343c7a772708fcb2f205fb7f3de29963e721a8. Ley16/1987 and Ley49/2002 amend allocation arts.Second/Third, not this rate.
2025 and2026: the same unindexed continuing employee rate; no annual amount and no sunset in art.1.
Coverage and actual basic-salary base are explicit per-adult facts. No self-employed levy, exceptional remuneration,
thirteenth-month treatment or income-tax deduction is inferred. -/
def educationEmployee (wage basicSalary : Int) : Int :=
  divR .halfUp (125 * clamp 0 (pos wage) basicSalary) BP

/-- In this household interface, wages denotes employee pay and supplies the annual basic salary when no separate
payroll component is given. paEducationCovered1/2 can override whether that pay is in scope; paEducationBasic1/2 can
supply a different annual basic-salary component. w5Contrib false disables employee contributions. -/
def educationFor (c : HouseholdLine) (enabled : Bool) : Int :=
  if !enabled || !(c.year = 2025 || c.year = 2026) then 0
  else sumInts ((c.adults.zipIdx).map fun (a, i) =>
    let covered := (c.bool? (if i = 0 then "paEducationCovered1" else "paEducationCovered2")).getD (a.wages > 0)
    let basic := (c.int? (if i = 0 then "paEducationBasic1" else "paEducationBasic2")).getD (pos a.wages)
    if covered then educationEmployee a.wages basic else 0)

def out (c : HouseholdLine) : Out :=
  let n := c.adults.length
  let w5 := (c.bool? "w5Contrib").getD true
  let css := if w5 then sumInts (c.adults.map fun a => cssEmployee a.wages) else 0
  let education := educationFor c w5
  let sh := fun (x : Int) => if n == 2 then [half1 x, half2 x] else [x]
  -- Código Fiscal arts. 694, 700, 701 h): interest paid by a resident company on a loan is Panamanian-source taxable
  -- income of a resident individual at the art. 700 scale (Art. 708 exempts bank deposits and State bonds, not this);
  -- set from incomePayers.interest (payer company, instrument loan) by the 2026 route; first adult.
  let loanInt := if c.year >= 2026 then pos ((c.int? "paLoanInterest").getD 0) else 0
  let ps := ((c.adults.zip (sh c.rentalIncome)).zipIdx).map fun ((a, r), i) =>
    person a.wages a.selfEmployment (r + (if i == 0 then loanInt else 0)) (if i == 0 then c.pensionContributions else 0)
  let unsup :=
    ["Seguro Educativo employee: wages supply the annual basic salary unless paEducationBasic1/2 is provided; paEducationCovered1/2 overrides coverage; self-employment, other years and thirteenth-month treatment not modelled; CSS/educational income-tax deduction not read",
     "personal deductions of the Codigo Fiscal (not read) not modelled",
     "Codigo Fiscal art. 700 (Ley 8/2010 art. 10): incomeTax applies the annual tariff to supplied income; ordinary payroll withholding allocation and separate thirteenth-month income are not modelled; later amendments not checked"] ++
    (if c.foreignIncome != 0 then ["foreignIncome: territorial source rule not read; ignored"] else []) ++
    (if c.dividends != 0 || c.interest != 0 || c.capitalGains != 0 then ["dividends, interest, capital gains: their own Codigo Fiscal rules not read; ignored"] else []) ++
    (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: supplied signed net domestic taxable business income after legally deductible documented costs; gross-receipt/cost verification, foreign or exempt-source allocation, personal deductions and loss carryforwards not computed"] else []) ++
    (if c.rentalIncome != 0 then ["rentalIncome: supplied signed current-year ordinary domestic taxable net rent after legally deductible verified costs; exempt/foreign-source allocation, private/capital-cost eligibility and loss carryforwards not computed; two-adult household allocation uses equal shares"] else []) ++
    (if c.adults.any (·.pension != 0) then ["pensions: not modelled"] else [])
  Out.make c "PA" "PAB" (sumInts (ps.map (·.tax))) (employeeSocial := css + education)
    (detail := [Out.d "cssEmployee" css, Out.d "educationEmployee" education, Out.d "taxableIncome" (sumInts (ps.map (·.base))),
                Out.d "foreignIncomeIgnored" c.foreignIncome])
    (unsupported := unsup)

def country : Country :=
  { code := "PA", name := "Panama (Impuesto sobre la Renta, persona natural, Codigo Fiscal art. 700)", currency := "PAB",
    year := "2025", compute := out }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person 11000 0 0).tax == 0
#guard (person 50000 0 0).tax == 5850

end PaTax
