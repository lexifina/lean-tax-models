import CnmoGlobal.Pit

/-!
# Macau SAR 2025: Social Security Fund contribution, employer part (2200)
Secondary-source sweep, grade B (guide facts; Lei n.º 4/2010 not read): PwC Worldwide Tax Summaries, Macau SAR, Individual - Other taxes, last reviewed 9 June 2025 (an archived copy 2025-12-15, asiapac/cn-mo/law/pwc_mo_indother_wb20251215.txt): a fixed MOP 90 a month is paid for
each resident employee, two thirds (MOP 60) by the employer and one third by the employee. Modelled as MOP 60 x 12 = MOP 720 a
year from the employer for each adult with wages. Non-resident workers (a different fixed levy) and part-time rates are not
distinguished: every wage earner is taken as a full-time resident employee (flagged).
-/

namespace CnmoGlobal.Social
open TaxKernel TaxKernel.Global

/-- Macau SAR Social Security Fund: MOP 60 a month (employer two thirds of MOP 90) per resident employee, MOP 720 a year. -/
def ssfF : Family :=
  { name := "2200 Social Security Fund contribution (employer MOP 60 a month)", covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company then [] else
      (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (_, k) =>
        charge .sscEmployer "Social Security Fund contribution (employer, MOP 60 a month)" 720 id id
          (event := s!"adult {k + 1}") (level := .social) (bearer := .employer)
          (statute := "Lei n.º 4/2010 (not read); MOP 90 a month per resident employee, employer two thirds, from PwC WWTS Macau SAR, Individual - Other taxes (reviewed 9 June 2025)") }

/-- Imposto profissional of an employee (Lei n.º 2/78/M, Regulamento do Imposto Profissional, Arts. 4.º al. o),
7.º n.º 1, 8.º n.º 2; Lei n.º 13/2025, Orçamento de 2026, Art. 18.º n.ºs 1, 2, 5):
taxable income = 75 % of wages (25 % fixed deduction, Art. 4.º al. o)); exemption threshold MOP 144,000 (Art. 18.º n.º 2)
or MOP 198,000 for employees aged over 65 (Art. 18.º n.º 5; >= 60 % permanent disability not an input field);
progressive bands on excess above exemption: 7 / 8 / 9 / 10 / 11 / 12 % on 20k / 20k / 40k / 80k / 120k / excess
(Art. 7.º n.º 1); 30 % fixed tax reduction (Art. 18.º n.º 1); final tax rounded up to the next pataca (Art. 8.º n.º 2). -/
def ipTaxable (w : Int) : Int := pos w * 3 / 4

/-- Progressive tax before the 30 % reduction, in units of 1/400 pataca (so 75 % of wages has no rounding loss). -/
def ipTaxRaw400 (exemption : Int) (w : Int) : Int :=
  let e := pos (pos w * 3 - exemption * 4)
  let b1 := min e 80000
  let b2 := min (pos (e - 80000)) 80000
  let b3 := min (pos (e - 160000)) 160000
  let b4 := min (pos (e - 320000)) 320000
  let b5 := min (pos (e - 640000)) 480000
  let b6 := pos (e - 1120000)
  b1 * 7 + b2 * 8 + b3 * 9 + b4 * 10 + b5 * 11 + b6 * 12

def ipTaxFor (senior : Bool) (w : Int) : Int :=
  let ex := if senior then 198000 else 144000
  let num := ipTaxRaw400 ex w * 7
  if num ≤ 0 then 0 else (num + 3999) / 4000

def ipTax (w : Int) : Int := ipTaxFor false w

def ipStatute : String := "Lei n.º 2/78/M (Regulamento do Imposto Profissional) Arts. 4.º al. o), 7.º n.º 1, 8.º n.º 2; Lei n.º 13/2025 (Orçamento de 2026) Art. 18.º n.ºs 1, 2, 5"

def ipF : Family :=
  { name := "1100 imposto profissional (employees)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .pit "Imposto profissional (salaries tax)" a.wages ipTaxable (fun _ => ipTaxFor (a.age > 65) a.wages)
          (event := s!"adult {k + 1}") (statute := ipStatute) }

/-- The employee's third of the MOP 90 a month (PwC: "two thirds ... by the employer and one third by the employee"). -/
def ssfEeF : Family :=
  { name := "2100 Social Security Fund contribution (employee MOP 30 a month)", covers := [.sscEmployee],
    run := fun _ g _ => if g.entity == .company then [] else
      (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (_, k) =>
        charge .sscEmployee "Social Security Fund contribution (employee, MOP 30 a month)" 360 id id
          (event := s!"adult {k + 1}") (level := .social)
          (statute := "Lei n.º 4/2010 (not read); MOP 90 a month per resident employee, one third (MOP 30) by the employee, from PwC WWTS Macau SAR, Individual - Other taxes") }

def families : List Family := [ssfF, ipF, ssfEeF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.household.adults.any (fun a => a.wages > 0) then ["2200 Macau SAR Social Security Fund: each wage earner taken as a full-time resident employee (part-time and non-resident workers' amounts not modelled)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ssfF.run [] { id := "t", household := { id := "t", adults := [{ age := 40, wages := 300000 }] } } []).map (·.due) == [720]
#guard (ssfF.run [] { id := "t", household := { id := "t", adults := [{ age := 40, wages := 0 }] } } []).map (·.due) == []
-- MOP 300,000: taxable 225,000; 1,400 + 1,600 + 3,600 + 10 % x 1,000 = 6,700; less 30 % = 4,690
#guard ipTax 300000 == 4690
#guard ipTax 192000 == 0
#guard ipTaxFor false 193920 == 71
#guard ipTaxFor false 426778 == 11459
#guard ipTaxFor false 1200000 == 59444
#guard ipTaxFor true 264000 == 0
#guard ipTaxFor true 266640 == 98
#guard ipTaxFor false 266640 == 3107
#guard ipTaxFor true 565784 == 15329
#guard ipTaxFor true 1200000 == 54908

/- Lei n.º 2/78/M art. 7.º n.º 1 (DSAJ consolidated text, fetched 13 Dec 2026): «Até 20 000,00 patacas 7% De 20 001,00
a 40 000,00 patacas 8% De 40 001,00 a 80 000,00 patacas 9% De 80 001,00 a 160 000,00 patacas 10% De 160 001,00 a
280 000,00 patacas 11% Acima de 280 000,00 patacas 12%»; art. 4.º al. o) 25 %; Lei n.º 13/2025 art. 18.º n.º 2
"$144 000,00", n.º 5 "$198 000,00" (over 65); n.º 1 30 % reduction; art. 8.º n.º 2 rounded up to the pataca (O9).
- 200,001: taxable 150,000.75; excess 6,000.75 x 7 % = 420.0525; x 70 % = 294.03675 -> 295
- 245,024: taxable 183,768; 1,400 + 19,768 x 8 % = 2,981.44; x 70 % = 2,087.008 -> 2,088
- 245,354: taxable 184,015.50; 1,400 + 1,600 + 15.50 x 9 % = 3,001.395; x 70 % = 2,100.9765 -> 2,101
- 245,397: taxable 184,047.75; 1,400 + 1,600 + 47.75 x 9 % = 3,004.2975; x 70 % = 2,103.00825 -> 2,104
- 298,667: taxable 224,000.25; 1,400 + 1,600 + 3,600 + 0.25 x 10 % = 6,600.025; x 70 % = 4,620.0175 -> 4,621
- 405,368: taxable 304,026; 14,600 + 26 x 11 % = 14,602.86; x 70 % = 10,222.002 -> 10,223
- 565,349: taxable 424,011.75; 27,800 + 11.75 x 12 % = 27,801.41; x 70 % = 19,460.987 -> 19,461
- 565,381: taxable 424,035.75; 27,800 + 35.75 x 12 % = 27,804.29; x 70 % = 19,463.003 -> 19,464
- over 65, 264,001: taxable 198,000.75; excess 0.75 x 7 % = 0.0525; x 70 % = 0.03675 -> 1
- 286,313: taxable 214,734.75; 1,400 + 1,600 + 30,734.75 x 9 % = 5,766.1275; x 70 % = 4,036.28925 -> 4,037;
  over 65: 16,734.75 x 7 % = 1,171.4325; x 70 % = 820.00275 -> 821 ("com mais de 65 anos": age 66 yes, 65 no) -/
-- provenance: statute (Lei n.º 2/78/M art. 7.º n.º 1 and art. 8.º n.º 2; Lei n.º 13/2025 art. 18.º n.ºs 1, 2, 5)
#guard ipTaxFor false 200001 == 295
#guard ipTaxFor false 245024 == 2088
#guard ipTaxFor false 245354 == 2101
#guard ipTaxFor false 245397 == 2104
#guard ipTaxFor false 298667 == 4621
#guard ipTaxFor false 405368 == 10223
#guard ipTaxFor false 565349 == 19461
#guard ipTaxFor false 565381 == 19464
#guard ipTaxFor true 264001 == 1
#guard (ipF.run [] { id := "t", household := { id := "t", adults := [{ age := 66, wages := 286313 }] } } []).map (·.due) == [821]
#guard (ipF.run [] { id := "t", household := { id := "t", adults := [{ age := 65, wages := 286313 }] } } []).map (·.due) == [4037]

end CnmoGlobal.Social
