import BrGlobal.Model
import TaxKernel.Keys
import TaxKernel.WellFormed

/-! # Brazil 2026: IRPF ano-calendario 2026 (ajuste 2027) and the employee's INSS

Written for tax year 2026 from the 1.x model `BrTax` (vendored, not edited), reusing its definitions (`taxable`,
`inssAnnual`, `dependent`, `pension65`, `toReais`) with the 2026 law (research br.json pit; errata 2026-11-22 br):
* Annual table for ano-calendario 2026 (Receita Federal, "Tabelas 2026", A): ate 29.145,60 isento; ate 33.919,80
  7,5 % (parcela 2.185,92); ate 45.012,60 15 % (4.729,91); ate 55.976,16 22,5 % (8.105,85); acima 27,5 % (10.904,66).
* Lei 9.250 art. 11-A (Lei 15.270/2025 art. 2, A): reducao anual: rendimentos tributaveis ate 60.000,00: ate 2.694,15
  (imposto zero); 60.000,01 a 88.200,00: "R$ 8.429,73 - (0,095575 x rendimentos tributaveis sujeitos ao ajuste anual)";
  none above; never more than the tax by the table. Applied here to the tax of either form (complete / simplified).
* Lei 9.250 art. 10 X (Lei 15.270): desconto simplificado 20 % limited to R$ 17.640,00 from ano-calendario 2026.
* Unchanged: dependente 2.275,08 (art. 8 II c 9), pensions 65+ 1.903,98 a month (Receita table 2026).
* INSS employee bands 2026 (Portaria Interministerial MPS/MF 13/2026, from competência January 2026; RESEARCH_ERRATA br
  reviewer E, A): 7,5 % to 1.621,00; 9 % to 2.902,84; 12 % to 4.354,27; 14 % to 8.475,55 (teto) (`inss26`, RESUME 9).
* Lei 15.270/2025, new Lei 9.250 art. 6º-A: “montante superior a R$ 50.000,00 ... em um mesmo mês ... à alíquota de 10% ... sobre o total”.
  Complete 2026 payer-month withholding is an optional Cover family; a bare aggregate dividend is not enough.
  The annual minimum IRPFM (art. 16-A), art. 16-B reducer and art. 6º-A advance credit/refund are modelled as an optional Cover family (`brIrpfmAnnual`).
* Salário-família 2026 (Lei nº 8.213/1991 arts. 65-66, 70; Decreto nº 3.048/1999 arts. 81, 88 II e IV;
  Portaria Interministerial MPS/MF nº 13/2026 art. 4º, effective 1 Jan 2026): R$ 67,54/month per child under 14
  for an employee whose monthly remuneração (sum of salários-de-contribuição) is <= R$ 1.980,38; both parents
  qualify independently; exempt from IRPF (Decreto nº 9.580/2018 art. 35 I "g") and INSS (Lei nº 8.212/1991 art. 28 § 9º "a"). -/

namespace BrGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

/-- The 2026 annual table as Receita Federal prints it: rate x base - parcela, centavos -> ticks. -/
def annual26 (x : Int) : Int :=
  if x <= 2914560 then 0
  else if x <= 3391980 then 750 * x - 218592 * BP
  else if x <= 4501260 then 1500 * x - 472991 * BP
  else if x <= 5597616 then 2250 * x - 810585 * BP
  else 2750 * x - 1090466 * BP

/-- Lei 9.250 art. 11-A: the annual reduction for rendimentos tributaveis `r` (centavos). -/
def reduction26 (r : Int) : Int :=
  if r <= 6000000 then 269415
  else if r <= 8820000 then pos (842973 - divR .halfUp (95575 * r) 1000000)
  else 0

def simplifiedCap26 : Int := 1764000

/-- Lei 8.212 art. 20 (EC 103 art. 28) progressive employee rates on the 2026 bands (Portaria Interministerial MPS/MF
13/2026, A): 7,5 % to 1.621,00; 9 % to 2.902,84; 12 % to 4.354,27; 14 % to the teto 8.475,55. -/
def inss26 : TaxKernel.Contribution :=
  { BrTax.inss with sched := Schedule.ofList [(0, 750), (162100, 900), (290284, 1200), (435427, 1400)], ceiling := 847555 }

-- provenance: property (well-formedness of the parameter record)
theorem inss26_valid : TaxKernel.Contribution.wf inss26 = true := by decide

/-- Annual 2026 INSS: as `BrTax.inssAnnual`, twelve equal months, each rounded half up, on the 2026 bands. -/
def inssAnnual26 (annualWage : Int) : Int :=
  perPeriod 12 (fun m => (Rule.mk .halfUp 1).ofTicks (inss26.ticks m)) (annualWage * 100)

/-- Salário-família 2026 (Lei nº 8.213/1991 arts. 65-66, 70; Decreto nº 3.048/1999 arts. 81, 88 II e IV;
Portaria Interministerial MPS/MF nº 13/2026 art. 4º, effective 1 Jan 2026):
R$ 67,54/month per child under 14 for an employee with monthly remuneração (sum of salários-de-contribuição)
<= R$ 1.980,38. Exempt from IRPF (Decreto nº 9.580/2018 art. 35 I "g") and INSS (Lei nº 8.212/1991 art. 28 § 9º "a").
Both parents qualify independently when both are eligible employees (INSS / Decreto nº 3.048/1999).
Not modelled: disabled children aged >= 14 (no disability field on `Child`), vaccination/school certificates
(assumed met), and RGPS employee-retiree eligibility (art. 65 parágrafo único: requires RGPS employee-retiree
status, retirement type and sex-specific age 60/65, none of which are `HouseholdLine.Adult` fields). -/
def salarioFamiliaCap26 : Int := 198038
def salarioFamiliaCota26 : Int := 6754

def salarioFamiliaAdult26 (a : Adult) (nKidsUnder14 : Nat) : Int :=
  if a.wages <= 0 || nKidsUnder14 == 0 then 0
  else
    let totalSc := a.wages + pos a.selfEmployment
    perPeriod 12 (fun m => if m <= salarioFamiliaCap26 then salarioFamiliaCota26 * (nKidsUnder14 : Int) else 0) (totalSc * 100)

/-- One declaration in 2026: (tax, simplified?) in centavos; `ti` taxable income, `prev` INSS, `deps` dependants.
`force` (30 Nov 2026): the form the taxpayer elects (Lei 9.250/1995 art. 10: the desconto simplificado
replaces the deductions "à opção do contribuinte"; arts. 4 and 8 for the declaração completa): `some false` = completa,
`some true` = simplificada, `none` = the lower tax (the model's default, unchanged). -/
def decl26F (force : Option Bool) (ti prev : Int) (deps : Nat) (incent : Int := 0) : Int × Bool :=
  let red := fun (t : Int) => pos (t - reduction26 ti)
  let fullT := red ((Rule.mk .halfUp 1).ofTicks (annual26 (pos (ti - prev - BrTax.dependent * deps))))
  -- Lei 9.250/1995 art. 12 I-III (caput as amended by Lei 15.270/2025): contributions to the funds of the councils of
  -- children's and of elderly people's rights, PRONAC cultural projects and audiovisual investments are deducted from the
  -- tax; Lei 9.532/1997 art. 22: together at most 6 % of the tax due; only in the declaração completa (art. 10)
  let full := pos (fullT - min (pos incent) (divR .down (600 * fullT) BP))
  let simp := red ((Rule.mk .halfUp 1).ofTicks
    (annual26 (pos (ti - min simplifiedCap26 (divR .down (BrTax.simplifiedPct * ti) BP)))))
  match force with
  | some true => (simp, true)
  | some false => (full, false)
  | none => if simp < full then (simp, true) else (full, false)

def decl26 (ti prev : Int) (deps : Nat) : Int × Bool := decl26F none ti prev deps

/-- The elected form from household key `declaracao` (or `brDeclarationForm`): "completa"/"completo"/"complete" or
"simplificada"/"simplificado"/"simplified"; anything else: none. -/
def formOf (c : HouseholdLine) : Option Bool :=
  let v := (match c.raw.getObjVal? TaxKernel.K.«declaracao».name with
    | .ok (.str s) => s
    | _ => match c.raw.getObjVal? TaxKernel.K.«brDeclarationForm».name with | .ok (.str s) => s | _ => "").toLower
  if ["completa", "completo", "complete"].contains v then some false
  else if ["simplificada", "simplificado", "simplified"].contains v then some true else none

def unsup26 (c : HouseholdLine) : List String :=
  (if c.interest ≠ 0 then ["interest: taxed exclusively at source (Lei 11.033/2004 art. 1, rate by term) - not modelled, not included"] else []) ++
  (if c.capitalGains ≠ 0 then ["capital gains: taxed separately (ganho de capital) - not modelled"] else []) ++
  (if c.dividends ≠ 0 then ["dividends aggregate 2026: excluded from the ordinary annual PIT return; this aggregate alone cannot establish Lei 9.250 art. 6º-A payer-month withholding or art. 16-A annual minimum IRPFM; complete optional inputs are assessed separately (Lei 15.270/2025); a line with one earner, no interest or capital gains and no brIrpfmAnnual record gets the art. 16-A annual minimum on the aggregate (dividends taken as paid from results of 2026 on, no art. 16-B reducer)"] else []) ++
  (if (c.adults.map (·.selfEmployment)).any (· ≠ 0) then ["self-employed INSS is outside this PIT/employeeSocial result; self-employment income is taxed in the annual table"] else []) ++
  ["13o salario (exclusive source taxation and separate INSS) not a contract input: wages assumed in 12 equal months",
   "medical, education, alimony, private-pension (PGBL) deductions: no contract input",
   "INSS employee bands 2026 of Portaria Interministerial MPS/MF 13/2026 (A)"]

def out26 (c : HouseholdLine) : Out :=
  let n := c.nChildren
  let nSf := c.childrenUnder 14
  -- household `brArt12Contributions` (reais): the year's contributions under Lei 9.250 art. 12 I-III, made by the first adult
  let inc := pos ((c.int? "brArt12Contributions").getD 0) * 100
  let a1 := c.adult1
  let prev1 := inssAnnual26 a1.wages
  let sf1 := salarioFamiliaAdult26 a1 nSf
  -- 2 Dec 2026: Lei 9.250/1995 art. 8º II e) and art. 11 (Lei 9.532/1997 art. 11): contributions
  -- to private pension entities (PGBL, FAPI) are deducted in the complete declaration up to 12 % of the declarant's
  -- taxable income; the household's pensionContributions are the first adult's, who contributes to the RGPS on wages.
  let pgOf := fun (ti : Int) => if a1.wages > 0 then min (max 0 c.pensionContributions * 100) (ti * 12 / 100) else 0
  match c.adult2? with
  | none =>
    let (t, s) := decl26F (formOf c) (BrTax.taxable a1 c.rentalIncome) (prev1 + pgOf (BrTax.taxable a1 c.rentalIncome)) n inc
    Out.make c "BR" "BRL" (BrTax.toReais t) (employeeSocial := BrTax.toReais prev1) (benefits := BrTax.toReais sf1)
      (detail := [Out.d "taxableIncome" (BrTax.toReais (BrTax.taxable a1 c.rentalIncome)), Out.dStr "form" (if s then "simplificado" else "completo")])
      (unsupported := unsup26 c)
  | some a2 =>
    let prev2 := inssAnnual26 a2.wages
    let sf2 := salarioFamiliaAdult26 a2 nSf
    let ti1 := BrTax.taxable a1 (half1 c.rentalIncome)
    let ti2 := BrTax.taxable a2 (half2 c.rentalIncome)
    let optA := (decl26F (formOf c) ti1 (prev1 + pgOf ti1) n inc).1 + (decl26F (formOf c) ti2 prev2 0).1
    let optB := (decl26F (formOf c) ti1 (prev1 + pgOf ti1) 0 inc).1 + (decl26F (formOf c) ti2 prev2 n).1
    let t := min optA optB
    Out.make c "BR" "BRL" (BrTax.toReais t) (employeeSocial := BrTax.toReais (prev1 + prev2)) (benefits := BrTax.toReais (sf1 + sf2))
      (detail := [Out.d "taxableIncome" (BrTax.toReais (ti1 + ti2)),
        Out.dStr "dependentsOn" (if optA <= optB then "adult1" else "adult2")])
      (unsupported := unsup26 c)

-- Lei 9.250 arts. 3-A, 4 III i, IV, § 2: explicit monthly wage IRRF uses the 2026
-- employee table and reduction; ordinary annual adjustment remains `out26`.
def k26 : Country := { BrTax.country with year := "2026", compute := out26, computeWith := fun args c => if args.contains "--irrf-wages" then BrTax.wageWithholdingOut true inss26 c else out26 c }

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (BrTax.country.computeWith args c).toJson

def pitLine26 (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (k26.computeWith args c).toJson

def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
def es (j : Json) : String := (j.getObjValD TaxKernel.K.«employeeSocial».name).compress

/-! Guards (PATTERN.md section 7): one employee aged 40 by annual wages, 2026 against 2025. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [36000, 60000, 75000, 100000, 300000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [0, 0, 4334, 11744, 66744]
#guard [36000, 60000, 75000, 100000, 300000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [25, 2745, 5646, 12039, 67039]
-- 75 000: simplified 20 % = 15 000 (< 17 640) -> base 60 000 x 27,5 % - 10 904,66 = 5 595,34; art. 11-A reduction
-- 8 429,73 - 0,095575 x 75 000 = 1 261,61 -> 4 333,73 -> 4 334
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard jsonIncomeTax (pitLine26 [] (hh 75000)) == 4334
-- the reduction stops at 88 200: only the table and the 17 640 cap act at 300 000 (282 360 x 27,5 % - 10 904,66)
#guard reduction26 8820100 == 0 && reduction26 6000000 == 269415
-- RESUME 9: INSS 2026 bands (Portaria MPS/MF 13/2026). 10 000 a month: 121,58 + 115,37 + 174,17 + 576,98 = 988,09
-- x 12 = 11 857,08 (2025: 9 516,30 x 12 = 11 419,56); 1 500 a month: 7,5 % in both years = 1 350,00
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard inssAnnual26 120000 == 1185708 && BrTax.inssAnnual 120000 == 1141956
#guard inssAnnual26 18000 == BrTax.inssAnnual 18000
#guard [24000, 75000, 120000].map (fun w => es (pitLine26 [] (hh w))) == ["1868", "8118", "11857"].map (fun x => x)
#guard [24000, 75000, 120000].map (fun w => es (origLine [] (hh w))) == ["1887", "8215", "11420"].map (fun x => x)
#guard [24000, 75000, 120000, 300000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [0, 4334, 17244, 66744]

-- Salário-família 2026 (Lei 8.213/1991 arts. 65-66; Portaria Interministerial MPS/MF 13/2026 art. 4º):
-- R$ 67,54/month per child under 14 for employees with monthly remuneração <= R$ 1.980,38 (R$ 23.764,56/year).
def hhKids (adults : List (Nat × Nat)) (ages : List Nat) : Json :=
  Json.mkObj [
    ("id", "sf"),
    ("adults", Json.arr (adults.map fun (w, se) => Json.mkObj [("age", toJson (40 : Nat)), ("wages", toJson w), ("selfEmployment", toJson se)]).toArray),
    ("children", Json.arr (ages.map fun age => Json.mkObj [("age", toJson age)]).toArray)
  ]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [0, 1, 2, 3].map (fun k => jInt (pitLine26 [] (hhKids [(41982, 0), (13994, 0)] (List.replicate k 6))) "benefits") == [0, 810, 1621, 2431]
#guard [0, 1, 2, 3].map (fun k => jInt (origLine [] (hhKids [(41982, 0), (13994, 0)] (List.replicate k 6))) "benefits") == [0, 0, 0, 0]
#guard jsonIncomeTax (pitLine26 [] (hhKids [(41982, 0), (13994, 0)] [6])) == 0 && es (pitLine26 [] (hhKids [(41982, 0), (13994, 0)] [6])) == "4751"
#guard jsonIncomeTax (origLine [] (hhKids [(41982, 0), (13994, 0)] [6])) == 384 && es (origLine [] (hhKids [(41982, 0), (13994, 0)] [6])) == "4808"
#guard jInt (pitLine26 [] (hhKids [(23764, 0)] [4])) "benefits" == 810
#guard jInt (pitLine26 [] (hhKids [(23765, 0)] [4])) "benefits" == 0
#guard jInt (pitLine26 [] (hhKids [(18000, 0)] [13])) "benefits" == 810 && jInt (origLine [] (hhKids [(18000, 0)] [13])) "benefits" == 0
#guard jInt (pitLine26 [] (hhKids [(18000, 0)] [14])) "benefits" == 0
#guard jInt (pitLine26 [] (hhKids [(18000, 0), (18000, 0)] [6])) "benefits" == 1621
#guard jInt (pitLine26 [] (hhKids [(0, 18000)] [6])) "benefits" == 0
#guard jInt (pitLine26 [] (hhKids [(15000, 10000)] [6])) "benefits" == 0
#guard jInt (pitLine26 [] (hhKids [(0, 0)] [6])) "benefits" == 0

end BrGlobal.Y2026

-- B7 statute tests: begin (centavos, ano-calendário 2026; expected values by the statute's rule from the anchored cap (BrGlobal/Anchors.lean); not the model's output)
/- Lei 9.250/1995 art. 10 (redação da Lei 15.270/2025), X: the desconto simplificado replaces all legal deductions with
   20 % of the taxable income, "limitado a R$ 17.640,00" a partir do ano-calendário 2026. So the simplified return on
   R$ 300.000,00 is the complete return with R$ 17.640,00 of deductions (20 % = 60.000 above the cap); on R$ 50.000,00 the
   complete return with R$ 10.000,00 (20 % below the cap); on R$ 88.200,00 both equal R$ 17.640,00. The taxpayer takes the
   lower: with no other deductions the simplified one (true), with R$ 30.000,00 of deductions the complete one (false). -/
-- provenance: statute (Lei 9.250/1995 art. 10 X (Lei 15.270/2025), via anchor anchor_BrGlobal_Y2026_simplifiedCap26)
#guard (BrGlobal.Y2026.decl26F (some true) 30000000 0 0).1 == (BrGlobal.Y2026.decl26F (some false) 30000000 1764000 0).1
#guard (BrGlobal.Y2026.decl26F (some true) 5000000 0 0).1 == (BrGlobal.Y2026.decl26F (some false) 5000000 1000000 0).1
#guard (BrGlobal.Y2026.decl26F (some true) 8820000 0 0).1 == (BrGlobal.Y2026.decl26F (some false) 8820000 1764000 0).1
#guard (BrGlobal.Y2026.decl26F (some true) 30000000 0 0).1 < (BrGlobal.Y2026.decl26F (some false) 30000000 0 0).1
#guard (BrGlobal.Y2026.decl26F none 30000000 0 0).2 == true
#guard (BrGlobal.Y2026.decl26F none 30000000 3000000 0).2 == false
-- B7 statute tests: end

-- B8 statute tests: begin
/- B8 (wrong-number detection), ano-calendário 2026. Lei 11.482/2007 art. 1 XII (from May 2025, Lei 15.191/2025) monthly
table and parágrafo único (annual table = the sum of the monthly tables; law/l11482_planalto_20261211.txt): exempt to
12 x 2.428,80 = 29.145,60; 7,5 % less 12 x 182,16 = 2.185,92 to 12 x 2.826,65 = 33.919,80: 29.145,61 -> 0,00075 (750
ticks); 33.919,80 -> 7,5 % x 4.774,20 = 358,065. (The 15 % and higher bands are not tested here: the model follows the
Receita annual print 4.729,91 / 8.105,85 / 10.904,66, while 12 x the monthly parcelas gives 4.729,92 / 8.105,88 /
10.904,76; left as a lead.) Lei 9.250 art. 11-A (Lei 15.270/2025; law/l9250_planalto_20261211.txt): reduction up to
2.694,15 to 60.000,00; "R$ 8.429,73 - (0,095575 x rendimentos tributáveis)" to 88.200,00: 60.000,01 -> 2.695,23;
70.000,00 -> 8.429,73 - 6.690,25 = 1.739,48; above 88.200,00 none. -/
-- provenance: statute (Lei 11.482/2007 art. 1 XII and parágrafo único, Lei 9.250/1995 art. 11-A, law/l11482_planalto_20261211.txt, law/l9250_planalto_20261211.txt)
#guard BrGlobal.Y2026.annual26 2914560 == 0 && BrGlobal.Y2026.annual26 2914561 == 750 && BrGlobal.Y2026.annual26 3391980 == 358065000
#guard BrGlobal.Y2026.reduction26 6000000 == 269415 && BrGlobal.Y2026.reduction26 6000001 == 269523
#guard BrGlobal.Y2026.reduction26 7000000 == 173948 && BrGlobal.Y2026.reduction26 8820001 == 0
-- B8 statute tests: end

-- MQ6 statute tests: begin
/- MQ6 (B8 lead on the 15 % and higher bands of the 2026 annual table, settled; model right). Receita Federal, "Tabelas
2026", Tabela de Incidência Anual "A partir do exercício 2027 (ano-calendário 2026)" (law/rfb_tabelas_2026_mq6_20261212.txt):
até 29.145,60 isento; 7,5 % parcela 2.185,92 to 33.919,80; 15 % parcela 4.729,91 to 45.012,60; 22,5 % parcela 8.105,85 to
55.976,16; 27,5 % parcela 10.904,66 above. Lei 11.482/2007 art. 1 parágrafo único (law/l11482_planalto_20261211.txt): the
annual table is the one "correspondente à soma das tabelas progressivas mensais" in force in the months of the year; with
the same XII table all of 2026 its limits are 12 x the monthly ones and its rates the monthly ones. The parcelas follow
from those limits and rates (each parcela = the previous one + the rate step x the band's lower limit: 2.185,92 +
7,5 % x 33.919,80 = 4.729,905; + 7,5 % x 45.012,60 = 8.105,85; + 5 % x 55.976,16 = 10.904,658), not from 12 x the
monthly parcelas (4.729,92 / 8.105,88 / 10.904,76), which are themselves the monthly derivation rounded to centavos;
Receita has printed its annual tables the same way since 2016 (1.713,58 / 4.257,57 / 7.633,51 / 10.432,32 against 12 x
142,80 / 354,80 / 636,13 / 869,36). The annual return (ajuste) is computed with the printed annual table, so the model's
parcelas are the in-force ones. Ticks = 1/10000 centavo. By hand: 33.919,81 -> 15 % x 33.919,81 - 4.729,91 = 358,0615;
40.000,00 -> 6.000,00 - 4.729,91 = 1.270,09 (12 x monthly would give 1.270,08); 45.012,60 -> 2.021,98; 45.012,61 ->
22,5 % - 8.105,85 = 2.021,98725; 50.000,00 -> 3.144,15; 55.976,16 -> 4.488,786; 55.976,17 -> 4.488,78675; 100.000,00 ->
27.500,00 - 10.904,66 = 16.595,34. Through decl26F (completa, Lei 9.250 art. 11-A on rendimentos of 70.000,00: 8.429,73 -
6.690,25 = 1.739,48; on 80.000,00: 8.429,73 - 7.646,00 = 783,73): rendimentos 70.000,00 with 25.000,00 deducted -> base
45.000,00 -> 2.020,09 - 1.739,48 = 280,61; with 20.000,00 deducted -> 3.144,15 - 1.739,48 = 1.404,67; rendimentos 80.000,00
-> 11.095,34 - 783,73 = 10.311,61; 100.000,00 -> 16.595,34 (no reduction above 88.200,00). -/
-- provenance: statute (Receita Federal Tabelas 2026, annual table for ano-calendário 2026, law/rfb_tabelas_2026_mq6_20261212.txt; Lei 11.482/2007 art. 1 XII and parágrafo único; Lei 9.250/1995 art. 11-A)
#guard [3391981, 4000000, 4501260, 4501261, 5000000, 5597616, 5597617, 10000000].map BrGlobal.Y2026.annual26 ==
  [358061500, 1270090000, 2021980000, 2021987250, 3144150000, 4488786000, 4488786750, 16595340000]
#guard BrGlobal.Y2026.decl26F (some false) 7000000 2500000 0 == (28061, false)
#guard BrGlobal.Y2026.decl26F (some false) 7000000 2000000 0 == (140467, false)
#guard BrGlobal.Y2026.decl26F (some false) 8000000 0 0 == (1031161, false)
#guard BrGlobal.Y2026.decl26F (some false) 10000000 0 0 == (1659534, false)
-- MQ6 statute tests: end
