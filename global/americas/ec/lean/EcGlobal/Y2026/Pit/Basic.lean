import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.WellFormed

-- Copied from the vendored 1.x `EcTax/Basic.lean` by y2026/tools/pit_copy.py (namespace EcTax26); only the
-- 2026 parameters and 2026-specific provisions are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Ecuador 2026: Impuesto a la Renta of a resident individual (personas naturales)

Sources (read 2026-11-20; 2026 personal-expenses rebate updated 2026-12):
* Ley Organica de Regimen Tributario Interno (LRTI), SRI's codified text (ultima reforma 2025-10-24, held at
  `global/y2026/research/src/ec/r3/dl/lrti_now.pdf`):
  - art. 36 a) Tabla No. 1 "IMPUESTO A LA RENTA DE PERSONAS NATURALES" (2026 brackets per SRI Resolucion
    NAC-DGERCGC25-00000043, R.O. 2.o Supl. 194, 30-12-2025);
  - unnumbered article after art. 10 ("Art. (...)", added by Ley s/n R.O. Supl. 587 of 29-11-2021; substituted by
    art. 3 of Decreto-Ley de Emergencia No. 742, R.O. Supl. 335 of 20-06-2023; lit. c substituted by art. 7 of
    Ley s/n R.O. Supl. 461 of 20-12-2023) and SRI Resolucion NAC-DGERCGC23-00000020 (4S R.O. 344, 03-07-2023):
    personal-expenses tax rebate ("rebaja por gastos personales") equal to 18% of the lesser of declared personal
    expenses and n times the January Canasta Familiar Basica (CFB), where n depends on cargas familiares
    (0 -> 7, 1 -> 9, 2 -> 11, 3 -> 14, 4 -> 17, 5+ -> 20; disability/catastrophic illness -> 100, not modelled).
    Non-refundable; qualifying children up to age 21 and dependent spouse without taxable income; shared cargas
    may be distributed between spouses without double-counting.
* INEC Boletin Tecnico N.o 01-2026-IPC (enero 2026, published 2026-02-05,
  `ecuadorencifras.gob.ec/documentos/web-inec/Inflacion/2026/enero/BOLETIN_TECNICO_IPC_2026_01.pdf`):
  January 2026 Canasta Familiar Basica (CFB) = USD 821.80.
* SRI page "Impuesto a la Renta" (`sri.gob.ec/impuesto-renta`): the base of employment income is "el ingreso gravado
  menos el valor de los aportes personales al IESS"; "Los adultos mayores se descontaran una fraccion basica gravada
  con tarifa cero" (official secondary for the LRTI art. 9 exemption).

Unit: the individual. Amounts in US dollars.

W5 pattern A (2026-11-20): when `ecIessPersonal` is not given, each adult's personal IESS contribution is 9.45 % of
wages: Resolución C.D. 515 (30 Mar 2016) Anexo Único, "Primera.- De los trabajadores del sector privado bajo relación
de dependencia ... Total Aportes 9,45 11,15 20,60" (personal / patronal / total; replacing the C.D. 501 table of 13 Nov
2015), on the whole materia gravada (no ceiling; Ley de Seguridad Social arts. 11-15 leave the rates to the Consejo
Directivo). IESS's own copies (iess.gob.ec/documents/10162/...), `ec/law/w5/`. Later C.D. resolutions were not checked
for changes to the private-sector totals. The contribution (given or computed) is now also reported as employeeSocial;
`"w5Contrib": false` restores the earlier outputs (no computed default, employeeSocial 0).
-/

namespace EcTax26
open TaxKernel

/-- LRTI art. 36 a), Tabla No. 1, Ano 2026 (Fraccion basica, Impuesto fraccion basica, % impuesto fraccion excedente). -/
def tabla2025 : List CumRow :=
  -- Y2026 (builder 2): Tabla 2026 (Res. NAC-DGERCGC25-00000043); fracción básica column derived (B)
  [⟨0, 0, 0⟩, ⟨12208, 0, 500⟩, ⟨15549, 167, 1000⟩, ⟨20188, 631, 1200⟩, ⟨26700, 1412, 1500⟩, ⟨35136, 2678, 2000⟩,
   ⟨46575, 4966, 2500⟩, ⟨62005, 8823, 3000⟩, ⟨82679, 15025, 3500⟩, ⟨109956, 24572, 3700⟩]
/-- The same table read as marginal bands. -/
def bands2025 : Schedule :=
  -- Y2026 (builder 2)
  Schedule.ofList [(0, 0), (12208, 500), (15549, 1000), (20188, 1200), (26700, 1500), (35136, 2000), (46575, 2500),
    (62005, 3000), (82679, 3500), (109956, 3700)]

-- provenance: property (well-formedness of the parameter record)
theorem bands2025_valid : TaxKernel.Schedule.wf bands2025 = true := by decide

/-- The printed table, applied literally (tax at the fraccion basica + rate on the excess), rounded to the dollar. -/
def tax2025 (base : Int) : Int := divR .halfUp (cumTicks tabla2025 base) BP

/-- First fraccion basica (the 0 % band): 12.208 USD in 2026. -/
-- Y2026 (builder 2)
def fraccionBasica : Int := 12208

/-- Y2026: Personal-expenses tax rebate rate: 18% (LRTI Art. (...) after Art. 10, substituted by
Decreto-Ley de Emergencia No. 742, R.O. Supl. 335 of 20-06-2023). -/
def rebateRate : Int := 1800

/-- Baseline CFB multiplier with 0 cargas familiares (kept for compatibility). -/
def canastasNoDependants : Int := 7

/-- Y2026: January 2026 INEC Canasta Familiar Basica (CFB) in USD cents: USD 821.80
(INEC Boletin Tecnico N.o 01-2026-IPC, enero 2026, published 5 Feb 2026; LRTI Art. (...) after Art. 10). -/
def canasta2026Cents : Int := 82180

/-- Y2026: Statutory CFB multiplier by number of cargas familiares
(LRTI Art. (...) after Art. 10 lit. a-b, Decreto-Ley de Emergencia No. 742, R.O. Supl. 335 of 20-06-2023, p. 19;
SRI Resolucion NAC-DGERCGC23-00000020, 4S R.O. 344 of 03-07-2023):
0 -> 7, 1 -> 9, 2 -> 11, 3 -> 14, 4 -> 17, 5 or more -> 20. -/
def canastasForCargas : Nat → Int
  | 0 => 7
  | 1 => 9
  | 2 => 11
  | 3 => 14
  | 4 => 17
  | _ => 20

/-- Convert a JSON number to exact USD cents (half up). -/
def numToCents (n : Lean.JsonNumber) : Int :=
  let d : Int := (10 : Int) ^ n.exponent
  (2 * n.mantissa * 100 + d) / (2 * d)

/-- Y2026: Personal-expenses rebate = 18% of min(declared personal expenses, canastas * CFB), capped at tax caused
(non-refundable per LRTI Art. (...) after Art. 10). `expenses` in whole USD, `canastaCents` in USD cents. -/
def rebateAmount (tax expenses canastas canastaCents : Int) : Int :=
  if canastaCents > 0 then
    min tax (divR .halfUp (min (pos expenses * 100) (canastas * canastaCents) * rebateRate) (BP * 100))
  else 0

structure Person where
  base : Int
  tax : Int
  rebate : Int
  net : Int
  deriving Repr

/-- Compute taxable gross income, taxable base and pre-rebate tax for one adult. -/
private def personTax (wage se rent interest iess : Int) (age : Nat) : Int × Int × Int :=
  let gross := pos wage + pos se + pos rent + pos interest
  let afterIess := pos (gross - pos iess)
  let base := if age ≥ 65 then pos (afterIess - fraccionBasica) else afterIess
  let tax := tax2025 base
  (gross, base, tax)

/-- `iess` = the person's personal IESS contributions (optional input); `expenses`/`canastaCents` = declared personal
expenses (USD) and the INEC January canasta familiar basica (USD cents); `cargas` = qualifying cargas familiares. -/
def person (wage se rent interest iess expenses canastaCents : Int) (age : Nat) (cargas : Nat := 0) : Person :=
  let (_, base, tax) := personTax wage se rent interest iess age
  let rebate := rebateAmount tax expenses (canastasForCargas cargas) canastaCents
  { base, tax, rebate, net := tax - rebate }

/-- Y2026: Discretionary allocation of shared child cargas between two adults without double-counting
(LRTI Art. (...) after Art. 10: "podran ser distribuidas entre ellos de forma discrecional, pero, en ningun caso,
dos o mas contribuyentes podran considerar a la misma carga familiar para la rebaja por gastos personales"),
choosing the split (k, childCargas - k) that maximizes the combined rebate. -/
private def bestCoupleRebates
    (t0 e0 : Int) (sp0 : Nat) (t1 e1 : Int) (sp1 : Nat) (childCargas : Nat) (canastaCents : Int) : Int × Int :=
  let eval (k : Nat) : Int × Int :=
    (rebateAmount t0 e0 (canastasForCargas (sp0 + k)) canastaCents,
     rebateAmount t1 e1 (canastasForCargas (sp1 + (childCargas - k))) canastaCents)
  (List.range (childCargas + 1)).foldl (fun best k =>
    let cur := eval k
    if cur.1 + cur.2 > best.1 + best.2 then cur else best) (eval 0)

def out (c : HouseholdLine) : Out :=
  let n := c.adults.length
  let sh := fun (x : Int) => if n == 2 then [half1 x, half2 x] else [x]
  /- W5 review pass 2 (sweep P2-6): the household-total employee contribution is allotted to the adults in
  proportion to their wages (each person's own contribution is deducted from that person's income); it was halved, which
  gave a one-earner couple half its deduction. Halves only when nobody has wages. -/
  let socW : List Int := c.adults.map (fun a => pos a.wages)
  let wsumS := sumInts socW
  let socBy (x : Int) (i : Nat) : Int :=
    if n ≤ 1 then x else if wsumS = 0 then (if i = 0 then half1 x else half2 x)
    else if i = 0 then x - divR .down (x * socW.getD 1 0) wsumS else divR .down (x * socW.getD 1 0) wsumS
  let shW := fun (x : Int) => if n == 2 then [socBy x 0, socBy x 1] else [x]
  let w5 := (c.bool? "w5Contrib").getD true
  let given := c.int? "ecIessPersonal"
  let statIess : List Int := c.adults.map fun a => divR .halfUp (945 * pos a.wages) BP
  let iess := match given with
    | some x => x
    | none => if w5 then sumInts statIess else 0
  let iessBy : List Int := match given with
    | some x => shW x
    | none => if w5 then statIess else shW 0
  let exps := (c.int? "ecPersonalExpenses").getD 0
  -- Y2026: Default CFB to January 2026 INEC figure (USD 821.80) unless explicitly overridden via `ecCanasta`.
  let canastaCents : Int :=
    match c.raw.getObjVal? TaxKernel.K.«ecCanasta».name with
    | .ok (.num num) => pos (numToCents num)
    | _ => canasta2026Cents
  -- Y2026: Qualifying child cargas familiares: "hijos hasta los 21 anos" (LRTI Art. (...) after Art. 10).
  let childCargas : Nat := (c.children.filter (fun ch => ch.age ≤ 21)).length
  let baseRows := (((c.adults.zip (sh c.rentalIncome)).zip (sh c.interest)).zip iessBy)
  let pre := baseRows.map fun (((a, r), i), s) => personTax a.wages a.selfEmployment r i s a.age
  let ps : List Person :=
    match pre with
    | [(_, b0, t0)] =>
      let r0 := rebateAmount t0 exps (canastasForCargas childCargas) canastaCents
      [{ base := b0, tax := t0, rebate := r0, net := t0 - r0 }]
    | [(g0, b0, t0), (g1, b1, t1)] =>
      -- Symmetric household expense allocation: direct to sole taxpayer, or half1/half2 ordered by tax then gross.
      let (e0, e1) :=
        if t0 > 0 && t1 == 0 then (exps, 0)
        else if t1 > 0 && t0 == 0 then (0, exps)
        else if t0 > t1 || (t0 == t1 && g0 ≥ g1) then (half1 exps, half2 exps)
        else (half2 exps, half1 exps)
      -- Y2026: Dependent spouse carga ("conyuge o pareja en union de hecho ... siempre que no perciban ingresos gravados").
      let sp0 : Nat := if c.married && g1 == 0 && g0 > 0 then 1 else 0
      let sp1 : Nat := if c.married && g0 == 0 && g1 > 0 then 1 else 0
      let (r0, r1) := bestCoupleRebates t0 e0 sp0 t1 e1 sp1 childCargas canastaCents
      [{ base := b0, tax := t0, rebate := r0, net := t0 - r0 },
       { base := b1, tax := t1, rebate := r1, net := t1 - r1 }]
    | _ =>
      pre.zipIdx.map fun ((_, b, t), idx) =>
        let r := if idx == 0 then rebateAmount t exps (canastasForCargas childCargas) canastaCents else 0
        { base := b, tax := t, rebate := r, net := t - r }
  let unsup :=
    -- Y2026 (builder 2 + cargas familiares update)
    ["2026: LRTI art. 36 a) Tabla 2026 (Res. NAC-DGERCGC25-00000043, A); the impuesto fracción básica column derived from the brackets (B)"] ++
    (if w5 then (if given.isNone then ["personal IESS 9.45 % (C.D. 515) computed on all wages; public-sector and other affiliate tables not applied"] else [])
     else ["personal IESS contributions: rate law (Ley de Seguridad Social) not reached; pass ecIessPersonal (annual household total) or the base is overstated"]) ++ [
     "personal-expenses rebate (LRTI Art. (...) after Art. 10, Res. NAC-DGERCGC23-00000020): pass ecPersonalExpenses to claim; uses Jan 2026 INEC CFB USD 821.80 (override with ecCanasta) and cargas familiares table (0->7, 1->9, 2->11, 3->14, 4->17, 5+->20) for children age <= 21 and non-earning married spouse; 100-CFB disability/catastrophic-illness cap and dependent parents not modelled"] ++
    (if c.dividends != 0 then ["dividends: LRTI art. 39.3 / withholding regime not modelled; ignored"] else []) ++
    (if c.interest != 0 then ["interest: taxed in the global base; the art. 9 exemption for deposits of a year or more not modelled"] else []) ++
    (if c.capitalGains != 0 then ["capitalGains: not modelled"] else []) ++
    (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: gross income taxed; costs and the RIMPE regime not modelled"] else []) ++
    (if c.adults.any (·.pension != 0) then ["pensions: IESS pensions exempt (LRTI art. 9) not checked; not taxed"] else [])
  Out.make c "EC" "USD" (sumInts (ps.map (·.net))) (employeeSocial := if w5 then pos iess else 0)
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (·.base))),
                Out.d "taxBeforeCredits" (sumInts (ps.map (·.tax))),
                Out.d "rebateGastosPersonales" (sumInts (ps.map (·.rebate)))])
    (unsupported := unsup)

def country : Country :=
  { code := "EC", name := "Ecuador (Impuesto a la Renta, personas naturales)", currency := "USD", year := "2026",
    compute := out }

-- Y2026 (builder 2): the 2026 table
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard tax2025 12208 == 0
#guard tax2025 15549 == 167
#guard tax2025 109956 == 24572

-- Y2026: cargas familiares multiplier table and 18% personal-expenses rebate (LRTI Art. (...) after Art. 10)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [0, 1, 2, 3, 4, 5, 6].map canastasForCargas == [7, 9, 11, 14, 17, 20, 20]
#guard rebateAmount 1482 10000 (canastasForCargas 0) 82000 == 1033
#guard rebateAmount 1482 10000 (canastasForCargas 1) 82000 == 1328
#guard rebateAmount 1482 10000 (canastasForCargas 0) canasta2026Cents == 1035
#guard rebateAmount 1482 10000 (canastasForCargas 1) canasta2026Cents == 1331
#guard rebateAmount 6905 20000 (canastasForCargas 2) canasta2026Cents == 1627
#guard rebateAmount 6905 20000 (canastasForCargas 3) canasta2026Cents == 2071
#guard rebateAmount 6905 20000 (canastasForCargas 4) canasta2026Cents == 2515
#guard rebateAmount 6905 20000 (canastasForCargas 5) canasta2026Cents == 2958
#guard rebateAmount 6905 20000 (canastasForCargas 6) canasta2026Cents == 2958
#guard rebateAmount 1482 4000 (canastasForCargas 1) canasta2026Cents == 720
#guard rebateAmount 1482 0 (canastasForCargas 1) canasta2026Cents == 0
#guard rebateAmount 1482 20000 (canastasForCargas 2) canasta2026Cents == 1482


/- Rebate without cargas: 18 % of the lesser of expenses 3 000.00 USD and 7 canastas x 821.80 = 5 752.60 USD:
0.18 x 3 000.00 = 540.00 USD; with expenses 9 137.00 the cap binds: 0.18 x 5 752.60 = 1 035.47 -> 1 035 (half up),
below the tax 5 000. -/
-- provenance: statute (Decreto-Ley 742 art. 3, law/dl742_2023_art003.md: 18 % and «multiplicado por siete (7)»)
#guard rebateAmount 5000 3000 (canastasForCargas 0) 82180 == 540
#guard rebateAmount 5000 9137 (canastasForCargas 0) 82180 == 1035

/- "The personal income tax (PIT) table applicable for year 2026 is as follows": 0-12,208 0; 12,208-15,549 5; 15,549-20,188 10; 20,188-26,700 12; 26,700-35,136 15; 35,136-46,575 20; 46,575-62,005 25; 62,005-82,679 30; 82,679-109,956 35; 109,956 onwards 37 (PwC Ecuador, Individual - Taxes on personal income, last reviewed 23 Jul 2026). Thresholds and marginal rates only; PwC prints 4,965 for the tax at 46,575 where tabla2025 holds 4966 (exact cumulation 2,678 + 20% x 11,439 = 4,965.80), so tabla2025 is not settled here. -/
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries Ecuador, 2026)
#guard fraccionBasica == 12208
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries Ecuador, 2026)
#guard bands2025 == Schedule.ofList [(0, 0), (12208, 500), (15549, 1000), (20188, 1200), (26700, 1500), (35136, 2000), (46575, 2500), (62005, 3000), (82679, 3500), (109956, 3700)]

end EcTax26
