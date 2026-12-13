import UyGlobal.Pit
import TaxKernel.Keys
import TaxKernel.WellFormed

/-!
# Uruguay 2025: employer special social security contributions (2200)

Source: BPS, "Tributación y recaudación de Contribuciones Especiales de Seguridad Social", edición 2026 (bps.gub.uy file
24270, fetched 2026-11-21): "Tasas de aporte jubilatorio para Industria y Comercio: Aporte personal 15 % | Aporte
patronal 7,5 %"; Fonasa "Los aportes patronales se componen de un aporte básico del 5 % y el complemento de cuota mutual
... El aguinaldo se encuentra exonerado del aporte patronal (5 %)"; Fondo de Reconversión Laboral "Desde el 1 de enero
de 2019 ... Aporte patronal 0,10 %"; Fondo de Garantía de Créditos Laborales "una tasa de 0,025 % de carácter
patronal" (ley 19.690). Grade B (official guide, 2026 edition; the rates date from 2019 or earlier). Not applied: the
tope de cotización of the jubilatorio contribution ($ 288.836 a month at 2/2026; 2025 value not reached, as in the 1.x
model), the aguinaldo exoneration from the Fonasa 5 %, and the complemento de cuota mutual.

**Pass 9 (2026-11-21):** Ley 16.713 (IMPO text, archived `uy/law/impo_ley16713.*`) art. 14 A): the régimen de solidaridad intergeneracional receives "Los aportes patronales jubilatorios sobre el total de asignaciones computables hasta $ 15.000 (quince mil pesos uruguayos) mensuales" (May 1995 values, adjusted under art. 12): the employer jubilatorio is capped; its 2025 value was not found (BPS pages, an archived copy, one search), so the cap is still not applied (upper bound for wages above it).
-/

namespace UyGlobal.Social
open TaxKernel TaxKernel.Global AmerCommon UyGlobal

def jub : Contribution := { name := "Aporte jubilatorio patronal", sched := Schedule.flat 750 }

-- provenance: property (well-formedness of the parameter record)
theorem jub_valid : TaxKernel.Contribution.wf jub = true := by decide
def fonasa : Contribution := { name := "Fonasa aporte patronal básico", sched := Schedule.flat 500 }

-- provenance: property (well-formedness of the parameter record)
theorem fonasa_valid : TaxKernel.Contribution.wf fonasa = true := by decide
def frl : Contribution := { name := "Fondo de Reconversión Laboral (patronal)", sched := Schedule.flat 10 }

-- provenance: property (well-formedness of the parameter record)
theorem frl_valid : TaxKernel.Contribution.wf frl = true := by decide
def fam1Base : Family := employerFamily "2200 BPS employer contributions" [jub, fonasa, frl] "BPS guide 2026: jubilatorio patronal 7.5 %; Fonasa 5 %; FRL 0.10 %" (inBp := 10000) (oecd := .sscEmployer) (level := .social)
-- Ley 16.713 arts. 7 C, 12 and 14 A; BPS, Tributación y recaudación de CESS, edición 2026, p. 26: "A los efectos de
-- determinar el monto imponible para la aplicación de las tasas del aporte jubilatorio personal y patronal, se debe
-- tener presente que para dependientes y no dependientes que integran el régimen mixto o el SPC, existe un monto
-- gravado tope de cotización ($ 288.836, valor 2/2026)." BPS Valores Históricos, tope C: Febrero/2024 $ 256.821,
-- Febrero/2025 $ 272.564, Febrero/2026 $ 288.836 (the preceding value applies to January). The employer's 7,5 % is
-- capped for an adult stated to belong to the mixed regime or the Sistema Previsional Común
-- (`adults[].uyMixedOrCommonPensionSystem`); twelve equal monthly wages assumed. Fonasa and FRL are not capped.
def jubMember (raw : Lean.Json) (i : Nat) : Bool :=
  match raw.getObjVal? TaxKernel.K.«adults».name with
  | .ok (.arr xs) =>
    match xs[i]? with
    | some aj =>
      match aj.getObjVal? TaxKernel.K.«uyMixedOrCommonPensionSystem».name with
      | .ok (.bool true) => true
      | _ => false
    | none => false
  | _ => false
def jubCappedBase (year : Nat) (w : Int) : Int :=
  if year ≤ 2025 then UyTax.regularJubBase w UyTax.montepioMonthlyCap24 UyTax.montepioMonthlyCap
  else UyTax.regularJubBase w UyTax.montepioMonthlyCap UyTax.montepioMonthlyCap26
def capJub (g : CanonGlobal) (cs : List Charge) : List Charge :=
  if g.entity == .company then cs else
  -- L057 (reviewer D19): the adult of each charge is read from the order `employerFamily` makes them in (per adult with
  -- wages > 0, one charge per contribution of [jub, fonasa, frl]), not from the "adult N" event text
  let owners := (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).flatMap fun ai => [jub, fonasa, frl].map fun _ => ai
  if owners.length != cs.length then cs else
  (owners.zip cs).map fun (ai, c) =>
    if c.tax != jub.name then c else
    match some ai with
    | some (a, i) =>
      if jubMember g.household.raw i then
        let b := jubCappedBase g.household.year a.wages
        let d := jub.amount b
        { c with relieved := b, gross := d, due := d,
                 statute := "Ley 16.713 arts. 7 C, 12, 14 A: aporte patronal jubilatorio 7,5 % hasta el tope de cotización (BPS tope C)" }
      else c
    | none => c
def fam1 : Family :=
  { fam1Base with run := fun a g b => capJub g (fam1Base.run a g b) }
-- L057 (reviewer D19): each adult's own cap. Two adults with 6 000 000 wages in 2026, the second stated in the mixed
-- regime: adult 1 7,5 % of 6 000 000 = 450 000; adult 2 base (min(6 000 000, 12 x 272 564) + 11 x min(6 000 000,
-- 12 x 288 836)) / 12 = (3 270 768 + 38 126 352) / 12 = 3 449 760, 7,5 % = 258 732.
def jubTestLine : TaxKernel.HouseholdLine :=
  { id := "t", year := 2026, adults := [({ wages := 6000000 } : TaxKernel.Adult), ({ wages := 6000000 } : TaxKernel.Adult)],
    raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [], Lean.Json.mkObj [("uyMixedOrCommonPensionSystem", Lean.Json.bool true)]])] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((fam1.run [] { id := "t", household := jubTestLine } []).filter (·.tax == jub.name)).map (·.due) == [450000, 258732]
-- Ley 19.690 art. 10 (in force for 2025 and 2026): "Créase una contribución especial de
-- seguridad social de 0,025% de las partidas que constituyan materia gravada" under
-- Ley 16.713 art. 153. Official text https://www.impo.com.uy/bases/leyes/19690-2018,
-- fetched 2026-11-27, SHA-256 b3abf43e2e3e6c5a3443a0632a60ed53054a08eb3f82e9b707d255b636bdc1ab.
-- The 2026 BPS CESS guide confirms the private-sector dependent-pay scope and 0.025% rate.
-- Compute with a finer denominator because Schedule.flat measures whole basis points.
def fgclAmount (w : Int) : Int := divR .down (pos w * 25) 100000
-- BPS CESS guide, edición 2026, p. 6: "personas que trabajan de forma dependiente
-- en la actividad privada". The ordinary wage input denotes covered private-sector work;
-- adults[i].uyPublicSectorEmployment records the excluded public-sector case.
def fgclCovered (raw : Lean.Json) (i : Nat) : Bool :=
  match raw.getObjVal? TaxKernel.K.«adults».name with
  | .ok (.arr xs) =>
    match xs[i]? with
    | some aj =>
      match aj.getObjVal? TaxKernel.K.«uyPublicSectorEmployment».name with
      | .ok (.bool true) => false
      | _ => true
    | none => true
  | _ => true
def fam2 : Family :=
  { name := "2200 Fondo de Garantía de Créditos Laborales", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company then
        [charge .sscEmployer "Fondo de Garantía de Créditos Laborales" g.company.payroll id
          (fun _ => payrollAmount fgclAmount g.company) (event := "payroll")
          (level := .social) (bearer := .entity) (statute := "Ley 19.690 art. 10: 0.025%")]
      else
        (g.household.adults.zipIdx.filter fun (a, i) => a.wages > 0 && fgclCovered g.household.raw i).map fun (a, i) =>
          charge .sscEmployer "Fondo de Garantía de Créditos Laborales" a.wages id fgclAmount
            (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
            (statute := "Ley 19.690 art. 10: 0.025%") }

-- Ley 16.713 art. 173: "1ª) Once veces la Base Ficta de Contribución" for
-- nondependent workers without staff; Ley 18.083 art. 87: "Fíjase en el 7,5%"
-- the generic BPS employer pension rate. Official https://www.impo.com.uy/bases/leyes/18083-2006/87,
-- fetched 2026-11-27, SHA-256 002d7943cfce46a8e9dd608fd55e20983f01c3b26b6106550acf8afd6ac3e03a.
-- UyTax.bfcCents cites the DGI-published January 2025 and 2026 BFC amounts.
def independentJub : Family :=
  { name := "2200 BPS first-category nondependent employer pension", covers := [.sscEmployer],
    run := fun _ g _ =>
      let cents := UyTax.bfcCents g.household.year
      let annualBaseCents := 11 * 12 * cents
      let annualBase := divR .halfUp annualBaseCents 100
      let due := divR .halfUp (annualBaseCents * 750) (100 * BP)
      if g.entity == .company || cents == 0 then [] else
        ((g.household.adults.zipIdx.filter fun (a, i) =>
          UyTax.adultBpsFirstCategoryFullYear g.household.raw a i).map fun (_, i) =>
          charge .sscEmployer "Aporte jubilatorio patronal no dependiente" annualBase id
            (fun _ => due) (event := s!"adult {i + 1}") (level := .social)
            (bearer := .employer) (statute := "Ley 16.713 art. 173; Ley 18.083 art. 87")) ++
        -- Ley 18.211 art. 71 (wording Ley 18.731 art. 15), BPS 2026 guide: the employer FONASA contribution of 5 % on
        -- 6.5 BPC a month for a single-owner capital-and-labour business; 2026.
        (if g.household.year != 2026 then [] else
         (g.household.adults.zipIdx.filter fun (a, i) =>
           UyTax.adultBpsFirstCategoryFullYear g.household.raw a i && UyTax.adultCapitalLabourUnipersonal g.household.raw i).map fun (_, i) =>
           let b := 65 * UyTax.bpc26 * 12 / 10
           charge .sscEmployer "Aporte patronal FONASA unipersonal (5 %)" b id (fun x => divR .halfUp (500 * x) BP)
             (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
             (statute := "Ley 18.211 art. 71 (Ley 18.731 art. 15): 5 % on 6.5 BPC a month")) }

def families : List Family := [fam1, fam2, independentJub]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.household.adults.any (·.wages > 0) || g.entity == .company) "BPS employer 7.5 % + 5 % + 0.1 % + 0.025 % without the jubilatorio cap (Ley 16.713 art. 14 A): employer jubilatorio on asignaciones up to $ 15,000 of May 1995, indexed (art. 12); 2025 value not reached: upper bound above it); aguinaldo exoneration from Fonasa and the complemento de cuota mutual not applied; FGCL 0.025 % charged at its statutory rate"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard jub.amount 1000000 == 75000
#guard fonasa.amount 1000000 == 50000
#guard frl.amount 1000000 == 1000
#guard fgclAmount 1000000 == 250
#guard fgclAmount 1359072 == 339


-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard divR .halfUp (11 * 12 * UyTax.bfcCents 2025 * 750) (100 * BP) == 17270
#guard divR .halfUp (11 * 12 * UyTax.bfcCents 2026 * 750) (100 * BP) == 18295

-- O6C pins (13 Dec 2026). Ley 16.713 art. 173 «Once veces la Base Ficta de Contribución»; Ley 18.083 art. 87
-- «Fíjase en el 7,5%»; BFC 2026 $ 1.847,96 (held uy_dgi_bfc2026_gubuy_20261127); Ley 18.211 art. 71 (Ley 18.731
-- art. 15): 5 % on 6,5 BPC a month, BPC 2026 $ 6.864.
-- provenance: statute (11 * 12 * 1 847,96 = 243 930,72 -> 243 931; 7,5 % = 18 294,80 -> 18 295;
-- FONASA: 6,5 * 6 864 * 12 = 535 392, 5 % = 26 769,6 -> 26 770)
#guard ((independentJub.run [] { id := "s", household := { id := "s", year := 2026, adults := [{ selfEmployment := 1000000 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("uyBpsFirstCategoryFullYear", Lean.Json.bool true), ("uyCapitalLabourUnipersonal", Lean.Json.bool true)]])] } } []).map (·.due)) == [18295, 26770]
#guard ((independentJub.run [] { id := "s", household := { id := "s", year := 2026, adults := [{ selfEmployment := 1000000 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("uyBpsFirstCategoryFullYear", Lean.Json.bool true), ("uyCapitalLabourUnipersonal", Lean.Json.bool true)]])] } } []).map (·.base)) == [243931, 535392]

end UyGlobal.Social

-- B3 social statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/bps_tributacion_24270.txt: "ravado tope de cotización ($ 288.836, valor 2/2026). Página 26 de 51 Tasas de aporte jubilatorio para Industria y Comercio Aporte personal Aporte patronal 15 % 7,5 % Para las prestaciones por alimenta", quoted; aporte patronal 7,5 %): earnings 10,000 and 50,000, below any ceiling, bear 750 and 3,750
#guard UyGlobal.Social.jub.amount 10000 == 750
#guard UyGlobal.Social.jub.amount 50000 == 3750
-- B3 social statute tests: end
