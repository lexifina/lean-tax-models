import CuGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Cuba 2025 and 2026: Impuesto sobre Utilidades (1200)

Sources: Ley 113 (as modified to 2021) and Ley 174 (2025 budget, GOC-2024-O127).
* **Ley 174 art. 69**: "Para el cálculo del Impuesto sobre Utilidades se aplica con carácter general el tipo
  impositivo del treinta y cinco por ciento (35 %)" (exceptions in Ley 113, Ley 118 and the Mariel regulations).

**2026, Ley181 art53.1**: "con carácter general ... treinta y cinco por ciento (35 %), salvo las excepciones" in Ley113, Ley118 and Decree316. Official annual source and conditions: owners/CU/EMPLOYER_CORPORATE_EVIDENCE_REVIEW.md.

**Pass 7 (2026-11-21), withholding on payments abroad:** Ley 113/2012 del Sistema Tributario: art. 73 párr. 2: the taxable profit of a foreign legal person without a permanent establishment is its gross income; art. 98: 4 %; art. 99: whoever pays it withholds. Individuals not permanently resident: art. 27 15 % of the total income generated in Cuba; art. 33 párr. 2: a final 15 % withholding. Grade A.
-/

namespace CuGlobal.Corporate
open TaxKernel TaxKernel.Global AmerCommon CuGlobal

def regime : CorpRegime :=
  { name := "Impuesto sobre Utilidades", sched := Schedule.flat 3500 }

-- provenance: property (well-formedness of the parameter record)
theorem regime_valid : TaxKernel.Global.CorpRegime.wf regime = true := by decide

def citStatute : String := "Ley 174 (2025) art. 69; Ley 113 art. 97"

def wht : Wht :=
  { name := "Withholding tax (non-residents)", rules := [{ kind := .dividend, rateBp := 400, toCompany := some true, statute := "Ley 113/2012 arts. 73 párr. 2, 98, 99: personas jurídicas extranjeras sin establecimiento permanente 4 % of gross income, retenido por el pagador" }, { kind := .interest, rateBp := 400, toCompany := some true, statute := "Ley 113/2012 arts. 73 párr. 2, 98, 99: personas jurídicas extranjeras sin establecimiento permanente 4 % of gross income, retenido por el pagador" }, { kind := .royalty, rateBp := 400, toCompany := some true, statute := "Ley 113/2012 arts. 73 párr. 2, 98, 99: personas jurídicas extranjeras sin establecimiento permanente 4 % of gross income, retenido por el pagador" }, { kind := .services, rateBp := 400, toCompany := some true, statute := "Ley 113/2012 arts. 73 párr. 2, 98, 99: personas jurídicas extranjeras sin establecimiento permanente 4 % of gross income, retenido por el pagador" }, { kind := .dividend, rateBp := 1500, toCompany := some false, statute := "Ley 113/2012 arts. 27, 33 párr. 2: personas naturales no residentes permanentes 15 % of the total income, retención definitiva" }, { kind := .interest, rateBp := 1500, toCompany := some false, statute := "Ley 113/2012 arts. 27, 33 párr. 2: personas naturales no residentes permanentes 15 % of the total income, retención definitiva" }, { kind := .royalty, rateBp := 1500, toCompany := some false, statute := "Ley 113/2012 arts. 27, 33 párr. 2: personas naturales no residentes permanentes 15 % of the total income, retención definitiva" }, { kind := .services, rateBp := 1500, toCompany := some false, statute := "Ley 113/2012 arts. 27, 33 párr. 2: personas naturales no residentes permanentes 15 % of the total income, retención definitiva" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

/-- model review, 2 Dec 2026 (key request CU company.relatedLoanInterest; X-2a344ff6). Ley 113 art. 88 d): «los intereses de
préstamos o comisiones y cualquier otro gasto financiero, siempre que se encuentren dentro de la práctica comercial
vigente» are deductible. Company keys `relatedLoanInterest` (interest of the year on the owner's loan, already taken
off `profit`), `relatedLoanPrincipal` and `marketInterestRateBp` (the prevailing commercial rate, basis points): the
interest above principal x market rate is not deductible and is added back. All three keys are needed; else no change. -/
def interestAddBack (g : CanonGlobal) : Int :=
  if g.entity != .company then 0 else
  let co := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Lean.Json.null
  let has (k : String) : Bool := match co.getObjVal? k with | .ok _ => true | _ => false
  if !(has "relatedLoanInterest" && has "relatedLoanPrincipal" && has "marketInterestRateBp") then 0 else
  pos (TaxKernel.K.«relatedLoanInterest».int co - pos (TaxKernel.K.«relatedLoanPrincipal».int co) * pos (TaxKernel.K.«marketInterestRateBp».int co) / 10000)

/-- L057 (reviewer D9): the corporate income tax charge's typed id (the interest add-back and the 2026 citation select it by
the id; they compared its statute text with `citStatute`); never printed. -/
def citId : ChargeId := ⟨"cu.cit"⟩

/-- `corpFamily` (AmerCommon) with the CIT charge tagged `citId`. -/
def citF0 : Family :=
  { name := "1200 Impuesto sobre Utilidades", covers := [.cit, .incomeOther],
    run := fun _ g _ => if g.entity != .company then [] else
      [(regime.citCharge g.company citStatute).withId citId] ++ wht.charges g.company }

def citRun (args : List String) (g : CanonGlobal) (cs : List Charge) : List Charge :=
  let ab := interestAddBack g
  if ab == 0 then citF0.run args g cs else
  (citF0.run args { g with company := { g.company with profit := g.company.profit + ab } } cs).map fun ch =>
    if ch.oecd == .cit && ch.isId citId then
      { ch with tax := ch.tax ++ s!" (Ley 113 art. 88 d): interest above the prevailing commercial rate not deducted, {ab} added back)" }
    else ch

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
-- L057 (reviewer D9): the family is corpFamily's (same charges) with the CIT charge tagged
#guard let g : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { profit := 1000000, paymentsAbroad := [{ kind := .dividend, amount := 100000 }] } }
  ((citF0.run [] g []).map (fun c => (c.due, c.statute, c.isId citId)) ==
    ((corpFamily "1200 Impuesto sobre Utilidades" (fun _ => regime) (fun _ => citStatute) wht (fun _ => [])).run [] g []).map
      (fun c => (c.due, c.statute, c.statute == citStatute)))

def citF : Family :=
  let f : Family := { citF0 with run := citRun }
  { f with run := fun args g cs => (f.run args g cs).map fun ch =>
      if g.year == 2026 && ch.isId citId then
        { ch with statute := "Ley181 (2026) art53.1; Ley113 art97: general corporate rate, statutory exceptions apply" }
      else ch }

/-- Ley 113 arts. 305-312 (305, 306, 308 as amended by DL 93/2024), Ley 174 (2025) arts. 100-101, Ley 181 (2026)
arts. 84-85 (tab corprate, 1 Dec 2026): the contribución territorial para el desarrollo local is "uno por ciento (1 %)" of
the gross income from sales of goods and services attributed to each establishment; charged on the company's stated
turnover. -/
def territorialF : Family :=
  { name := "6000 Contribución territorial para el desarrollo local", covers := [.other],
    run := fun _ g _ =>
      if g.entity != .company || g.company.turnover ≤ 0 then [] else
      [charge .other "Contribución territorial para el desarrollo local (1 %)" g.company.turnover id (fun v => v / 100) (event := "year") (level := .local)
        (statute := if g.year == 2026 then "Ley 113 arts. 305-312 (DL 93/2024); Ley 181 (2026) arts. 84-85: 1 % of gross income from sales of goods and services"
          else "Ley 113 arts. 305-312 (DL 93/2024); Ley 174 (2025) arts. 100-101: 1 % of gross income from sales of goods and services")] }

def families : List Family := [citF, territorialF]

def absent : List Absent :=
  []

def notes : List String := []

/-- Ley113 arts305-312 (305/306/308 amended by DL93/2024),2025Ley174
arts100-101 and2026Ley181arts84-85: "uno por ciento (1 %)" on attributable
sales/service revenue. Entity classes, special bases and already-expensed amounts
need separate treatment; this family does not compute the territorial contribution. -/
def territorialUnsupported (g : CanonGlobal) : List String :=
  when (g.entity == .company && (g.company.turnover != 0 || g.company.sales.any (fun s => s.net != 0)))
    ("Contribución Territorial para el Desarrollo Local: 1 % of the stated turnover; entity classes with special bases and establishment attribution not distinguished (Ley113 arts305-312; " ++
      (if g.year == 2026 then "Ley181 (2026) arts84-85)" else "Ley174 (2025) arts100-101)"))

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.entity == .company) "company deduction scope incomplete: fiscal-loss age and required reserves (Ley113 art93), interest limitations and participation exemptions not checked; supplied lossesForward offsets positive profit"
  ++ when (g.entity == .company) "foreign-investment (Ley118), Mariel and cooperative corporate-tax regimes not modelled"
  ++ when (g.entity == .company && !g.company.paymentsAbroad.isEmpty) "dividend exemptions for foreign investment (Ley 118) and Mariel not modelled"
  ++ territorialUnsupported g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard regime.citTax { profit := 1000000 } == 350000
#guard ((territorialF.run [] { id := "x", household := { id := "x" }, entity := .company, company := { turnover := 240000000, profit := 24000000 } } []).map (·.due)) == [2400000]
#guard wht.amount { kind := .dividend, amount := 1000000 } == 40000
#guard wht.amount { kind := .interest, amount := 1000000 } == 40000
#guard wht.amount { kind := .royalty, amount := 1000000 } == 40000
#guard wht.amount { kind := .services, amount := 1000000 } == 40000
#guard wht.amount { kind := .dividend, amount := 1000000, toCompany := false } == 150000
#guard wht.amount { kind := .interest, amount := 1000000, toCompany := false } == 150000
#guard wht.amount { kind := .royalty, amount := 1000000, toCompany := false } == 150000
#guard wht.amount { kind := .services, amount := 1000000, toCompany := false } == 150000

end CuGlobal.Corporate
