import ClGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import ClGlobal.FamilyIds
import ClGlobal.ChargeIds

/-!
# Chile 2025: 1200 primera categoría and impuesto adicional (pilot, unchanged)

* **LIR** (DL 824, idNorma 6368, version 2025-07-01; last amendment note D.O. 14.02.2025):
  - art. 20 inc. 1 (Ley 21.210): "un impuesto de 25% … para los contribuyentes que se acojan al Régimen Pro Pyme
    contenido en la letra D) del artículo 14, la tasa será de 25%. En el caso de los contribuyentes sujetos al
    régimen del artículo 14 letra A, el impuesto será de 27%".
  - art. 14 D N° 1 (b): Pro Pyme if the 3-year average of gross income ≤ 75.000 UF (one year seen: that year's
    turnover ≤ 75,000 UF (LIR art. 14 D N° 1 letra (b)); the proPyme flag is accepted but not required).
  - art. 58 N° 2: impuesto adicional "con tasa del 35%" on dividends to non-residents; art. 63: credit = the
    first-category rate on the amounts in the base, and the non-treaty restitution "una cantidad equivalente al 35%
    del monto del referido crédito"; art. 59: royalties 30 % (inc. 1), interest 35 % (inc. 4); pass 7: services N° 2 15 % (engineering, technical and
    professional services, "sea que se presten en Chile o el exterior"; other services abroad 35 %).
-/

namespace ClGlobal.Corporate
open TaxKernel TaxKernel.Global ClGlobal

/-- 2 Dec 2026: LIR art. 14 D N° 7: a company that must leave the regime for breaking a requirement gives notice «entre el
1 de enero y el 30 de abril ... del año comercial siguiente a aquel en que ocurra el incumplimiento» and is under
letra A) «a contar del día 1 de enero del año comercial del aviso»: the year of the breach stays in the regime. The
flag `proPymePreviousYear` (the company was in the regime when the year began) keeps the rate whatever the year's
turnover; without it the turnover of the year stands for the three-year average of N° 1 (b). -/
def isProPyme (co : Company) : Bool :=
  co.flags.contains "proPymePreviousYear" || decide (co.turnover > 0 && co.turnover ≤ ufToPesos 75000)
/-- 2025 fix (2026-11-22, found by the 2026 work, FIXES_2025.md cl): Ley 21.755 (D.O. 11.07.2025) art. 25, as noted under
LIR art. 20 in LeyChile (idNorma 6368, version of 2026-11-22): the Pro Pyme rate falls "a 12,5 % para las rentas que se
perciban o devenguen durante los ejercicios 2025, 2026, y 2027" if the Ley 21.735 art. cuarto transitorio contribution
is 1 % at the close of 2025; it is (art. cuarto a): 1,0 % from the fifth month after publication, i.e. August 2025).
The 25 % of art. 20 inc. 1 was charged before the fix. -/
def idpcRate (co : Company) : Int := if isProPyme co then 1250 else 2700

def idpc (co : Company) : CorpRegime := { name := "Impuesto de primera categoría", chargeId := some ClGlobal.ChargeIds.ImpuestoDePrimeraCategoria, sched := Schedule.flat (idpcRate co) }

/-- LIR art. 31 N° 3: use a supplied eligible loss balance only against the non-dividend taxable base.
The input balance is assumed to have been evidenced and adjusted under the statute. -/
def eligibleLossInput (r : CorpRegime) (co : Company) (foreignDividends : Int) : Company :=
  let baseBeforeLosses := pos (r.beforeLosses co)
  let foreignDividendBase := min baseBeforeLosses (pos foreignDividends)
  let nonDividendBase := pos (baseBeforeLosses - foreignDividendBase)
  { co with lossesForward := min (pos co.lossesForward) nonDividendBase }

/-- art. 58 N° 2 + art. 63: impuesto adicional on a dividend paid to a non-resident out of profits taxed at `t`. -/
def adicionalDividend (t div : Int) (restitution : Bool := true) : Int :=
  let base := divR .down (pos div * BP) (BP - t)
  let credit := divR .down (t * base) BP
  pos (divR .down (3500 * base) BP - credit + (if restitution then divR .down (3500 * credit) BP else 0))

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard adicionalDividend 2700 7300 == 1745

def whtOther : Wht :=
  { name := "Impuesto adicional (retención)",
    rules := [{ kind := .royalty, rateBp := 3000, statute := "LIR art. 59 inc. 1 (30 %)" },
              { kind := .interest, rateBp := 3500, statute := "LIR art. 59 inc. 4 (35 %)" },
              { kind := .services, rateBp := 1500, statute := "LIR art. 59 inc. 4 N° 2: trabajos de ingeniería o técnicos y servicios profesionales o técnicos, en Chile o el exterior (15 %)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem whtOther_valid : TaxKernel.Global.Wht.wf whtOther = true := by decide

def corporate : Family :=
  { name := "1200 primera categoría, impuesto adicional", id := some ClGlobal.FamilyIds.fam1200PrimeraCategoriaImpuestoAdicional, covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let r := idpc g.company
      let rawCo := g.raw.getObjValD TaxKernel.K.«company».name
      let rawPay := TaxKernel.K.«paymentsAbroad».arr rawCo
      let foreignDividends := TaxKernel.K.«foreignDividendsReceived».int rawCo 0
      let co := eligibleLossInput r g.company foreignDividends
      let rateStatute := if isProPyme co then
        "LIR art. 20 inc. 1: Pro Pyme (art. 14 D) 12,5 % (Ley 21.755 art. 25, ejercicio 2025)"
        else "LIR art. 20 inc. 1: art. 14 A 27 %"
      [r.citCharge co (rateStatute ++ "; LIR art. 31 N° 3: supplied eligible CPI-adjusted loss balance offsets only the non-dividend base")]
      ++ ((co.paymentsAbroad.zipIdx.filter fun (p, _) => p.kind == .dividend).map fun (p, i) =>
            -- LIR art. 63 inc. final (version 2026-10-17): treaty resident exempt from 35 % credit restitution
            let hasTreaty := TaxKernel.K.«treaty».bool (rawPay.getD i Lean.Json.null) false
            let restit := !isProPyme co && !hasTreaty
            charge (if p.toCompany then .cit else .pit) "Impuesto adicional (dividendos)" p.amount id
              (fun x => adicionalDividend (idpcRate co) x restit) (event := s!"payment {i + 1} (dividend)") (bearer := .withheld)
              (statute := if isProPyme co then "LIR art. 58 N° 2, art. 63; Pro Pyme credit has no restitution (SII Circular 53/2025)"
                else if hasTreaty then "LIR art. 58 N° 2, art. 63 inc. final: treaty resident exempt from 35 % IDPC credit restitution (100 % credit)"
                else "LIR art. 58 N° 2, art. 63: ordinary 14 A credit subject to 35 % restitution"))
      ++ whtOther.charges { co with paymentsAbroad := co.paymentsAbroad.filter (·.kind != .dividend) } }

def families : List Family := [corporate]
def absent : List Absent := []
def notes : List String := ["Chile 2025 (pilot integrated in R2): LIR, DL 825 and Ley 16.271 as in force on 2025-07-01"]
def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.company.lossesForward ≠ 0 then ["loss carryforward: supplied balance is assumed eligible and CPI-adjusted; identify foreign dividends separately; first-paragraph evidence, ownership-change conditions, year ordering and unused balance are not computed"] else [])
  ++ (if g.company.debt ≠ 0 then ["thin capitalisation (LIR art. 41 F, 35 % on excess interest) not modelled"] else [])
  ++ (if g.company.paymentsAbroad.any (·.kind == .services) then ["services abroad taken as technical or professional (LIR art. 59 N° 2, 15 %): other services 35 % and the art. 59 N° 2 exemptions (freight, commissions on exports ...) not distinguished"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (idpc { profit := 100000000 }).citTax { profit := 100000000 } == 27000000
-- 2025 fix (2026-11-22): Pro Pyme 12,5 % (was 25 000 000 at 25 %)
#guard (idpc { profit := 100000000, flags := ["proPyme"], turnover := 500000000 }).citTax { profit := 100000000 } == 12500000

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard whtOther.amount { kind := .services, amount := 1000000 } == 150000

end ClGlobal.Corporate
