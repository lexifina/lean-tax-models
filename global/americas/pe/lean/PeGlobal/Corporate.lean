import PeGlobal.Pit

/-!
# Peru 2025: impuesto a la renta de tercera categoría and non-domiciled withholding (1200)

Source: TUO de la Ley del Impuesto a la Renta, SUNAT chapters (copy).
* **art. 55**: "la tasa de veintinueve coma cincuenta por ciento (29,50%)".
* **art. 56** (non-domiciled legal persons): dividends "cinco por ciento (5%)"; d) "Regalías: treinta por ciento
  (30%)"; interest 30 % (4,99 % for qualifying foreign loans: flagged).

Company service payments: TUO LIR arts. 56 f), 56 j), 76 and Reglamento art. 4-A c), read in official SUNAT PDFs: other Peruvian-source company income 30 %; qualifiedTechnicalAssistance supplies the technical-assistance definition, Peruvian use and any required audit report for 15 %. Individual service categories remain uncomputed separately.

Sources: https://www.sunat.gob.pe/legislacion/renta/ley/capvii.pdf ; https://www.sunat.gob.pe/legislacion/renta/ley/capx.pdf ; https://www.sunat.gob.pe/legislacion/renta/regla/cap2.pdf .
-/

namespace PeGlobal.Corporate
open TaxKernel TaxKernel.Global AmerCommon PeGlobal

def regime : CorpRegime :=
  { name := "Impuesto a la renta (tercera categoría)", sched := Schedule.flat 2950 }

def citStatute : String := "TUO LIR art. 55 (29,5 %)"

def wht : Wht :=
  { name := "Withholding tax (non-residents)", rules := [{ kind := .dividend, rateBp := 500, statute := "TUO LIR art. 56 (5 %)" }, { kind := .royalty, rateBp := 3000, statute := "TUO LIR art. 56 d) (30 %)" }, { kind := .interest, rateBp := 3000, statute := "TUO LIR art. 56 (30 %; 4,99 % qualifying loans not modelled)" }, { kind := .services, rateBp := 1500, statute := "TUO LIR art. 56 f) (D. Leg. 1120): asistencia técnica 15 %" }] }

/-- The flag supplies the statutory service definition, Peruvian use and any required audit report. -/
def whtFor (co : Company) : Wht :=
  { wht with rules := wht.rules.flatMap fun r =>
      if r.kind == .services then
        [{ r with toCompany := some false },
         if co.flags.contains "qualifiedTechnicalAssistance" then
           { r with toCompany := some true, rateBp := 1500, statute := "TUO LIR art. 56 f), art. 76; Reglamento art. 4-A c): qualifying technical assistance 15 %; statutory conditions supplied" }
         else
           { r with toCompany := some true, rateBp := 3000, statute := "TUO LIR art. 56 j), art. 76: other Peruvian-source company service income 30 %" }]
      else [r] }

def citFamilyFor (selected : Wht) : Family := corpFamily "1200 Impuesto a la renta (tercera categoría)" (fun _ => regime) (fun _ => citStatute) selected (fun _ => [])

/-- BR-PE Convention arts. 11(2), 12(2): "15 por cento do montante bruto".
    Decreto 7.020/2009; art. 28(2)(a), PE effective 1 January 2010, including 2025/2026.
    Existing payment `treaty = true` asserts applicable treaty treatment, including residence,
    beneficial ownership, ordinary agreed amount and absence of the arts. 11/12 exclusions;
    residence alone does not establish entitlement. Generic services are outside this ceiling.
    Held official text/hash and condition inventory: ownpe/LAW.md. -/
def whtForPayment (g : CanonGlobal) (i : Nat) : Wht :=
  let ordinary := whtFor g.company
  let facts := paymentXOf g i
  if g.year >= 2010 && facts.recipientState == "BR" && facts.treaty == some true then
    { ordinary with rules := ordinary.rules.map fun r =>
        if r.kind == .interest || r.kind == .royalty then
          { r with rateBp := min r.rateBp 1500,
            statute := r.statute ++ "; BR-PE Convention arts. 11(2), 12(2): 15 por cento do montante bruto; art. 28(2)(a), effective 2010, applies 2025/2026; applicable treaty treatment supplied on payment" }
        else r }
  else ordinary

def citF : Family :=
  let standard := citFamilyFor wht
  { standard with run := fun a g p =>
      let ordinary := (citFamilyFor (whtFor g.company)).run a g p
      if g.entity == .company then
        ordinary.filter (fun ch => ch.bearer != .withheld) ++
          g.company.paymentsAbroad.zipIdx.map (fun (payment, i) =>
            (whtForPayment g i).chargeOf payment i)
      else ordinary }

def families : List Family := [citF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.entity == .company) "losses brought forward, interest limitation and participation exemptions not modelled: taxable profit = profit + add-backs − exempt income"
  ++ when (g.entity == .company) "RMT and RER regimes for small companies not modelled"
  ++ when (g.entity == .company && !g.company.paymentsAbroad.isEmpty) "TUO LIR: company services are treated as other Peruvian-source income (art. 56 j), 30 %); qualifiedTechnicalAssistance asserts every company service payment satisfies art. 56 f), Reglamento art. 4-A c), Peruvian use and the audit-report requirement above 140 UIT; individual service categories and foreign-source services are not separately computed"

#guard regime.citTax { profit := 1000000 } == 295000
#guard wht.amount { kind := .dividend, amount := 1000000 } == 50000
#guard wht.amount { kind := .royalty, amount := 1000000 } == 300000
#guard wht.amount { kind := .interest, amount := 1000000 } == 300000
#guard wht.amount { kind := .services, amount := 1000000 } == 150000

end PeGlobal.Corporate
