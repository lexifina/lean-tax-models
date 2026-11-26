import CrGlobal.Pit

/-!
# Costa Rica 2025: impuesto a las utilidades (1200)

Source: Ley 7092 (LIR), SINALEVI version 148972.
* **art. 15 a)**: "Personas jurídicas: Treinta por ciento (30%)". The progressive small-company scale in art.15(b), subject to the annual gross-income ceiling,
  uses read official DE44772-H art.3 for2025 and DE45333-H art.3 for2026; first-six-year registration reductions remain unrepresented.
* **art. 59** (non-residents, same SINALEVI version): c) fees and personal services 25 % (Ley 9635); g) dividends
  15 % (5 % per arts. 18-19 cases, not modelled); h) interest and financial costs 15 % (Ley 10335 of 2022; 5.5 % to
  supervised foreign banks and group banks not modelled); j) technical-financial advice, patents, trademarks, franchises
  and royalties 25 %.
-/

namespace CrGlobal.Corporate
open TaxKernel TaxKernel.Global AmerCommon CrGlobal

def regime : CorpRegime :=
  { name := "Impuesto sobre las utilidades", sched := Schedule.flat 3000 }

/-- Ley7092 art15(b), annual gross/net limits: DE44772-H art3 (2025), DE45333-H art3 (2026). -/
def smallRegime (y : Nat) : CorpRegime :=
  { name := "Impuesto sobre las utilidades", sched :=
      if y ≥ 2026 then Schedule.ofUpper [(5621000, 500), (8433000, 1000), (11243000, 1500)] 2000
      else Schedule.ofUpper [(5642000, 500), (8465000, 1000), (11286000, 1500)] 2000 }

def smallEligible (y : Nat) (co : Company) : Bool :=
  co.turnover > 0 && co.turnover ≤ (if y ≥ 2026 then 119174000 else 119629000)

def regimeFor (y : Nat) (co : Company) : CorpRegime :=
  if smallEligible y co then smallRegime y else regime

def citStatute : String := "Ley 7092 art. 15 a) (30 %)"

def wht : Wht :=
  { name := "Withholding tax (non-residents)", rules := [{ kind := .interest, rateBp := 1500, statute := "Ley 7092 art. 59 h) (15 %)" }, { kind := .royalty, rateBp := 2500, statute := "Ley 7092 art. 59 j) (25 %)" }, { kind := .services, rateBp := 2500, statute := "Ley 7092 art. 59 c), j) (25 %)" }, { kind := .dividend, rateBp := 1500, statute := "Ley 7092 art. 59 g) (15 %)" }] }

def citFor (y : Nat) : Family :=
  corpFamily "1200 Impuesto sobre las utilidades" (regimeFor y)
    (fun co => if smallEligible y co then s!"Ley 7092 art. 15 b); Decreto {if y ≥ 2026 then "45333-H" else "44772-H"} art. 3: gross-income ceiling; progressive 5 %, 10 %, 15 %, 20 %" else citStatute) wht (fun _ => [])

def citF : Family :=
  { citFor 2025 with run := fun args g prev => (citFor g.year).run args g prev }

def families : List Family := [citF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.entity == .company) "losses brought forward, interest limitation and participation exemptions not modelled: taxable profit = profit + add-backs − exempt income"
  ++ when (g.entity == .company) "small-company scale uses the annual gross-income ceiling; MEIC/MAG registration and first-six-year reductions (Ley 7092 art. 15 b), Ley 10392) not inputs"
  ++ when (g.entity == .company && g.company.paymentsAbroad.any (fun p => p.kind != .interest && p.kind != .royalty && p.kind != .services && p.kind != .dividend)) "payments abroad of a kind without a rule read get no withholding"
  ++ when (g.entity == .company) "art. 59: 5 % dividend cases, 5.5 % interest to supervised foreign banks, transport/communications 8.5 %, reinsurance 5.5 % not modelled"

#guard regime.citTax { profit := 1000000 } == 300000
#guard (smallRegime 2025).citTax { profit := 5642000 } == 282100
#guard (smallRegime 2026).citTax { profit := 5621000 } == 281050
#guard (smallRegime 2025).citTax { profit := 15200000 } == 1770350
#guard (smallRegime 2026).citTax { profit := 15200000 } == 1775150
#guard !smallEligible 2025 { turnover := 119629001 }
#guard smallEligible 2026 { turnover := 119174000 }
#guard wht.amount { kind := .interest, amount := 1000000 } == 150000
#guard wht.amount { kind := .royalty, amount := 1000000 } == 250000
#guard wht.amount { kind := .services, amount := 1000000 } == 250000
#guard wht.amount { kind := .dividend, amount := 1000000 } == 150000

end CrGlobal.Corporate
