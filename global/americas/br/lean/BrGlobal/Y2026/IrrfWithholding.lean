import BrGlobal.Y2026.PitLine
import TaxKernel.Keys

/-!
# Brazil 2026: monthly IRRF withholding on wages when the line asks for it (30 Nov 2026)

Lei 7.713/1988 art. 7 I (withholding on wages, monthly), Lei 9.250/1995 art. 4 (monthly deductions: INSS, R$ 189,59
per dependant, or the desconto simplificado mensal) and art. 3-A (reduction from 2026, Lei 15.270/2025), with the 2026
monthly table and INSS bands: the model's `BrTax.monthlyWageTax true true BrGlobal.Y2026.inss26` (statute-checked
in `BrTax/Basic.lean`, the `--irrf-wages` mode). Wages are paid in twelve equal months (no 13th salary).

A line asks for it with household key `withholdingPeriod` ("month", "payslip": one month; "year": twelve months).
For such a line this family books "Withholding: IRRF sobre rendimentos do trabalho" for each adult with wages
(dependants on the higher earner, as the existing IRRF mode) and removes the annual tax (every 1100 charge before it).
Lines without `withholdingPeriod`: unchanged. Tax year 2026 only.
-/

namespace BrGlobal.Y2026.IrrfWithholding
open TaxKernel TaxKernel.Global Lean

def period? (g : CanonGlobal) : Option String :=
  let v := (match g.household.raw.getObjVal? TaxKernel.K.«withholdingPeriod».name with
    | .ok (.str s) => s
    | _ => match g.raw.getObjVal? TaxKernel.K.«withholdingPeriod».name with | .ok (.str s) => s | _ => "").toLower
  if ["year", "month", "payslip"].contains v then some v else none

/-- Monthly IRRF in centavos for annual wages `w` (reais) and `n` dependants. -/
def monthlyC (w : Int) (n : Nat) : Int :=
  BrTax.monthlyWageTax true true BrGlobal.Y2026.inss26 (divR .down (pos w * 100) 12) n

def charges (_args : List String) (g : CanonGlobal) (prev : List Charge) : List Charge :=
  match period? g with
  | none => []
  | some p =>
    if g.entity != .household then [] else
    let c := g.household
    let months : Int := if p == "year" then 12 else 1
    let w1 := pos c.adult1.wages
    let w2 := match c.adult2? with | some a => pos a.wages | none => 0
    let annual := (prev.filter (fun ch => ch.oecd == .pit && ch.due != 0)).map fun ch =>
      flatCharge ch.oecd ch.tax (-ch.due) (event := ch.event) (level := ch.level) (bearer := ch.bearer)
        (statute := "withholdingPeriod: the line asks for the withholding of the period, so the annual IRPF is not the 1100 of this line (Lei 7.713/1988 art. 7: monthly IRRF on wages)")
    let one := fun (i : Nat) (w : Int) (n : Nat) =>
      if w ≤ 0 then [] else
      let m := monthlyC w n
      [flatCharge .pit "Withholding: IRRF sobre rendimentos do trabalho (Lei 7.713/1988 art. 7; Lei 9.250/1995 arts. 3-A, 4)"
        (BrTax.toReais (m * months)) (event := s!"adult {i} ({p})") (base := w * months / 12)
        (statute := s!"2026 monthly table and INSS (Portaria MPS/MF 13/2026), dependants {n}: monthly R$ {m / 100},{if m % 100 < 10 then "0" else ""}{m % 100}")]
    annual ++ one 1 w1 (if w1 ≥ w2 then c.nChildren else 0) ++ one 2 w2 (if w2 > w1 then c.nChildren else 0)

def family : Family :=
  { name := "1100 IRRF wage withholding of the period (withholdingPeriod, opusB)", covers := [], run := charges }

def unsupported (g : CanonGlobal) : List String :=
  match period? g with
  | none => []
  | some p => [s!"withholdingPeriod {p}: 1100 is the monthly IRRF on wages (x12 for year), not the annual IRPF; 13th salary, other income and other monthly deductions not inputs"]

-- R$ 5,000 a month (60,000 a year) in 2026: nil after the art. 3-A reduction
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard monthlyC 60000 0 == 0

end BrGlobal.Y2026.IrrfWithholding
