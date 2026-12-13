import EsGlobal.Y2026.PitLine
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Spain 2026: IRPF withholding on wages (retenciones) when the line asks for it (30 Nov 2026)

Withholding is a payment on account, not the tax: RIRPF (RD 439/2007, BOE-A-2007-6820, consolidated text updated
25/11/2026) arts. 80-87 fix the tipo de retención once a year for each payer (art. 82: base = the year's expected
remuneration less art. 83 reductions; art. 85: escala of art. 85.1 on the base less the same escala on the mínimo of
art. 84, capped by art. 85.3; art. 86: tipo = cuota / retribuciones x 100, two decimals; art. 87: applied to each
payment). The 2026 PIT copy already computes it (`ESTax26.withholding`, `detail.withholding`).

A line asks for it with household key `withholdingPeriod` ("year", "month" or "payslip"; also accepted on the line).
For such a line this family books, for each adult with wages, "Withholding: IRPF retención sobre rendimientos del
trabajo" for the period under 1100 and removes the annual IRPF (incomeTax, localIncomeTax and the other 1100
charges): the line's 1100 is the withholding, not the tax. "year": the year's withholding (art. 87 tipo x the year's
wages); "month": a twelfth of it; "payslip": the tipo on one ordinary payment, wages / `paymentsPerYear` (household
key, default 12; 14 with two pagas extraordinarias). Amounts in whole euros; the exact cents are in the statute text.
Other heads (2100, 2200) stay annual. New input keys: `withholdingPeriod`, `paymentsPerYear`. Lines without
`withholdingPeriod`: unchanged. Tax year 2026 only.
-/

namespace EsGlobal.Y2026.Retenciones
open TaxKernel TaxKernel.Global Lean

def period? (g : CanonGlobal) : Option String :=
  let v := (match g.household.raw.getObjVal? TaxKernel.K.«withholdingPeriod».name with
    | .ok (.str s) => s
    | _ => match g.raw.getObjVal? TaxKernel.K.«withholdingPeriod».name with | .ok (.str s) => s | _ => "").toLower
  if ["year", "month", "payslip"].contains v then some v else none

/-- A JSON number with two decimals as hundredths (cents, or basis points for a percentage). -/
def hundredths (j : Json) : Int :=
  match j with
  | .num n => (2 * n.mantissa * 100 + (10 : Int) ^ n.exponent) / (2 * (10 : Int) ^ n.exponent)
  | _ => 0

/-- (adult number, wages in euros, tipo in bp, year's importe in cents) from the PIT line's detail. -/
def rows (args : List String) (g : CanonGlobal) : List (Nat × Int × Int × Int) :=
  let d := (EsGlobal.Y2026.pitLine26 args g.household.raw).getObjValD TaxKernel.K.«detail».name
  let ws := (TaxKernel.K.«withholding@list».arr d).toList
  let adults := (TaxKernel.K.«adults».arr g.household.raw).toList
  (List.range ws.length).filterMap fun i =>
    let w := ws.getD i Json.null
    let wages := TaxKernel.K.«wages».int (adults.getD i Json.null)
    if wages ≤ 0 then none else some (i + 1, wages, hundredths (w.getObjValD TaxKernel.K.«tipo».name), hundredths (w.getObjValD TaxKernel.K.«importe».name))

/-- The period's withholding in cents. -/
def forPeriod (p : String) (payments : Int) (wages tipo importe : Int) : Int :=
  match p with
  | "month" => divR .halfUp importe 12
  | "payslip" => divR .halfUp (divR .halfUp (wages * 100) (max 1 payments) * tipo) 10000
  | _ => importe

def euros (c : Int) : String :=
  let a := if c < 0 then -c else c
  s!"{a / 100},{if a % 100 < 10 then "0" else ""}{a % 100}"

def charges (args : List String) (g : CanonGlobal) (prev : List Charge) : List Charge :=
  match period? g with
  | none => []
  | some p =>
    if g.entity != .household then [] else
    let payments := let n := TaxKernel.K.«paymentsPerYear».int g.household.raw 12; if n ≤ 0 then 12 else n
    let annual := (prev.filter (fun c => c.oecd == .pit && c.due != 0)).map fun c =>
      flatCharge c.oecd c.tax (-c.due) (event := c.event) (level := c.level) (bearer := c.bearer)
        (statute := "withholdingPeriod: the line asks for the withholding of the period, so the annual IRPF is not the line's 1100 (RIRPF arts. 80-87: withholding is a payment on account)")
    annual ++ (rows args g).map fun (i, wages, tipo, importe) =>
      let c := forPeriod p payments wages tipo importe
      flatCharge .pit "Withholding: IRPF retención sobre rendimientos del trabajo" (divR .halfUp c 100)
        (event := s!"adult {i} ({p})") (level := .central) (base := wages)
        (statute := s!"RIRPF arts. 80-87 (escala art. 85.1, mínimo art. 84, art. 85.3 cap, tipo art. 86 truncated to two decimals as the AEAT algorithm): tipo {euros tipo} %, {p} withholding {euros c} €" ++
          (if p == "payslip" then s!" on one payment of wages / {payments}" else if p == "month" then " (a twelfth of the year's)" else ""))

def family : Family :=
  { name := "1100 withholding of the period (withholdingPeriod, opusB)", covers := [], run := charges }

def unsupported (g : CanonGlobal) : List String :=
  match period? g with
  | none => []
  | some p => [s!"withholdingPeriod {p}: 1100 is the IRPF withholding of the period (RIRPF arts. 80-87), not the annual tax; one payer per adult, ordinary contract; 2100/2200 remain annual"]

-- 1 cent and rounding helpers
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard euros 37878 == "378,78" && euros 3157 == "31,57" && euros 5 == "0,05"
#guard forPeriod "month" 12 16760 226 37878 == 3157
#guard forPeriod "payslip" 14 16760 226 37878 == 2706
#guard forPeriod "year" 12 16760 226 37878 == 37878

private def lineOf (s : String) : CanonGlobal :=
  match Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
-- AEAT Retenciones 2026: €16,760 single, no children: tipo 2,26 %, €378,78 a year
private def esWh (p : String) : CanonGlobal := lineOf ("{\"id\":\"e\",\"year\":2026,\"schema\":\"global/2.0\",\"household\":{\"id\":\"e\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":16760}]" ++ p ++ "}}")
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (rows [] (esWh "")).map (fun (_, _, t, i) => (t, i)) == [(226, 37878)]
#guard (charges [] (esWh ",\"withholdingPeriod\":\"year\"") []).map (·.due) == [379]
#guard (charges [] (esWh ",\"withholdingPeriod\":\"month\"") []).map (·.due) == [32]
#guard (charges [] (esWh "") []).isEmpty

-- provenance: property (a three-decimal JSON number rounds half up to hundredths: 2.265 -> (2 x 2265 x 100 + 1000) / 2000 = 227; 2.26 -> 226; 2.2649 -> (2 x 22649 x 100 + 10000) / 20000 = 226.99 -> 226)
#guard hundredths (Json.num ⟨2265, 3⟩) == 227 && hundredths (Json.num ⟨22649, 4⟩) == 226 && hundredths (Json.num ⟨226, 2⟩) == 226
-- provenance: independent (payslip withholding with paymentsPerYear absent or 0 uses 12 payments: AEAT tipo 2,26 % on €16,760: 1,676,000 / 12 = 139,666.7 -> 139,667 cents; x 226 / 10000 = 3,156.47 -> 3,156 cents -> €32; with 14: 119,714 x 226 / 10000 = 2,705.5 -> 2,706 cents -> €27)
#guard (charges [] (esWh ",\"withholdingPeriod\":\"payslip\"") []).map (·.due) == [32]
#guard (charges [] (esWh ",\"withholdingPeriod\":\"payslip\",\"paymentsPerYear\":0") []).map (·.due) == [32]
#guard (charges [] (esWh ",\"withholdingPeriod\":\"payslip\",\"paymentsPerYear\":14") []).map (·.due) == [27]

end EsGlobal.Y2026.Retenciones
