import TaxKernel.Global2

/-!
# Bolivia ITF: declared foreign-currency bank movements, 2025
Owner generator input: ITF_INPUTS.json / generate_itf.py; source dossier ITF_SCOPE_LAW.md.
Ley3446 arts2(a)/5/6/9(c), DS28815 arts3(a)/6(I)(c)/6(II)/7;
Ley1546 art9(I) extends the tax through2028. Rate: "cero punto treinta
por ciento (0.30%)". Savings: "saldo ... al momento inmediatamente
anterior al abono o débito ... menor o igual a $us. 2.000".
Bounds in USD cents cover every reported savings movement. Authorization
is the applicable generic SIN authorization communicated to the bank,
not an individual application. Ordinary bank tax needs no such flag.
2026 calculation is uncomputed pending the operative original repeal law.
-/

namespace BoGlobal.K4Attr13
open TaxKernel TaxKernel.Global

def name : String := "6000 Impuesto a las Transacciones Financieras (ITF) (reviewer K4)"
def tax : String := "Impuesto a las Transacciones Financieras (ITF)"
def citation : String :=
  "Ley3446arts2(a)/5/6/9(c); DS28815arts3(a)/6(I)(c)/6(II)/7; Ley1546art9(I); 2025: 0.30%; savings prior balance <=USD2000 and effective generic SIN authorization; ITF_SCOPE_LAW.md"

def levies25 : List FxFlowLevy :=
  [.household, .company].flatMap fun entity =>
    [.bankDebits, .bankCredits].map fun flow =>
      { levy := { flow, oecd := .other, tax, rateNum := 3, rateDen := 1000,
                  entity := some entity, statute := citation } }

def value? (g : CanonGlobal) (key : String) : Option Lean.Json := do
  let o ← flowsObj? g.raw
  (o.getObjVal? key).toOption

def int? (g : CanonGlobal) (key : String) : Option Int := do
  let v ← value? g key
  match v with
  | .num _ => (Lean.fromJson? v : Except String Int).toOption
  | _ => none

def present (g : CanonGlobal) (key : String) : Bool :=
  match value? g key with | none | some .null => false | _ => true

def bool? (g : CanonGlobal) (key : String) : Option Bool :=
  match value? g key with | some (.bool b) => some b | _ => none

def boundValid (g : CanonGlobal) (key : String) : Bool :=
  !present g key || match int? g key with | some n => n >= 0 | none => false

/-- Some true: all savings eligible; some false: none eligible; none: unknown mix. -/
def savingsStatus (g : CanonGlobal) : Option Bool :=
  let lower := int? g "boSavingsMinPriorBalanceUSDCents"
  let upper := int? g "boSavingsMaxPriorBalanceUSDCents"
  if !boundValid g "boSavingsMinPriorBalanceUSDCents" ||
     !boundValid g "boSavingsMaxPriorBalanceUSDCents" then none else
  if (match lower, upper with | some lo, some hi => decide (lo > hi) | _, _ => false) then none else
  if (match lower with | some lo => decide (lo > 200000) | _ => false) then some false else
  match bool? g "boSavingsAuthorizationActive" with
  | some false => some false
  | some true =>
    if (match upper with | some hi => decide (hi <= 200000) | _ => false) then some true else none
  | none => none

def inReadYear (g : CanonGlobal) : Bool :=
  g.year == 2025 && (flowsDate g.raw == "" || (flowsDate g.raw).startsWith "2025-")

/-- Gross known foreign flow, less only a proven exemption or unpriced savings component. -/
def priced (g : CanonGlobal) (flow savings : Flow) : Option (Int × Int × Bool) := do
  if !inReadYear g then none else
  let total ← int? g flow.key
  if total < 0 then none else
  let bp ← int? g "foreignCurrencyBp"
  if bp < 0 || bp > 10000 then none else
  let gross := divR .down (total * bp) 10000
  if g.entity == .company || !present g savings.key then some (gross, 0, false) else
  let amount ← int? g savings.key
  if amount < 0 || amount > total then none else
  let part := divR .down (amount * bp) 10000
  if amount == 0 then some (gross, 0, false) else
  match savingsStatus g with
  | some true => some (gross, part, false)
  | some false => some (gross, 0, false)
  | none => some (gross, part, true)

def pairs : List (Flow × Flow) :=
  [(.bankDebits, .savingsDebits), (.bankCredits, .savingsCredits)]

def charges25 (g : CanonGlobal) : List Charge :=
  pairs.flatMap fun (flow, savings) =>
    match priced g flow savings with
    | none => []
    | some (gross, part, unknown) =>
      if unknown && gross == part then [] else
      [charge .other tax (if unknown then max 0 (gross - part) else gross)
        (fun b => max 0 (b - (if unknown then 0 else part)))
        (fun b => divR .down (b * 3) 1000) (event := "flows")
        (statute := citation ++ (if unknown then "; known ordinary component only; savings component not computed" else ""))]

def family25 : Family :=
  { name, covers := [.other], run := fun _ g _ => charges25 g }

def notes25 (g : CanonGlobal) : List String :=
  fxFlowNotes levies25 g ++ pairs.flatMap fun (flow, savings) =>
    if !present g flow.key then [] else
    let lead := s!"6000 {tax}: {flow.key}: not computed: "
    match priced g flow savings with
    | none => [lead ++ "literal nonnegative amounts, valid foreign share, savings subset, or 2025 event scope not established (ITF_SCOPE_LAW.md)"]
    | some (_, _, unknown) =>
      (if unknown then [lead ++ "savings prior-balance bounds/effective generic authorization do not establish all movements' treatment (ITF_SCOPE_LAW.md)"] else []) ++
      (if (int? g "foreignCurrencyBp").getD 10000 < 10000 && (int? g flow.key).getD 0 > 0 then
        [lead ++ "domestic value-maintained currency in the remainder not identified; only declared foreign portion priced (ITF_SCOPE_LAW.md)"] else [])

def family26 : Family := { name, covers := [.other], run := fun _ _ _ => [] }
def notes26 (g : CanonGlobal) : List String :=
  fxFlowNotes levies25 g ++
    (if pairs.any (fun p => present g p.1.key) then
      ["6000 Impuesto a las Transacciones Financieras (ITF): not computed: 2026 original repeal law/publication and event scope not read; no annual proration inferred (ITF_SCOPE_LAW.md)"] else [])

end BoGlobal.K4Attr13
