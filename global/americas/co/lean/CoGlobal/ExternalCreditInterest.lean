import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead
import CoGlobal.ChargeIds
import CoGlobal.Corporate

/-! # Qualified ordinary external-credit interest withholding, 2025 and 2026

ET408/Law2010/2019art98: "créditos obtenidos en el exterior por término igual
o superior a un (1) año ... quince por ciento (15%)" of actual interest paid
or credited. Ordinary interest remains "veinte por ciento (20%)" below that
term. ET24(4),25(a),406 and408par/trans2 constrain source and recipient scope.
Original Spanish, URL, version, hash and every condition: owners/CO/FIXES.md
candidate18 and work/external_credit_source_review18.json. Both rule years.

Each company.paymentsAbroad[].coExternalCreditInterestScopeConfirmed affirms
ONE actual current-year nominal COP interest payment/credit on a direct
external loan originated from2011, by an ordinary resident company withholding
agent to an ordinary foreign company without Colombian domicile. This is
taxable Colombian-source interest economically connected with Colombia.
No ET24(4) transient import/overdraft exception or ET25(a) exempt financing,
pre2011 entitlement, financial-institution/on-lending exemption, export/trade
financing, leasing, credit security, PPP infrastructure special rate,
preferential tax jurisdiction/regime, Andean exclusion or claimed treaty
reduction applies. Contractual duration is a positive WHOLE calendar-month
term, supplied by coExternalCreditContractTermMonths, not elapsed holding.
The canonical amount must be explicit nonnegative integer actual interest
and toCompany explicitly true. Source, residence, origination, purpose,
exclusions, withholding-agent status and entitlement are documentary facts,
not inferred from the duration or a generic nonresident payment.

This computes domestic withholding liability only. Principal, company profit,
interest deductibility, foreign credits, treaty entitlement, payment/declaration
precision and general excluded loan classes require other facts. Existing
whole-COP DOWN convention retained. Missing/false flags are fully neutral;
invalid confirmed profiles retain previous charges and report uncomputed.
Other foreign payments and ordinary company income tax remain assessed.
-/
namespace CoGlobal.ExternalCreditInterest
open TaxKernel TaxKernel.Global Lean

def companyJ (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def records (g : CanonGlobal) : Array Json := TaxKernel.K.«paymentsAbroad».arr (companyJ g)
def record (g : CanonGlobal) (i : Nat) : Json := ((records g)[i]?).getD Json.null

def whole (j : Json) (key : String) : Option Int :=
  match j.getObjVal? key with
  | .ok (.num n) =>
    let denominator : Int := (10 : Int) ^ n.exponent
    if n.mantissa >= 0 && n.mantissa % denominator == 0
    then some (n.mantissa / denominator) else none
  | _ => none

def selected (g : CanonGlobal) (i : Nat) : Bool :=
  (g.year == 2025 || g.year == 2026) &&
    TaxKernel.K.«coExternalCreditInterestScopeConfirmed».bool (record g i)

def term (g : CanonGlobal) (i : Nat) : Int :=
  (whole (record g i) "coExternalCreditContractTermMonths").getD 0
def amount (g : CanonGlobal) (i : Nat) : Int :=
  (whole (record g i) "amount").getD 0

def simpleInput (g : CanonGlobal) : Bool :=
  ["businessPeriods", "businessStartedOn", "businessInterests"].any
    (fun key => match (companyJ g).getObjVal? key with
      | .error _ => false
      | .ok Json.null => false
      | _ => true)

def inputQualified (g : CanonGlobal) (i : Nat) : Bool :=
  selected g i && g.entity == .company && !simpleInput g &&
    (records g).size == g.company.paymentsAbroad.length &&
    TaxKernel.K.«kind».str (record g i) == "interest" &&
    TaxKernel.K.«toCompany».bool (record g i) &&
    (whole (record g i) "amount").isSome &&
    (whole (record g i) "coExternalCreditContractTermMonths").isSome && term g i > 0 &&
    match g.company.paymentsAbroad[i]? with
    | some p => p.kind == .interest && p.toCompany && p.amount == amount g i
    | none => false

def paymentCharge (i : Nat) (c : Charge) : Bool :=
  c.oecd == .cit && c.bearer == .withheld && c.level == .central &&
    c.isId CoGlobal.ChargeIds.WhtInterestNonResidents && c.event == s!"payment {i + 1} (interest)"

/-- Preserve prior assessments when a different class or credit already applies. -/
def compatible (m : GlobalModel) (args : List String) (g : CanonGlobal) (i : Nat) : Bool :=
  match ((m.computeGlobal args g).charges.filter (paymentCharge i)) with
  | [c] => c.base == amount g i && c.relieved == amount g i && c.credit == 0 &&
    c.gross == divR .down (amount g i * 2000) BP && c.due == c.gross
  | _ => false

def qualified (m : GlobalModel) (args : List String) (g : CanonGlobal) (i : Nat) : Bool :=
  inputQualified g i && compatible m args g i

def replaceCharge (m : GlobalModel) (args : List String) (g : CanonGlobal) (c : Charge) : Charge :=
  match (records g).toList.zipIdx.find? (fun (_, i) => paymentCharge i c) with
  | some (_, i) =>
    if !qualified m args g i then c else
    let rate := if term g i >= 12 then 1500 else 2000
    let due := divR .down (amount g i * rate) BP
    let statute := "ET408/Law2010/2019art98: ordinary taxable direct external-credit interest; actual contractual term at least one year15%, shorter20%; ET24(4)/25(a)/406/408par/trans2 source, recipient and exclusions confirmed. No exempt financing, pre2011 entitlement, leasing, PPP, preferential regime or claimed treaty reduction. Both2025/2026; official source/conditions owners/CO/FIXES.md candidate18. Whole-COP convention before declaration/payment precision."
    { c with gross := due, due := due, statute := statute }
  | none => c

def notes (m : GlobalModel) (args : List String) (g : CanonGlobal) : List String :=
  (records g).toList.zipIdx.flatMap fun (_, i) =>
    if !selected g i then [] else if !qualified m args g i then
      [s!"External credit interest uncomputed: payment {i + 1} needs confirmed ordinary resident corporate withholding-agent/taxable-source/exclusion facts, explicit foreign-company recipient, nonnegative integer actual interest and positive whole-calendar-month contract term. Prior payment charges retained; elapsed holding and generic payment facts do not establish qualification."]
    else
      [s!"External credit interest payment {i + 1}: fully confirmed ordinary taxable direct external loan originated from2011; actual contractual term {term g i} whole calendar months. Domestic liability only,15% from12months and20% below; no source exemption, PPP/preferential/Andean/treaty reduction inferred. Other payments and ordinary company tax retained; declaration/payment precision requires other facts."]

def wrap (m : GlobalModel) : GlobalModel :=
  if !(m.year == 2025 || m.year == 2026) then m else
  { m with
    families := m.families.map fun f =>
      { f with run := fun args g previous => (f.run args g previous).map (replaceCharge m args g) },
    unsupported := fun args g => m.unsupported args g ++ notes m args g }

def dated (d : DatedModel) : DatedModel := { base := wrap d.base, years := d.years.map wrap }
-- provenance: test (the interest withholding charge carries the typed id the pick reads; other kinds do not)
#guard (CoGlobal.Corporate.wht.chargeOf { kind := .interest, amount := 100, toCompany := true } 0).isId CoGlobal.ChargeIds.WhtInterestNonResidents
#guard !(CoGlobal.Corporate.wht.chargeOf { kind := .royalty, amount := 100, toCompany := true } 0).isId CoGlobal.ChargeIds.WhtInterestNonResidents
end CoGlobal.ExternalCreditInterest
