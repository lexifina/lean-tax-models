import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead
import CoGlobal.Corporate

/-! # Qualified national-company direct foreign income tax credit, 2025/2026

ET254/Law2010/2019art93: "impuesto pagado en el extranjero ... sobre esas mismas
rentas ... descuento no exceda ... impuesto ... en Colombia por esas mismas
rentas"; foreign rents must be depurated "imputando ingresos, costos y gastos".
ET240/Law2277/2022art10 ordinary rate "treinta y cinco por ciento (35%)".
ET259 credit cannot exceed basic income tax. ET188: "cero por ciento (0%) a
partir ...2021" presumptive income; thus no positive ET259 presumptive floor.
ET240par6 minimum "quince por ciento (15%)", with ID=INR+DTC-IRP and DTC
including ET254. Both2025/2026. Official Spanish/URL/version/hash/conditions:
owners/CO/FIXES.md candidate20/work/direct_foreign_credit_source_review20.json.

company.coDirectForeignIncomeTaxCreditScopeConfirmed affirms an ordinary
national resident declaring company, ONE actual current-year foreign-source
ordinary nondividend income category/jurisdiction, already included in complete
profit after attributable income/cost/expense allocation. Its final nonnegative
COP taxable net is coDirectForeignTaxableNetIncome. Actual final foreign income
tax paid in this SAME year on that SAME income is coDirectForeignIncomeTaxPaid.
Both required integer amounts, including explicit zero. No unpaid liability,
other tax, refundable/disputed overpayment, expense/credit double claim,
carryforward, foreign dividend/underlying credit, ECE attributed income, treaty
exempt income, other credit, SIMPLE, special/sector rate or loss adjustment.
Documentary payment/source/tax character/allocation proof is external.

Nonconsolidated accounting/fiscal equality: UC=ordinary profit=UD>0, and all
other UD terms/IRP are zero; no other DTC. The ET254 credit is added back in ID,
so ID remains the ordinary precredit tax. Runtime guard requires ID>=15%UD;
no general accounting/group/minimum calculation is inferred. Other foreign
payments and tax heads remain assessed. Declaration/payment precision and
foreign tax law/rate are not computed; whole-COP DOWN convention retained.
Missing/false flag is neutral; invalid profiles retain prior tax/uncomputed.
-/
namespace CoGlobal.DirectForeignTaxCredit
open TaxKernel TaxKernel.Global Lean

def companyJ (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def whole (j : Json) (key : String) : Option Int :=
  match j.getObjVal? key with
  | .ok (.num n) =>
    let denominator : Int := (10 : Int) ^ n.exponent
    if n.mantissa >= 0 && n.mantissa % denominator == 0
    then some (n.mantissa / denominator) else none
  | _ => none

def neutralAmount (j : Json) (key : String) : Bool :=
  match j.getObjVal? key with
  | .error _ => true
  | .ok Json.null => true
  | _ => whole j key == some (0 : Int)

def emptyRecords (g : CanonGlobal) (key : String) : Bool :=
  match g.raw.getObjVal? key with
  | .error _ => true
  | .ok Json.null => true
  | .ok (.arr xs) => xs.isEmpty
  | _ => false

def simpleInput (g : CanonGlobal) : Bool :=
  ["businessPeriods", "businessStartedOn", "businessInterests"].any
    (fun key => match (companyJ g).getObjVal? key with
      | .error _ => false
      | .ok Json.null => false
      | _ => true)

def selected (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) &&
    TaxKernel.K.«coDirectForeignIncomeTaxCreditScopeConfirmed».bool (companyJ g)
def foreignNet (g : CanonGlobal) : Int :=
  (whole (companyJ g) "coDirectForeignTaxableNetIncome").getD 0
def paid (g : CanonGlobal) : Int :=
  (whole (companyJ g) "coDirectForeignIncomeTaxPaid").getD 0
def credit (g : CanonGlobal) : Int := min (paid g) (divR .down (foreignNet g * 3500) BP)

def inputQualified (g : CanonGlobal) : Bool :=
  selected g && g.entity == .company && !simpleInput g &&
    !(g.year == 2026 && ["financial", "extraction"].contains
      (TaxKernel.K.«coCompanyWealthSector2026».str (companyJ g))) &&
    g.incomes.isEmpty && g.disposals.isEmpty && g.transfers.isEmpty &&
    ["incomes", "disposals", "transfers"].all (emptyRecords g) &&
    (whole (companyJ g) "coDirectForeignTaxableNetIncome").isSome &&
    (whole (companyJ g) "coDirectForeignIncomeTaxPaid").isSome &&
    whole (companyJ g) "profit" == some g.company.profit && g.company.profit > 0 &&
    foreignNet g <= g.company.profit &&
    ["addBacks", "exemptIncome", "dividendsReceived", "lossesForward"].all
      (neutralAmount (companyJ g)) &&
    g.company.addBacks == 0 && g.company.exemptIncome == 0 &&
    g.company.dividendsReceived == 0 && g.company.lossesForward == 0

def ordinaryCharge (c : Charge) : Bool :=
  c.oecd == .cit && c.bearer == .entity && c.level == .central &&
    c.isId CoGlobal.Corporate.citId  -- L057 (reviewer D11): by the id its making rule sets (was: event "year" and the tax text)

def compatible (m : GlobalModel) (args : List String) (g : CanonGlobal) : Bool :=
  match ((m.computeGlobal args g).charges.filter (fun c => c.oecd == .cit && c.bearer == .entity)) with
  | [c] => ordinaryCharge c && c.base == g.company.profit && c.relieved == g.company.profit &&
    c.credit == 0 && c.gross == divR .down (g.company.profit * 3500) BP && c.due == c.gross &&
    c.gross * 100 >= g.company.profit * 15 && credit g <= c.gross
  | _ => false

def qualified (m : GlobalModel) (args : List String) (g : CanonGlobal) : Bool :=
  inputQualified g && compatible m args g

def wrap (m : GlobalModel) : GlobalModel :=
  if !(m.year == 2025 || m.year == 2026) then m else
  let families := m.families.map fun f =>
    { f with run := fun args g previous =>
      let original := f.run args g previous
      if !qualified m args g then original else
      original.map fun c =>
        if !ordinaryCharge c then c else
        let creditAmount := credit g
        let due := c.gross - creditAmount
        let statute := c.statute ++ "; ET254/Law2010/2019art93 direct actual same-year foreign income-tax credit on same ordinary income, capped at Colombian35% of allocated taxable foreign net; ET259 basic tax cap/ET188 zero presumptive from2021; ET240par6 ID includes ET254 credit, qualified UD/UC equality. Both2025/2026; official source/conditions owners/CO/FIXES.md candidate20. Payment/allocation/ordinary scope documented externally; declaration precision outside."
        let revised : Charge := { c with credit := creditAmount, due, statute }
        revised }
  let unsupported := fun args g => m.unsupported args g ++
    (if !selected g then [] else if !qualified m args g then
      ["Direct foreign income tax credit uncomputed: national ordinary company, positive complete profit/UC/UD equality, explicit integer allocated foreign net and actual same-year income tax paid, no other adjustments/income/transfer/disposal/SIMPLE records and compatible ordinary assessment required. Source/payment/tax character/no double claim not inferred; prior taxes retained."]
     else ["Direct foreign income tax credit: confirmed actual same-year foreign tax on same ordinary foreign-source income; final net after allocated income/costs/expenses already included in profit. Credit capped by Colombian tax on that net; no dividend/ECE/carryforward/exempt/treaty/other-credit case. In qualified nonconsolidated UC=UD=profit profile, ET254credit is added back in ID, so statutory minimum remains satisfied. Other tax/payment heads preserved; declaration/payment precision outside."])
  { m with families, unsupported }

def dated (d : DatedModel) : DatedModel := { base := wrap d.base, years := d.years.map wrap }
end CoGlobal.DirectForeignTaxCredit
