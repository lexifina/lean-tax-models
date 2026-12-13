import TaxKernel.Global2.Attributes
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! National resident ordinary-loan withholding, 2025/2026.
Official quotes, dates, hashes and conditions: owners/KZ/FIXES.md and job
LAW_LOAN_INTEREST.md, recorded before this edit. Ordinary single-recipient,
single-borrower withholding profile; cross-agent final reconciliation unsupported.
-/
namespace KzGlobal.Interest
open TaxKernel TaxKernel.Global Lean

inductive Status | taxable | exempt | unsupported
  deriving DecidableEq, BEq

def items (c : HouseholdLine) : List IncomeItem :=
  let g := { CanonGlobal.ofCanon c with
    incomes := (TaxKernel.K.«incomes».arr c.raw).toList.map parseIncome }
  incomeItems g .interest

def residentRecipient (c : HouseholdLine) : Bool :=
  c.adults.length == 1 &&
    match ((TaxKernel.K.«adults».arr c.raw)[0]?.getD Json.null).getObjVal? TaxKernel.K.«resident».name with
    | .ok (.bool b) => b
    | .error _ => true
    | .ok .null => true
    | _ => false

/-- TC2017arts327(2),341(1)(2)-(3); TC2025arts378,430.
The ordinary company-interest profile is a bilateral loan, not a security.
Bank means a licensed domestic deposit unless an explicit loan instrument is given.
Qualified security classes carry their statutory domestic/listing conditions. -/
def status (year : Nat) (it : IncomeItem) : Status :=
  -- 2 Dec 2026: interest on a loan to a company outside Kazakhstan. Tax Code 2025 art. 378: «выплаченные (подлежащие
  -- выплате) вознаграждения» are taxable income; art. 363 подп. 1): income other than подп. 2)-4) is on the 10 % / 15 %
  -- scale; the declaration duty names persons «получившие доходы, указанные в подпункте 1) статьи 363 ..., в том числе
  -- за пределами Республики Казахстан». The deposit and listed-security exemptions need a domestic bank or exchange.
  let foreignLoan := TaxKernel.K.«payer».str it.facts "" == "company" &&
    (match it.facts.getObjVal? TaxKernel.K.«payerResident».name with | .ok (.bool false) => true | _ => false) &&
    TaxKernel.K.«instrument».str it.facts "loan" == "loan"
  if foreignLoan then .taxable else
  if it.foreign then .unsupported else
  let domestic := match it.facts.getObjVal? TaxKernel.K.«payerResident».name with
    | .ok (.bool true) => true | _ => false
  if !domestic then .unsupported else
  let payer := TaxKernel.K.«payer».str it.facts ""
  if payer != "company" && payer != "bank" then .unsupported else
  let instrument := TaxKernel.K.«instrument».str it.facts (if payer == "bank" then "deposit" else "loan")
  if instrument == "domesticDebtSecurity" || instrument == "domesticListedSecurity" then .exempt
  else if instrument == "debtSecurity" && year == 2025 then .exempt
  else if payer == "bank" && instrument == "deposit" then .exempt
  else if instrument == "loan" then .taxable
  else .unsupported

/-- 2025TC320(1): “по ставке 10 процентов”.
2026TC363(1): “до 8500-кратного ... 10 процентов”, “15 процентов” above;
Budget239art7(4): “месячный расчетный показатель – 4 325 тенге”.
TC440(2) applies the scale to the corresponding source-withheld income. -/
def amount (c : HouseholdLine) : Int :=
  if !residentRecipient c then 0 else
  let base := sumInts ((items c).filterMap fun it =>
    if status c.year it == .taxable then some it.amount else none)
  if c.year == 2025 then divR .halfUp (1000 * base) BP
  else if c.year == 2026 then
    let edge : Int := 8500 * 4325
    divR .halfUp (1000 * min base edge + 1500 * pos (base - edge)) BP
  else 0

def notes (c : HouseholdLine) : List String :=
  if (items c).isEmpty then [] else
  ["resident ordinary loan-interest withholding: one recipient/borrower annual profile, principal and securities separate; final reconciliation across reviewers and interest social deductions unsupported"] ++
  (if !residentRecipient c then ["interest recipient residence or attribution outside the supported single-resident profile; no amount inferred"] else []) ++
  ((items c).filterMap fun it => if status c.year it == .unsupported then
    some (it.event ++ ": interest payer, domestic status or instrument absent/unsupported; no bank exemption or taxable amount inferred") else none)

def add (c : HouseholdLine) (o : Out) : Out :=
  let due := amount c
  { o with
    incomeTax := o.incomeTax + due,
    detail := o.detail ++ (if due > 0 then [Out.d "interestTax" due] else []),
    unsupported := if (items c).isEmpty then o.unsupported else
      o.unsupported.filter (fun s => !(s.startsWith "interest assumed bank-deposit")) ++ notes c }

/-- Forward the existing global payer records, preserving household raw age,
sex, own-payment and deduction facts. No computed tax amount is an input. -/
def route (g : CanonGlobal) : HouseholdLine :=
  if g.entity == .company then g.household else
  let raw := match g.household.raw with | .obj _ => g.household.raw | _ => Json.mkObj []
  let payers := match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with | .ok x => x | _ => Json.null
  { g.household with
    year := g.year,
    raw := (raw.setObjVal! TaxKernel.K.«incomePayers».name payers).setObjVal! TaxKernel.K.«incomes».name (.arr (TaxKernel.K.«incomes».arr g.raw)) }

end KzGlobal.Interest
