import BoGlobal.Pit
import TaxKernel.Keys
import TaxKernel.WellFormed

/-!
# Bolivia 2025: IUE and IUE beneficiarios del exterior (1200)

Source: Ley 843 T.O. actualizado al 30/09/2023 (`world/.../bo/src/l843_0923.txt`): grade B.
* **art. 50**: "Las empresas … veinticinco por ciento (25%)".
* **art. 51**: payments to "beneficiarios del exterior": the net income is presumed "equivalente al 50%" of the amount,
  withheld at "la tasa del 25%": 12.5 % of the payment.
-/

namespace BoGlobal.Corporate
open TaxKernel TaxKernel.Global AmerCommon BoGlobal

def regime : CorpRegime :=
  { name := "Impuesto sobre las Utilidades de las Empresas (IUE)", sched := Schedule.flat 2500 }

-- provenance: property (well-formedness of the parameter record)
theorem regime_valid : TaxKernel.Global.CorpRegime.wf regime = true := by decide

def citStatute : String := "Ley 843 art. 50 (25 %)"

def wht : Wht :=
  { name := "Withholding tax (non-residents)", rules := [{ kind := .dividend, rateBp := 1250, statute := "Ley 843 art. 51 (25 % of a presumed 50 %)" }, { kind := .interest, rateBp := 1250, statute := "Ley 843 art. 51 (25 % of a presumed 50 %)" }, { kind := .royalty, rateBp := 1250, statute := "Ley 843 art. 51 (25 % of a presumed 50 %)" }, { kind := .services, rateBp := 1250, statute := "Ley 843 art. 51 (25 % of a presumed 50 %)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def citF : Family := corpFamily "1200 Impuesto sobre las Utilidades de las Empresas (IUE)" (fun _ => regime) (fun _ => citStatute) wht (fun _ => [])

/- Owner BO: financial surcharge, FINANCIAL_INPUTS.json.
Ley843art51ter, Ley921artUnico/finalUnica (from fiscal2017), Ley1356
additional8, official PDFs named/hashed in FINANCIAL_FIX_LAW.md.
"exceda el seis por ciento (6%)"; "veinticinco por ciento (25%)".
DS3005art3: "CR = RAI / P * 100", annual closing reported accounts.
The old decree's printed22% is superseded by the read primary-law25%.
Existing company.flags declares specific regulated legal classes; no
ordinary-liability confirmation. Native profit/equity in these classes
means literal closing ASFI RAI/patrimonio. Unknown classes/data/adjusted
positive bases are uncomputed. APS procedure is not priced by analogy. -/
def financialAsfiRoles : List String :=
  ["asfiIntermediation", "asfiLeasing", "asfiGeneralDepositWarehouse",
   "asfiInvestmentFundManager", "asfiBroker", "asfiSecuritisation"]

def financialApsRoles : List String := ["apsInsurance", "apsReinsurance"]

def financialMarker (g : CanonGlobal) : Bool :=
  (financialAsfiRoles ++ financialApsRoles ++
    ["financial", "bank", "insurance", "reinsurance", "leasing", "broker",
     "securitisation", "investmentFundManager", "generalDepositWarehouse", "unregulatedFinancial"]).any
    (fun k => g.company.flags.contains k)

def financialClassKnown (g : CanonGlobal) : Bool :=
  (financialAsfiRoles.any fun k => g.company.flags.contains k) &&
    !(financialApsRoles.any fun k => g.company.flags.contains k) &&
    !g.company.flags.contains "unregulatedFinancial"

def financialInt (g : CanonGlobal) (key : String) : Option Int := do
  let co ← (g.raw.getObjVal? TaxKernel.K.«company».name).toOption
  let raw ← (co.getObjVal? key).toOption
  match raw with
  | .num _ => (Lean.fromJson? raw : Except String Int).toOption
  | _ => none

def financialData (g : CanonGlobal) : Option (Int × Int) := do
  let rai ← financialInt g "profit"
  let equity ← financialInt g "equity"
  if equity > 0 then some (rai, equity) else none

/-- Initial priceable scope: no separate tax-base adjustments or carry-forward. -/
def financialBaseKnown (g : CanonGlobal) : Bool :=
  g.company.addBacks == 0 && g.company.exemptIncome == 0 &&
    g.company.lossesForward == 0 && g.company.dividendsReceived == 0 &&
    g.company.interestExpense == 0

def financialStatute : String :=
  "Ley843art51ter; Ley921artUnico/finalUnica (25% from fiscal2017); Ley1356additional8; DS3005art3: closing ASFI RAI/equity, strict>6%; unadjusted net taxable profit; FINANCIAL_FIX_LAW.md"

def financialF : Family :=
  { name := "1200 Alícuota Adicional IUE Financiero", covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company || !financialClassKnown g then [] else
      match financialData g with
      | none => []
      | some (rai, equity) =>
        if 100 * rai <= 6 * equity then
          [charge .cit "Alícuota Adicional IUE Financiero" 0 id (fun _ => 0)
            (statute := financialStatute)]
        else if financialBaseKnown g then
          [charge .cit "Alícuota Adicional IUE Financiero" (pos rai) id
            (fun b => divR .down (2500 * b) 10000) (statute := financialStatute)]
        else [] }

def financialNotes (g : CanonGlobal) : List String :=
  if g.entity != .company || !financialMarker g then [] else
  if !financialClassKnown g then
    ["1200 AA-IUE Financiero: complete ASFI legal class not established, or APS/mixed/unregulated class procedure not read; not computed (FINANCIAL_FIX_LAW.md)"]
  else match financialData g with
    | none => ["1200 AA-IUE Financiero: literal closing reported RAI/profit and positive patrimonio/equity not supplied as integers; profitability coefficient not computed (FINANCIAL_FIX_LAW.md)"]
    | some (rai, equity) =>
      if 100 * rai > 6 * equity && !financialBaseKnown g then
        ["1200 AA-IUE Financiero: coefficient exceeds6%, but adjusted taxable profit/credits/carry-forward treatment is outside the priced scope; not computed (FINANCIAL_FIX_LAW.md)"]
      else []

def families : List Family := [citF, financialF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.entity == .company) "losses brought forward, interest limitation and participation exemptions not modelled: taxable profit = profit + add-backs − exempt income"
  ++ when (g.entity == .company) (if financialMarker g then "the IUE additional 25 % on extractive activities not modelled" else "the IUE additional 25 % on extractive activities and the AA-IUE financial surcharge not modelled")
  ++ financialNotes g
  ++ when (g.entity == .company && g.company.paymentsAbroad.any (fun p => p.kind == .interest || p.kind == .royalty || p.kind == .services || p.kind == .dividend)) "payments abroad of a kind without a rule read get no withholding"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard regime.citTax { profit := 1000000 } == 250000
#guard wht.amount { kind := .dividend, amount := 1000000 } == 125000
#guard wht.amount { kind := .interest, amount := 1000000 } == 125000
#guard wht.amount { kind := .royalty, amount := 1000000 } == 125000
#guard wht.amount { kind := .services, amount := 1000000 } == 125000

end BoGlobal.Corporate
