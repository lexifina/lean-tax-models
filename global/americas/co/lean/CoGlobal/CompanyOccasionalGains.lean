import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead
import CoGlobal.Corporate

/-! # Domestic ordinary company: qualified fixed-asset occasional gains

ET300: owned fixed assets held "por un término de dos años o más"; assets sold
"en el giro ordinario de su negocio" are not fixed assets. ET313, Law2277/2022
art32: "Fijase en quince por ciento (15%)" for companies. ET240, art10 of that
law: ordinary company income "treinta y cinco por ciento (35%)". Both2025/2026.
ET196 requires first allocating depreciable-asset gain to ordinary deduction
recovery; ET198 amortization recovery also constitutes ordinary income.
Official original words, URL, version, SHA256 and conditions: owners/CO/FIXES.md
candidate13, SOURCES.json and et_article_*_company_review.txt.

The complete disposal confirmation asserts a domestic resident ordinary
declaring company, one owned fixed asset held for at least two actual years,
current-year statutory realization and the final nonnegative taxable occasional
gain after all fiscal cost/valuation/recapture rules, included already in profit.
Ordinary recapture remains in the residual profit. No loss, listed-share
exclusion, inventory, lottery, special rate, sector surcharge or credit applies.
Nonconsolidated accounting profit equals the complete ordinary taxable profit
plus this final occasional gain, without the other ET240par6 adjustment terms.
Its UD is profit less VNGO; the ordinary35% assessment satisfies the minimum
(UD<=0 is excluded). General accounting/fiscal/group cases require other facts.

The input supplies a qualified fiscal base; historical cost is insufficient.
Missing/false confirmation is neutral. Under complete confirmation, omitted or
null amount is zero. Negative, fractional and nonnumeric bases are invalid.
Existing whole-COP DOWN convention retained; declaration/payment precision and
the computation of fiscal cost, recapture, losses or general minimum tax are
not certified by this component assessment.
-/
namespace CoGlobal.CompanyOccasionalGains
open TaxKernel TaxKernel.Global Lean

def record (g : CanonGlobal) : Json := ((TaxKernel.K.«disposals».arr g.raw)[0]?).getD Json.null
def companyJ (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name

def amountField (j : Json) (key : String) : Option Int :=
  match j.getObjVal? key with
  | .error _ => some 0
  | .ok Json.null => some 0
  | .ok (.num n) =>
    let denominator : Int := (10 : Int) ^ n.exponent
    if n.mantissa >= 0 && n.mantissa % denominator == 0
    then some (n.mantissa / denominator) else none
  | _ => none

def gain (g : CanonGlobal) : Int :=
  (amountField (record g) "coCorporateOccasionalGainTaxableBase").getD 0

def selected (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) &&
    (TaxKernel.K.«disposals».arr g.raw).any (fun j => TaxKernel.K.«coCorporateOccasionalGainScopeConfirmed».bool j)

def notListed (j : Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«listed».name with
  | .error _ => true
  | .ok Json.null => true
  | .ok (.bool b) => !b
  | _ => false

def noAdditionalIncomeRecords (g : CanonGlobal) : Bool :=
  match g.raw.getObjVal? TaxKernel.K.«incomes».name with
  | .error _ => true
  | .ok Json.null => true
  | .ok (.arr xs) => xs.isEmpty
  | _ => false

def inputQualified (g : CanonGlobal) : Bool :=
  selected g && g.entity == .company &&
    TaxKernel.K.«coCorporateOccasionalGainScopeConfirmed».bool (record g) &&
    g.incomes.isEmpty && noAdditionalIncomeRecords g && (TaxKernel.K.«disposals».arr g.raw).size == 1 &&
    (amountField (record g) "coCorporateOccasionalGainTaxableBase").isSome &&
    (amountField (companyJ g) "profit").isSome &&
    (amountField (record g) "heldMonths").isSome &&
    ((amountField (record g) "heldMonths").getD 0 >= 24) &&
    amountField (record g) "person" == some (0 : Int) && notListed (record g) &&
    ["addBacks", "exemptIncome", "dividendsReceived", "lossesForward"].all
      (fun key => amountField (companyJ g) key == some (0 : Int)) &&
    gain g <= g.company.profit && g.company.addBacks == 0 &&
    g.company.exemptIncome == 0 && g.company.dividendsReceived == 0 &&
    g.company.lossesForward == 0 &&
    match g.disposals with
    | [d] => [.home, .realEstate, .unlistedShares].contains d.kind &&
      !d.listed && d.heldMonths >= 24 && d.person == 0
    | _ => false

def ordinaryCharge (c : Charge) : Bool :=
  c.oecd == .cit && c.bearer == .entity && c.level == .central &&
    c.isId CoGlobal.Corporate.citId  -- L057 (reviewer D11): by the id its making rule sets (was: event "year" and the tax text)

def adjusted (g : CanonGlobal) : CanonGlobal :=
  let amount := gain g
  if amount == 0 then g else
  let co := (companyJ g).setObjVal! TaxKernel.K.«profit».name (toJson (g.company.profit - amount))
  { g with company := { g.company with profit := g.company.profit - amount }, raw := g.raw.setObjVal! TaxKernel.K.«company».name co }

/-- Guard the selected standard assessment against active unread overlays.
This is a runtime profile guard, not a substitute for independent source tests. -/
def compatible (m : GlobalModel) (args : List String) (g : CanonGlobal) : Bool :=
  match ((m.computeGlobal args g).charges.filter (fun c => c.oecd == .cit && c.bearer == .entity)) with
  | [c] => ordinaryCharge c && c.base == g.company.profit && c.relieved == g.company.profit &&
    c.credit == 0 && c.due == divR .down (g.company.profit * 3500) BP
  | _ => false

def qualified (m : GlobalModel) (args : List String) (g : CanonGlobal) : Bool :=
  inputQualified g && compatible m args g && compatible m args (adjusted g)

def wrapFamily (m : GlobalModel) (f : Family) : Family :=
  { f with run := fun args g previous =>
      let original := f.run args g previous
      if gain g == 0 || !qualified m args g then original else
      let changed := f.run args (adjusted g) previous
      match changed.filter ordinaryCharge with
      | [replacement] => original.map (fun c => if ordinaryCharge c then replacement else c)
      | _ => original }

def family (m : GlobalModel) : Family :=
  { name := "1200 qualified company fixed-asset occasional gains", covers := [.cit],
    run := fun args g _ =>
      if gain g == 0 || !qualified m args g then [] else
      [charge .cit "Impuesto de ganancias ocasionales (sociedades)" (gain g) id
        (fun base => divR .down (base * 1500) BP) (event := "annual fixed-asset disposal")
        (statute := "ET300 fixed asset held at least two actual years; ET313/Law2277art32:15%; ET196/198 ordinary recovery retained; ET311/312 final qualified net base; ET240 ordinary residual35%, selected nonconsolidated accounting/fiscal profile. Official sources/conditions owners/CO/FIXES.md candidate13")] }

def notes (m : GlobalModel) (args : List String) (g : CanonGlobal) : List String :=
  if !selected g then [] else
  if !qualified m args g then
    ["1200 uncomputed: declared corporate occasional gain requires one owned home/real-estate/unlisted fixed asset, actual holding at least two years, person0, nonnegative integer final gain already in complete profit, no other income/adjustment/dividend/loss inputs and a qualified ordinary35% company assessment. Fiscal/accounting/minimum/sector/credit qualifications are not inferred."]
  else
    ["Corporate fixed-asset gain: confirmed domestic ordinary nonconsolidated taxpayer, current-year realization and final taxable occasional gain already in profit; fiscal cost/recapture fully declared, residual ordinary recovery retained. Accounting/fiscal equality and zero other ET240par6 adjustment terms qualify this profile; general minimum, sector, credit, loss, inventory, listed-share and foreign cases require other facts. Whole-COP convention retained before declaration/payment precision."]

def wrap (m : GlobalModel) : GlobalModel :=
  if !(m.year == 2025 || m.year == 2026) then m else
  { m with
    families := (m.families.map (fun f => if f.covers.contains .cit then wrapFamily m f else f)) ++ [family m],
    unsupported := fun args g => m.unsupported args g ++ notes m args g }

def dated (d : DatedModel) : DatedModel := { base := wrap d.base, years := d.years.map wrap }
end CoGlobal.CompanyOccasionalGains
