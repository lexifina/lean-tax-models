import KiGlobal.Model
import KiGlobal.Y2026.Model
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# KI: statutory corrections to the household and company lines (cover/MF, cover/MF2), 2025 and the 2026 key

* Ordinary employment income is computed by KiTax.Basic for both year keys. The owner scope block (owners/KI/personal_scope.lean.txt) lists remaining income gaps.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace KiGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + d)))) else c.raw }

/-- An adult's self-employment income raised by `d` (for models whose PIT taxes it at the scale). -/
def addSE (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with selfEmployment := a.selfEmployment + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«selfEmployment».name (toJson (TaxKernel.K.«selfEmployment».int a + d)))) else c.raw }

/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with
`prev` alone: the amounts taxed at the scale on top of the income already there. -/
def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (fld : String) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let add := fun (c : HouseholdLine) (p : Nat × Int) => if fld == "selfEmployment" then addSE c p.1 p.2 else addWages c p.1 p.2
  let c0 := prev.foldl add (m.route g)
  jsonIncomeTax (m.pit args (adds.foldl add c0)) - jsonIncomeTax (m.pit args c0)

/-- A household total split between the adults as the kernel splits investment income (half each for a couple). -/
def split (g : CanonGlobal) (x : Int) : List (Nat × Int) :=
  if 2 ≤ g.household.adults.length then [(0, half1 (pos x)), (1, half2 (pos x))] else [(0, pos x)]

/-- Each adult's self-employment income. -/
def seOf (g : CanonGlobal) : List (Nat × Int) := g.household.adults.zipIdx.map fun (a, i) => (i, pos a.selfEmployment)

/-- Who pays a household aggregate (`incomePayers.<k>.payer`: bank, company, government, fund, individual, other;
"" when not given). -/
def payerOf (g : CanonGlobal) (k : String) : String :=
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => (match o.getObjVal? k with
      | .ok f => (match f.getObjVal? TaxKernel.K.«payer».name with | .ok (.str s) => s | _ => "")
      | _ => "")
  | _ => ""

/-- The aggregate is paid by someone other than a bank or the government (a company, an individual, a fund). -/
def otherPayer (g : CanonGlobal) (k : String) : Bool :=
  let p := payerOf g k
  p == "company" || p == "individual" || p == "fund" || p == "other"

/-- The year's own family of that name run on a household aggregate as one more `incomes` record of the kind: the
charges of that record (rates, bands and dates as the family applies them), booked under `event`. -/
def viaRecord (m : GlobalModel) (args : List String) (g : CanonGlobal) (name : String) (k : IncomeKind) (x : Int)
    (event : String) : List Charge :=
  if x ≤ 0 then [] else
  match m.families.find? (·.name == name) with
  | none => []
  | some f =>
    let n := g.incomes.length
    let g' : CanonGlobal := { g with incomes := g.incomes ++ [{ kind := k, amount := x }] }
    -- L057 (reviewer D10): the record's charges by the index the making rule tags (`Charge.record`), not by the event text
    ((f.run args g' []).filter (fun c => c.record == some n)).map fun c => { c with event := event, record := none }

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  (if (m.year == 2025 || m.year == 2026) then ([]) else [])

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

/-- Pass an explicit global residence status to the household; adult status remains
more specific. Missing keys preserve the existing household exactly. -/
def residenceCanon (m : GlobalModel) (g : CanonGlobal) : HouseholdLine :=
  let c := m.route g
  if g.companyOnly || KiTax.hasResidenceFlag c.raw then c else
  let raw := ["resident", "taxResident"].foldl (fun j k =>
    match g.raw.getObjVal? k with
    | .ok .null => j
    | .ok v => j.setObjVal! k v
    | _ => j) c.raw
  { c with raw }

/-- The initial PIT implementation computes ordinary wages. Other supplied income is
listed explicitly; a company-only input has no household liability to classify. -/
def gradeC (m : GlobalModel) (g : CanonGlobal) : List String :=
  if g.companyOnly then [] else
  KiTax.unread (residenceCanon m g) ++
    (if g.incomes.any (fun i => i.amount != 0) then
      ["1100 additional income records: not modelled (grade C); ordinary household wages only are computed"] else [])

/-- The input's broad categories omit facts needed to decide exemption eligibility.
VAT Act 2013 Second Schedule (1)(d), (e), (h), (i), (j), and Tax Division
August 2024 factsheet. Current-year amendment and eligibility remain unread. -/
def vatScope (g : CanonGlobal) : List String :=
  let has := fun k => g.consumption.any (fun s => s.good == k) || g.company.sales.any (fun s => s.good == k)
  let hasValue := fun k => g.consumption.any (fun s => s.good == k && s.amount != 0) || g.company.sales.any (fun s => s.good == k && s.net != 0)
  (if hasValue .food then ["5111 VAT food: item type and exemption eligibility not determined; the existing VAT amount is shown (grade C)"] else []) ++
  (if hasValue .books then ["5111 VAT books: item type and exemption eligibility not determined; the existing VAT amount is shown (grade C)"] else []) ++
  (if hasValue .transport then ["5111 VAT transport: service type and zero-rating eligibility not determined; the existing VAT amount is shown (grade C)"] else []) ++
  (if hasValue .hotels then ["5111 VAT accommodation: recipient, agreement and duration not determined; the existing VAT amount is shown (grade C)"] else []) ++
  (if g.consumption.any (fun s => s.good == .financial && s.amount != 0) || g.company.sales.any (fun s => s.good == .financial && s.net != 0) then
    ["5111 VAT financial services: service type and exemption eligibility not determined; a broad category exemption is shown (grade C)"] else []) ++
  (if has .rent then ["5111 VAT rent: eligibility and lease facts not determined; a broad category exemption is shown (grade C)"] else []) ++
  (if has .medicines then ["5111 VAT medicines: eligibility and pharmacist-only status not determined; a broad category exemption is shown (grade C)"] else []) ++
  (if has .health then ["5111 VAT health: eligibility and provider status not determined; a broad category exemption is shown (grade C)"] else []) ++
  (if has .education then ["5111 VAT education: eligibility and institution status not determined; a broad category exemption is shown (grade C)"] else [])

/-- Business VAT uses turnover alone and does not assess registration facts. -/
def vatRegistrationScope (g : CanonGlobal) : List String :=
  if g.entity == .company && !g.company.sales.isEmpty then
    ["5111 business VAT: registration status and timing are not determined; the turnover-only calculation is shown (grade C)"]
  else []

/-- The non-resident company's inherited citation and scope are not verified. -/
def companyNonresidentScope (g : CanonGlobal) : List String :=
  if g.entity == .company && g.company.flags.contains "nonResident" && (0 < g.company.profit + g.company.addBacks - g.company.exemptIncome) then
    ["1200 non-resident company tax: current-year scope, effective period and inherited 1990 citation are not verified; the existing amount is shown (grade C)"]
  else []

/-- The 2026 VAT amendment text and current rate remain unread. -/
def vatYearScope (m : GlobalModel) (g : CanonGlobal) : List String :=
  let basket := g.consumption.any (fun s => s.amount != 0)
  let sales := g.entity == .company && g.company.sales.any (fun s => s.net != 0)
  if m.year == 2026 && (basket || sales) then
    ["5111 VAT 2026: amended statute and rate not confirmed; a 2013-based estimate is shown (grade C)"]
  else []

/-- Input-credit purpose and documentation are not determined by the generic model. -/
def vatInputCreditScope (g : CanonGlobal) : List String :=
  if g.entity == .company && KiGlobal.Consumption.vat.threshold < g.company.turnover && !g.company.sales.isEmpty && g.company.inputs.any (fun s => s.net != 0) then
    ["5111 VAT input credits: input use, documentation and current-year allocation conditions are not determined; the proportional estimate is shown (grade C)"]
  else []

/-- The listed goods may need excise treatment; the operative schedules are unread. -/
def exciseScope (g : CanonGlobal) : List String :=
  let relevant := fun (k : Good) => k == .spirits || k == .wine || k == .beer || k == .cigarettes || k == .tobaccoOther || k == .petrol || k == .diesel || k == .nonAlcoholic
  let basket := g.consumption.any (fun s => relevant s.good && (s.amount != 0 || s.quantity != 0))
  let sales := g.entity == .company && g.company.sales.any (fun s => relevant s.good && s.net != 0)
  if basket || sales then
    ["5121 excise: treatment of supplied goods is not modelled; applicability and rate are not determined (grade C)"]
  else []

/-- Insurance is a broad input category, and current exemption conditions are unread. -/
def insuranceScope (g : CanonGlobal) : List String :=
  let basket := g.consumption.any (fun s => s.good == .insurance && s.amount != 0)
  let sales := g.entity == .company && g.company.sales.any (fun s => s.good == .insurance && s.net != 0)
  if basket || sales then
    ["5111 VAT insurance: service type and current-year exemption eligibility not determined; the existing VAT amount is shown (grade C)"]
  else []

/-- The scope and version of the inherited nonresident withholding citation remain unread.
The Tax Division fact sheet and MFED page are recorded with hashes in LAW_NOTES.md. -/
def whtScope (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  let positive := fun k company => g.company.paymentsAbroad.any (fun p => p.kind == k && p.toCompany == company && 0 < p.amount)
  let has := fun company => positive .dividend company || positive .interest company || positive .royalty company || positive .services company
  (if has false then
    ["1100 withholding: current-year statutory scope and inherited citation are not verified; the existing amount is shown (grade C)"] else []) ++
  (if has true then
    ["1200 withholding: current-year statutory scope and inherited citation are not verified; the existing amount is shown (grade C)"] else []) ++
  (if positive .services false then
    ["1100 services withholding: management-service status and current-year scope are not determined; the existing amount is shown (grade C)"] else []) ++
  (if positive .services true then
    ["1200 services withholding: management-service status and current-year scope are not determined; the existing amount is shown (grade C)"] else [])

/-- Separate company income records are not folded into the supplied profit base. -/
def companyIncomeScope (g : CanonGlobal) : List String :=
  if g.entity == .company && (TaxKernel.K.«incomes».arr g.raw).any (fun i => TaxKernel.K.«amount».int i != 0) then
    ["1200 company income records: not separately added to company profit; verify whether applicable amounts are already included (grade C)"]
  else []

/-- The supplied company profit may already include interest-related adjustments. -/
def companyInterestScope (g : CanonGlobal) : List String :=
  if g.entity == .company && 0 < g.company.interestExpense then
    ["1200 company interest deduction: applicability and limitation treatment not determined; verify supplied profit and add-backs (grade C)"]
  else []

/-- The company profit base does not separately resolve dividend or share-gain treatment. -/
def companyCapitalScope (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  let c := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | .error _ => Json.null
  (if TaxKernel.K.«dividendsReceived».int c != 0 then
    ["1200 company dividend treatment: not modelled; verify whether the supplied profit includes the dividend (grade C)"] else []) ++
  (if TaxKernel.K.«shareGain».int c != 0 then
    ["1200 company share-gain treatment: not modelled; verify whether the supplied profit includes the gain (grade C)"] else []) ++
  (if TaxKernel.K.«liquidationGain».int c != 0 then
    ["1200 company liquidation-gain treatment: not modelled; verify whether the supplied profit includes the gain (grade C)"] else [])

/-- Cite the read 2026 wage schedule and identify unmodelled PIT placeholders. -/
def pit2026Citations (m : GlobalModel) (j : Json) : List Charge :=
  (m.pitCharges j).map fun ch =>
    if ch.isId legacyIncomeTaxId then
      { ch with statute := "Income Tax Act 2023 Schedule 1; Kiribati Tax Division January 2026 pamphlet p.2 (ordinary wage component)" }
    else if ch.isId legacyLocalIncomeTaxId then
      { ch with statute := "Local income-tax treatment not separately modelled; placeholder" }
    else if ch.isId legacyEmployeeSocialId then
      { ch with statute := "Kiribati Provident Fund: employee share 7.5 % of salary or wages (kpf.com.ki FAQ, read 2 December 2026)" }
    else ch

/-- Qualify a historical withholding citation whose present application is unread. -/
def whtCitationScope (f : Family) : Family :=
  { f with run := fun args g before => (f.run args g before).map fun ch =>
    if ch.bearer == .withheld && ch.isId KiGlobal.F3Company3.ita1990WhtId then
      { ch with statute := ch.statute ++ "; historical citation and current-year application are unverified (grade C)" }
    else ch }

def withMF (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map whtCitationScope ++ [family m], route := residenceCanon m,
    pitCharges := fun j => if m.year == 2026 then pit2026Citations m j else m.pitCharges j,
    -- These absences have no cited provision; leave the headings unread.
    absent := m.absent.filter (fun a => !([.sscEmployer, .payroll, .propertyRecurrent, .wealth, .estate] : List Oecd).contains a.oecd),
    -- The removed absence claims make this inherited count inaccurate.
    notes := m.notes.filter (fun n => n != "KI P7: 4 cited absences, 2 levied taxes not modelled (C)"),
    -- Restore 2026 consumption scope notes dropped by the dated plan.
    unsupported := fun args g =>
      ((m.unsupported args g ++ gradeC m g ++ vatScope g ++ vatRegistrationScope g ++ vatYearScope m g ++ vatInputCreditScope g ++ companyNonresidentScope g ++ whtScope g ++ companyIncomeScope g ++ companyInterestScope g ++ companyCapitalScope g ++
        (if m.year == 2026 then
          (KiGlobal.Consumption.unsupported args g).map (fun note => if note.startsWith "excise " then note.replace "2025" "2026" else note)
        else [])).filter (fun note => !note.startsWith "excise (Excise Tax Act) not modelled:" && !note.startsWith "insurance modelled as taxable (")) ++ exciseScope g ++ insuranceScope g }

-- base: KiGlobal.dated
def before : DatedModel := KiGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end KiGlobal.MF
