import AdGlobal.FamilyReceipts
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! Resident personal savings records, national2025/2026. IRPF9(2)(b): "persona
que sigui titular". IRPF5(j): AD resident entity/Andorran-law collective fund
"sempre que estiguin subjectes a l'impost sobre societats andorra". No individual
minimum holding or general-rate requirement in this provision. IRPF37/43:3000
minimum per recipient and10%. Original2014 text matches current operative paragraphs.
Gross cash and existing MF/receipt route remain intact. Sources: SAVINGS_REVIEW.md. -/
namespace AdGlobal.SavingsRecords
open Lean TaxKernel TaxKernel.Global

def current (g : CanonGlobal) : Bool := g.year == 2025 || g.year == 2026

def target (x : Income) : Bool := x.kind == .interest || x.kind == .dividend || x.kind == .royalty

def items (g : CanonGlobal) : List (Income × Json) :=
  g.incomes.zipIdx.filterMap fun (x,i) =>
    if target x then some (x, (TaxKernel.K.«incomes».arr g.raw).getD i Json.null) else none

def optionalBool (j : Json) (key : String) : Bool :=
  match j.getObjVal? key with
  | .error _ => true
  | .ok (.bool _) => true
  | _ => false

def payerResident (x : Income) (j : Json) : Bool := TaxKernel.K.«payerResident».bool j (!x.foreign)

def consistentSource (x : Income) (j : Json) : Bool :=
  optionalBool j "foreign" && optionalBool j "payerResident" &&
  (match j.getObjVal? TaxKernel.K.«foreign».name, j.getObjVal? TaxKernel.K.«payerResident».name with
   | .ok (.bool f), .ok (.bool r) => f != r
   | _, _ => true)

def expensesKnown (j : Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«adSavingsExpenses».name with
  | .error _ => true
  | _ => AdTax.relativeWhole j "adSavingsExpenses" true

/-- IRPF5(o), Llei5/2023art32: "deute public emes pel Principat d'Andorra".
Actual issuer fact, not any publicly guaranteed/communal/foreign debt.
National2025/2026; sources/conditions: owners/AD/PUBLIC_DEBT_REVIEW.md. -/
def publicDebt (j : Json) : Bool := TaxKernel.K.«adPrincipalityPublicDebt».bool j

def debtFactsKnown (x : Income) (j : Json) : Bool :=
  optionalBool j "adPrincipalityPublicDebt" &&
  (!publicDebt j || (x.kind == .interest && !x.foreign && payerResident x j))

/-- IRPF22(4)(a)-(d),23(3),12(2)(h): ordinary passive royalties enter savings.
Creator work and economic-activity receipts need their own classification.
National2025/2026; original/current quotes and conditions: ROYALTY_REVIEW.md. -/
def royaltyFactsKnown (x : Income) (j : Json) : Bool :=
  x.kind != .royalty || (optionalBool j "adRoyaltyOtherIncome" && !TaxKernel.K.«adRoyaltyOtherIncome».bool j)

def known (c : HouseholdLine) (x : Income) (j : Json) : Bool :=
  AdTax.relativeWhole j "amount" true && AdGlobal.FamilyReceipts.personKnown c j &&
  consistentSource x j && expensesKnown j && debtFactsKnown x j && royaltyFactsKnown x j &&
  ["adDividendPayerNotSubject", "adDividendAndorranFund", "adSavingsUnresolved"].all (optionalBool j) &&
  !TaxKernel.K.«adSavingsUnresolved».bool j

def resident (c : HouseholdLine) (j : Json) : Bool :=
  boolField ((TaxKernel.K.«adults».arr c.raw).getD (TaxKernel.K.«person».nat j) Json.null) "taxResident" true

def exemptDividend (x : Income) (j : Json) : Bool :=
  x.kind == .dividend && (payerResident x j || TaxKernel.K.«adDividendAndorranFund».bool j) &&
  !TaxKernel.K.«adDividendPayerNotSubject».bool j

def taxableFor (g : CanonGlobal) (c : HouseholdLine) (who : Nat) : Int :=
  isum ((items g).map fun (x,j) =>
    if known c x j && resident c j && x.person == who && !(exemptDividend x j || publicDebt j) then x.amount - TaxKernel.K.«adSavingsExpenses».int j else 0)

def route (m : GlobalModel) (g : CanonGlobal) : HouseholdLine :=
  let c := m.route g
  if !current g || g.entity == .company || (items g).isEmpty then c else
  let totals := Json.mkObj [("interest", toJson (isum ((g.incomes.filter (fun x => x.kind == .interest)).map (·.amount)))),
    ("dividends", toJson (isum ((g.incomes.filter (fun x => x.kind == .dividend)).map (·.amount))))]
  let byAdult := c.adults.zipIdx.map fun (_,i) => Json.mkObj [("amount", toJson (taxableFor g c i))]
  { c with raw := (c.raw.setObjVal! TaxKernel.K.«_adSavingsTotals».name totals).setObjVal! TaxKernel.K.«_adSavingsByAdult».name (Json.arr byAdult.toArray) }

def unknown (m : GlobalModel) (g : CanonGlobal) : List String :=
  if !current g || g.entity == .company then [] else
  let c := m.route g
  (items g).zipIdx.flatMap fun ((x,j),i) =>
    (if !known c x j then [s!"IRPF savings record {i+1}: amount, recipient, source or legal/expense/period facts unresolved; this record's savings tax not computed"] else []) ++
    (if AdGlobal.FamilyReceipts.personKnown c j && !resident c j then
      [s!"IRPF savings record {i+1}: nonresident recipient; separate IRNR treatment not computed"] else []) ++
    (if TaxKernel.K.«adSavingsExpenses».int j != 0 then
      [if x.kind == .royalty then s!"IRPF savings record {i+1}: declared necessary expense/eligible impairment used in net royalty income; global gross/net exclude any separate expense cash outlay" else s!"IRPF savings record {i+1}: declared necessary administration/custody/intermediary expense declared; global gross/net are before this expense cash outlay"] else []) ++
    (if x.withheld != 0 then
      [s!"IRPF savings record {i+1}: withholding settlement and foreign-tax credit not computed; gross income is before withholding"] else [])

def model (m : GlobalModel) : GlobalModel :=
  { m with route := route m, unsupported := fun args g => m.unsupported args g ++ unknown m g }
def dated (d : DatedModel) : DatedModel := { base := model d.base, years := d.years.map model }
end AdGlobal.SavingsRecords
