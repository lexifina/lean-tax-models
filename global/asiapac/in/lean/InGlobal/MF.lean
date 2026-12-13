import InGlobal.Model
import InGlobal.CxxConcepts
import InGlobal.Y2026.Model
import InGlobal.Periods
import InGlobal.Cover
import InGlobal.HouseholdConcepts
import InGlobal.CxeConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# IN: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

India, Income-tax Act 1961.

* Household `rentalIncome`: income from house property, the annual value less the standard deduction of 30 % (s. 22, 23, 24 (a)), taxed at the slab rates with the other income: 70 % of the rent stacked on the person's income in the year's own PIT line.
* Share gains: India, Income-tax Act 1961: the gain on unlisted shares held more than 24 months is a long-term capital gain taxed at 12.5 % without indexation (s. 2 (42A), 112 (1), as amended for transfers from 23 July 2024) plus the 4 % health and education cess; a short-term gain is taxed at the slab rates (stacked on the person's income).
House-property income is included in the same ordinary-income slab calculation as optional other-source income; reporting shows its marginal contribution after those sources.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace InGlobal.MF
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
  -- FY2025-26: Income-taxAct1961s24(a), CBDT ITR2 AY2026-27 rule67: "30% of Annual value".
  -- 2026: Income-taxAct2025s22(1)(a), "30% of the annual value as determined under section21".
  -- Both year keys charge scalar annual value and folded rent records in core PIT exactly once.
  (if g.year != 2025 && g.year != 2026 then ((let r := pct 7000 (pos (h.rentalIncome + isum ((g.incomes.filter (·.kind == .rent)).map (·.amount))));
 let c := InGlobal.Cover.withInterest g.household (InGlobal.Cover.otherIncome g);
 if r > 0 then [flatCharge .pit "Income tax on income from house property"
   (jsonIncomeTax (m.pit args (InGlobal.Cover.withInterest c r)) - jsonIncomeTax (m.pit args c))
   (eventTag := some .householdRent) (statute := "Income-tax Act sections 22-24,56: ordinary taxable income aggregated before slab, surcharge and cess") (base := r)] else [])) else [])
  ++ (if true then ((let lt := isum (((g.disposals.filter fun d => d.kind == .unlistedShares).filter fun d => 24 < d.heldMonths).map (·.gain)); if 0 < lt then [flatCharge .pit "Tax on long-term capital gains, unlisted shares (s. 112)" (pct 1300 lt) (event := "disposals of unlisted shares") (onDisposal := true) (statute := "Income-tax Act s. 112 (1) (12.5 %) and 4 % health and education cess") (base := lt)] else [])) else [])

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

/-- MF4: `incomes[]` records of the kinds no family of this model reads (dividend, interest, rent) are the household's
aggregates for the income tax (the composer lands such income as aggregates for this model; a line given records directly
was taxed 0 on them). -/
def foldRecords (ks : List IncomeKind) (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  let s (k : IncomeKind) : Int := if ks.contains k then isum ((g.incomes.filter (·.kind == k)).map (·.amount)) else 0
  let i := s .interest
  let d := s .dividend
  let r := s .rent
  if i == 0 && d == 0 && r == 0 then c else
  let folded : HouseholdLine :=
    { c with interest := c.interest + i, dividends := c.dividends + d, rentalIncome := c.rentalIncome + r,
             raw := ((c.raw.setObjVal! TaxKernel.K.«interest».name (toJson (c.interest + i))).setObjVal! TaxKernel.K.«dividends».name
               (toJson (c.dividends + d))).setObjVal! TaxKernel.K.«rentalIncome».name (toJson (c.rentalIncome + r)) }
  /- India, final assessed ordinary deposit-interest ownership, both model years.
  ITA2025 ss92(1),202(2): "Income of every kind which is not to be excluded from
  the total income"; "the total income of the assessee shall be computed".
  Official Gazette21Aug2025, effective1Apr2026, pp137/227:
  https://egazette.gov.in/WriteReadData/2025/265620.pdf
  SHA2567acfb16fd7f3db8b4f85fc532b6d6924478ef86fa2e5b7683d282f8825f8017c.
  FY2025-26: ITA1961ss56(1),115BAC(1A), official CBDT AY2026-27 guide:
  "ITR-1 (SAHAJ) - Applicable only for Individual";
  "Other sources (Interest, Family Pension, Dividend etc.)".
  https://www.incometax.gov.in/iec/foportal/help/individual/return-applicable-1
  VersionAY2026-27, held27Nov2026, publication date not stated; SHA256
  3e208695b9c199627a7789617f018504271830f920ae589632df265bdfe2f9f8.
  Preserve the named taxpayer when records supply the whole interest amount.
  Ownership after transfer/clubbing is a supplied fact, not derived here. No
  rate or annual figure changes. Partial/unowned aggregates, other investments,
  capital gains, agricultural income, business losses and optional other-source
  deltas stay outside this narrow route. Explicit allocation inputs take precedence. -/
  let n := c.adults.length
  let records := (TaxKernel.K.«incomes».arr g.raw).toList.filter (fun j => TaxKernel.K.«kind».str j == "interest")
  let explicitAllocation :=
    (match c.raw.getObjVal? TaxKernel.K.«inInvestmentIncomeByAdult».name with | .ok _ => true | .error _ => false) ||
    (match c.raw.getObjVal? TaxKernel.K.«inInvestmentIncomeByAdultConfirmed».name with | .ok _ => true | .error _ => false)
  let completeOwners := records.all (fun j =>
    (match j.getObjValAs? Int "amount" with | .ok x => x >= 0 | .error _ => false) &&
    (match j.getObjValAs? Nat "person" with | .ok p => p < n | .error _ => false))
  let ordinaryScope := (g.year == 2025 || g.year == 2026) && n > 0 &&
    c.interest == 0 && c.dividends == 0 && c.rentalIncome == 0 && c.capitalGains == 0 &&
    d == 0 && r == 0 && i > 0 && InGlobal.Cover.otherIncome g == 0 &&
    (TaxKernel.K.«adults».arr c.raw).all (fun a => TaxKernel.K.«agriculturalIncome».int a == 0 &&
      TaxKernel.K.«farmIncome».int a == 0 && TaxKernel.K.«selfEmployment».int a >= 0)
  if explicitAllocation || !ordinaryScope || !completeOwners ||
      isum (records.map (fun j => TaxKernel.K.«amount».int j)) != i then folded else
  let byAdult := (List.range n).map fun who =>
    let owned := records.filter (fun j =>
      match j.getObjValAs? Nat "person" with | .ok p => p == who | .error _ => false)
    Json.mkObj [("interest", toJson (isum (owned.map (fun j => TaxKernel.K.«amount».int j)))),
      ("dividends", toJson (0 : Int)), ("rentalIncome", toJson (0 : Int))]
  { folded with raw := (folded.raw.setObjVal! TaxKernel.K.«inInvestmentIncomeByAdult».name
      (Json.arr byAdult.toArray)).setObjVal! TaxKernel.K.«inInvestmentIncomeByAdultConfirmed».name (toJson true) }

def withMF (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++ [family m], route := fun g => foldRecords [.dividend, .interest, .rent] g (m.route g) }

-- base: InGlobal.Cover.dated
def before : DatedModel := InGlobal.Cover.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end InGlobal.MF
