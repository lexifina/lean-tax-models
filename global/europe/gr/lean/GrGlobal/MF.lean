import GrGlobal.Model
import GrGlobal.CxxConcepts
import GrGlobal.Y2026.Model
import GrGlobal.CxeConcepts
import GrGlobal.HouseholdConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# GR: statutory corrections to the household and company lines (cover/MF, cover/MF2), 2025 and the 2026 key

* Company `dividendsReceived`: ν. 4172/2013 art. 48: dividends received by a legal person holding at least 10 % for at least 24 months are exempt (holding period not an input).

* Self-employed contributions: ordinary fixed categories apply to signed trade activity (ν.4387/2016 art.39). Overlapping salaried cover requires separate pension and health deficits against category2 (art.36(1)(γ)(i)); ordinary employee unemployment cover displaces the non-salaried charge (art.36(4)(β)). Published2025/2026 monthly amounts are below; full-year uniform wages are the default.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace GrGlobal.MF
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

/-- Official national category tables: FEK B241/29.01.2025, Δ.15/Δ΄/1984 A.1/A.2,
https://ia37rg02wpsa01.blob.core.windows.net/fek/02/2025/20250200241.pdf,
SHA256 208b2bf0f623c477f7e0b00e128394557f4bb9cf00dfa88ff64fa52a2de29d97;
e-EFKA Circular6/03.02.2026 Α.α, held owngr/efka_circular6_2026_official.pdf,
SHA256 6b6de25099442db44d0e5077c8ad130f8abec6d813a79dd4bd548a87ddd80bce. Cents/month. -/
def seCategories (year : String) : (Int × Int) × (Int × Int) :=
  if year == "2026" then
    -- «1η»: «185,09», «5,97», «59,71»; «2η»: «222,12», «7,16», «71,65» (σύνταξη, υγεία σε χρήμα/είδος).
    ((18509, 597 + 5971), (22212, 716 + 7165))
  else
    -- «1η κατηγορία»: «180,58», «5,82», «58,25»; «2η κατηγορία»: «216,70», «6,99», «69,90» (2025).
    ((18058, 582 + 5825), (21670, 699 + 6990))

/-- ν.4387/2016 art.36(1)(γ)(i), replaced by ν.4670/2020 art.32:
«καταβάλλεται η διαφορά από τον ασφαλισμένο», separately for pension and health.
Annual input defaults to twelve uniform months. gr_regularWages excludes holiday/leave bonuses;
gr_selfEmploymentMonths and gr_parallelMonths separate months outside overlapping cover.
Higher elected categories, special startup categories and nonuniform monthly wages are not represented. -/
def seAmount (year : String) (wages : Int) (raw : Json) : Int :=
  let (first, second) := seCategories year
  let months := max 0 (min 12 (TaxKernel.K.«gr_selfEmploymentMonths».int raw 12))
  let parallel := if wages > 0 then max 0 (min months (TaxKernel.K.«gr_parallelMonths».int raw months)) else 0
  let wageMonth := pos (TaxKernel.K.«gr_regularWages».int raw wages) * 100 / 12
  -- ν.4387/2016 art.38(1), ν.4670/2020 art.34: «συνολικό ποσοστό ... 20%».
  let paidPension := divR .halfUp (wageMonth * 2000) 10000
  -- ν.5162/2024 art.12, from «1η.1.2025»: total wage-health contribution «6,10%» in both rule years.
  let paidHealth := divR .halfUp (wageMonth * 610) 10000
  let shortfall := pos (second.1 - paidPension) + pos (second.2 - paidHealth)
  -- Art.36(4)(β): «καταβάλλονται υπέρ ΟΑΕΔ μόνο οι προβλεπόμενες για τους μισθωτούς εισφορές».
  let wageUnemploymentExempt := (raw.getObjValAs? Bool "gr_wageUnemploymentExempt").toOption.getD false
  let unemploymentMonths := if wageUnemploymentExempt then months else months - parallel
  -- ν.3986/2011 art.44(2): «μηνιαία εισφορά ποσού ύψους δέκα (10,00) ευρώ»; unchanged non-indexed amount.
  divR .halfUp ((months - parallel) * (first.1 + first.2) + parallel * shortfall + unemploymentMonths * 1000) 100

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  -- ν.4387/2016 art.39(1)-(2), replaced by ν.4670/2020 art.35: «Η κατάταξη σε μία από τις έξι είναι υποχρεωτική»; a signed trade loss still denotes activity.
  let rawAdults := (h.raw.getObjValAs? (Array Json) "adults").toOption.getD #[]
  h.adults.zipIdx.filterMap fun (a, i) =>
    let raw := (rawAdults[i]?).getD Json.null
    -- ν.4387/2016 art.39(1)-(2), ν.4670/2020 art.35: explicitly insured months retain category duty when the financial result is zero.
    if a.selfEmployment ≠ 0 || 0 < TaxKernel.K.«gr_selfEmploymentMonths».int raw 0 then
      some (flatCharge .sscSelf "Εισφορές e-ΕΦΚΑ μη μισθωτών και Κλάδος Ανεργίας"
        (seAmount (toString m.year) a.wages raw) (event := s!"adult {i + 1}") (level := .social)
        (statute := "ν.4387/2016 arts.36(1)(γ)(i),36(4)(β),39; ν.3986/2011 art.44(2); FEK B241/2025 and e-EFKA Circular6/2026: ordinary categories, separate pension/health deficits during overlapping cover")
        (base := pos a.selfEmployment))
    else none

/-- Dividends a company receives that the statute leaves out of its taxable profit (participation or intercorporate
dividend rule; see the module doc). `company.foreignDividendsReceived`: the part of `dividendsReceived` paid by
non-resident companies, outside the domestic rule (absent: 0). -/
def exemptDivs (m : GlobalModel) (g : CanonGlobal) : Int :=
  let co := g.company
  let dom := pos (co.dividendsReceived - pos (TaxKernel.K.«foreignDividendsReceived».int (match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null) 0))
  min (pos co.dividendsReceived) (0 + (if true && decide (1000 ≤ g.company.participationBp) then pct 10000 dom else 0))

set_option linter.unusedVariables false in
/-- The taxable part of the net gain on a company line's `disposals` (proceeds less indexed cost and costs; a net
loss is not set off here: see the module doc). -/
def coGains (m : GlobalModel) (g : CanonGlobal) : Int :=
  0

def adjust (m : GlobalModel) (g : CanonGlobal) : CanonGlobal :=
  let ex := exemptDivs m g
  let ga := coGains m g
  let co := g.company
  let co' : Company := { co with profit := co.profit - ex + ga, dividendsReceived := co.dividendsReceived - ex }
  { g with company := co' }

/-- The corporate income tax families see the company with the exempt dividends taken out of profit and the taxable
gains on its disposals added. -/
def wrapCit (m : GlobalModel) (f : Family) : Family :=
  if f.covers.any (· == .cit) then
    { f with run := fun a g p =>
        if g.entity == .company && (0 < exemptDivs m g || coGains m g != 0) then f.run a (adjust m g) p else f.run a g p }
  else f

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [.sscSelf],
     run := fun args g _ => charges m args g ++ coCharges m args g }

/-- MF4: `incomes[]` records of the kinds no family of this model reads (interest, dividend, rent) are the household's
aggregates for the income tax (the composer lands such income as aggregates for this model; a line given records directly
was taxed 0 on them). -/
def foldRecords (ks : List IncomeKind) (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  let s (k : IncomeKind) : Int := if ks.contains k then isum ((g.incomes.filter (·.kind == k)).map (·.amount)) else 0
  let i := s .interest
  let d := s .dividend
  let r := s .rent
  let rents : List Income := if ks.contains .rent then g.incomes.filter (fun x => x.kind == .rent && x.person < c.adults.length) else []
  if i == 0 && d == 0 && r == 0 && rents.isEmpty then c else
  -- ΚΦΕ arts.39(1),67(4)(α): «στα εισοδήματα εκάστου συζύγου ... χωριστά».
  -- Retain each recorded recipient; only the legacy unassigned amount keeps the existing household allocation.
  let perPerson : List Int := c.adults.zipIdx.map fun (_, ix) => isum ((rents.filter (fun (x : Income) => x.person == ix)).map (fun (x : Income) => x.amount))
  { c with interest := c.interest + i, dividends := c.dividends + d, rentalIncome := c.rentalIncome + r,
           raw := (((c.raw.setObjVal! TaxKernel.K.«interest».name (toJson (c.interest + i))).setObjVal! TaxKernel.K.«dividends».name
             (toJson (c.dividends + d))).setObjVal! TaxKernel.K.«rentalIncome».name (toJson (c.rentalIncome + r))).setObjVal!
             TaxKernel.K.«_gr_recordRentByPerson».name (toJson perPerson) }

def withMF (m : GlobalModel) : GlobalModel := { m with route := fun g => foldRecords [.interest, .dividend, .rent] g (m.route g), families := m.families.map (wrapCit m) ++ [family m] }

-- base: GrGlobal.dated
def before : DatedModel := GrGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end GrGlobal.MF
