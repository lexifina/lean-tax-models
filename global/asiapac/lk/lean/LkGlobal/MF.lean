import LkGlobal.Model
import LkGlobal.Y2026.Model
import LkGlobal.Periods
import LkGlobal.HouseholdConcepts
import LkGlobal.CxeConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# LK: statutory corrections to the household and company lines (cover/MF, cover/MF6), 2025 and the 2026 key

LK: `incomes[]` records of the kinds no family of this model reads (interest, rent) are added to the household's aggregates the income tax sees (MF6; BS9 item 9, MF4's records scan): the composer lands such income as aggregates for this model, and the same amount given as a record was taxed 0. EPF employee and employer applicability follows ss. 8, 10 and 27; the employer contributes 12 % on ordinary covered wages in both year keys.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace LkGlobal.MF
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
  -- EPF Act No. 15 of 1958 s. 10 (1)-(2), as amended by Act No. 1 of 1985 s. 4.
  -- Ordinary covered employment is the same default as the existing employee EPF.
  g.household.adults.zipIdx.flatMap fun (a, i) =>
    if a.wages <= 0 then [] else
    let raw := (TaxKernel.K.«adults».arr g.household.raw).getD i Json.null
    let covered := (match raw.getObjVal? TaxKernel.K.«lkEpfCovered».name with
      | .ok (.bool false) => false | _ => true) && !TaxKernel.K.«lkEpfApprovedFund».bool raw
    let st := "EPF Act No. 15 of 1958 ss. 8, 10 (1)-(2), 27; Act No. 1 of 1985 s. 4"
    if covered then
      [charge .sscEmployer "Employer EPF contribution (12 %)" a.wages pos
        (fun b => divR .halfUp (1200 * b) BP) (event := s!"adult {i + 1}")
        (level := .social) (bearer := .employer) (statute := st)]
    else
      [flatCharge .sscEmployee "Employee EPF applicability adjustment"
        (-(divR .halfUp (800 * pos a.wages) BP)) (event := s!"adult {i + 1}")
        (level := .social) (statute := st) (base := a.wages)]

/-- The part of aggregate investment gains on shares quoted in an official list
of a Sri Lankan SEC-licensed exchange. The amount is an asset-class fact, not an election.
IRA 2017 s. 9(1): "shall be exempt from the payment of tax"; Third Schedule (h):
"gain made on realisation of an asset consisting of shares quoted in any official list
published by any stock exchange licensed by the Securities and Exchange Commission of Sri Lanka".
Held official IRD consolidation through 31 March 2025:
lk/law/lk_ira_cons2025_ird_wb20260308.pdf, SHA256
1f0c6f5844a53e4f87d5e69837c51d204a3a37b0659facc92cab7ab7bf67f46c.
Official URL: https://www.ird.gov.lk/en/publications/Acts_Income%20Tax_2017/IRA_Cons_Act_-_2025_Changes.pdf
Act No. 11 of 2026 s. 38 changes (a), (i), (s), (x) and adds (ttt), leaving (h) intact.
The exemption therefore applies to both 2025 and 2026. -/
def quotedShareAmount (g : CanonGlobal) : Int :=
  TaxKernel.K.«lkQuotedInvestmentShareGains».int g.household.raw

def invalidQuotedShareAmount (g : CanonGlobal) : Bool :=
  let q := quotedShareAmount g
  decide (q < 0)

def classifyQuotedShareGains (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  let q := quotedShareAmount g
  if q <= 0 || invalidQuotedShareAmount g then c else
  { c with capitalGains := c.capitalGains - q,
           raw := c.raw.setObjVal! TaxKernel.K.«capitalGains».name (toJson (c.capitalGains - q)) }

def quotedShareExemption (g : CanonGlobal) : List Charge :=
  let q := quotedShareAmount g
  if g.entity == .company || q <= 0 || invalidQuotedShareAmount g then [] else
  [charge .pit "Gain on quoted investment shares" q (fun _ => 0) (fun _ => 0)
    (event := "year") (statute := "IRA 2017 s. 9 (1), Third Schedule (h); unchanged by Act No. 11 of 2026 s. 38")]

/-- Employer ETF on ordinary covered earnings, both 2025 and 2026.
Official: https://labourdept.gov.lk/downloads/labour_code/51.pdf
ETF Act No. 46 of 1980, as amended through Act No. 18 of 1993, ss. 2, 16, 17, 44;
fetched 2026-11-28, SHA256 6278df8e0276bcb618e85e19126823841c60478349f82c8a136dfcf6a1e7596b.
Section 16(1): "three per centum of the total earnings of such employee".
Section 17 concerns allocation of elected additional EPF contributions; ETF coverage
is independent of exemption from the statutory EPF fund. -/
def etfCharges (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  g.household.adults.zipIdx.flatMap fun (a, i) =>
    let raw := (TaxKernel.K.«adults».arr g.household.raw).getD i Json.null
    let covered := match raw.getObjVal? TaxKernel.K.«lkEtfCovered».name with
      | .ok (.bool false) => false | _ => true
    if a.wages <= 0 || !covered then [] else
    [charge .sscEmployer "Employer ETF contribution (3 %)" a.wages pos
      -- ETF Act s. 16(1): "three per centum"; unchanged in the 2025 and 2026 keys.
      (fun b => divR .halfUp (300 * b) BP) (event := s!"adult {i + 1}")
      (level := .social) (bearer := .employer)
      (statute := "ETF Act No. 46 of 1980 ss. 2, 16 (1)-(2), 17, 44")]

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [.sscEmployer],
     run := fun args g _ => charges m args g ++ etfCharges g ++ quotedShareExemption g ++ coCharges m args g }

/-- MF4: `incomes[]` records of the kinds no family of this model reads (interest, rent) are the household's
aggregates for the income tax (the composer lands such income as aggregates for this model; a line given records directly
was taxed 0 on them). -/
def foldRecords (ks : List IncomeKind) (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  let s (k : IncomeKind) : Int := if ks.contains k then isum ((g.incomes.filter (·.kind == k)).map (·.amount)) else 0
  let i := s .interest
  let d := s .dividend
  let r := s .rent
  if i == 0 && d == 0 && r == 0 then c else
  { c with interest := c.interest + i, dividends := c.dividends + d, rentalIncome := c.rentalIncome + r,
           raw := ((c.raw.setObjVal! TaxKernel.K.«interest».name (toJson (c.interest + i))).setObjVal! TaxKernel.K.«dividends».name
             (toJson (c.dividends + d))).setObjVal! TaxKernel.K.«rentalIncome».name (toJson (c.rentalIncome + r)) }

def withMF (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families ++ [family m],
    absent := m.absent.filter (fun a => a.oecd != .sscEmployer),
    route := fun g => classifyQuotedShareGains g (foldRecords [.interest, .rent] g (m.route g)),
    unsupported := fun args g => m.unsupported args g ++
      (if !g.companyOnly && g.household.adults.any (fun a => a.wages > 0) then
        ["EPF: wages are ordinary total earnings in covered employment unless adult lkEpfCovered=false or lkEpfApprovedFund=true (EPF Act ss. 8, 10, 27); higher elected rates (s. 11), separate earnings components (s. 47), monthly cent rounding (s. 13) are not computed; annual whole-LKR rounding follows the existing employee component",
         "ETF: wages are ordinary total earnings of covered employment unless adult lkEtfCovered=false (ETF Act ss. 2, 16, 44); monthly cent rounding and allocation of elected additional EPF contributions under s. 17 are not computed"]
       else [])
      ++ (if invalidQuotedShareAmount g then
        ["Quoted investment share gain amount must be non-negative; no exemption allocated (IRA s. 9, Third Schedule (h))"]
       else []) }

-- base: LkGlobal.dated
def before : DatedModel := LkGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end LkGlobal.MF
