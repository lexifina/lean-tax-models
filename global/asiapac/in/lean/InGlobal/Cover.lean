import InGlobal.Y2026.Model
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import InGlobal.FamilyIds

/-!
# India: optional statutory inputs (absent by default)

A line without these keys computes exactly as before. 2025 key = FY 2025-26; 2026 key = tax year 2026-27 (Income-tax
Act 2025, same slabs and rules for what is modelled here).

* **Slabs** (s. 115BAC (1A), new regime): 0-4 lakh nil, 5 % to 8, 10 % to 12, 15 % to 16, 20 % to 20, 25 % to 24, 30 %
  above; rebate s. 87A (resident individuals, total income to 12 lakh, up to 60,000); health and education cess 4 %.
* **Agricultural income** (s. 10 (1) exempt; Finance Act 2025 s. 2 partial integration when agricultural income exceeds
  5,000 and other income exceeds the exemption limit): tax on (other + agricultural) less tax on (agricultural + 4 lakh).
  Adult key `agriculturalIncome`.
* **Income from other sources at the slab** (stacked on the 1.x tax through `interest`): s. 10 (10D) and s. 56 (2)
  (xiii): proceeds of a life policy beyond the premiums are taxable when the annual premium exceeds 2.5 lakh (ULIP issued
  from 1 Feb 2021) or 5 lakh (other policies issued from 1 April 2023) (`incomes[]` kind `lifePolicyMaturity`:
  `premiumsPaid`, `annualPremium`, `ulip`, `issuedFrom2023`); s. 10 (11), (12) and rule 9D: interest on the part of the
  year's own provident-fund contribution above 2.5 lakh (5 lakh without employer contribution) is taxable (adult keys
  `pfContribution`, `pfInterest`, `pfNoEmployer`); s. 50AA: gains on specified mutual funds are short-term at the slab
  (`disposals[]` with `specifiedMutualFund`); s. 56 (2) (xii): business-trust distributions as repayment of debt beyond
  the issue price (`incomes[]` kind `reitDistribution`: `component`, `issuePrice`, `earlierRepayments`).
* **Gains on a residential house** (`disposals[]` of home/realEstate/land with `reinvestedInHouse`): s. 112 (12.5 %
  from 23 July 2024, held over 24 months, s. 2 (42A)); s. 54 / 54F: exempt up to the cost of the new house, at most
  10 crore (from FY 2023-24); short-term gains at the slab.
* **Entities** (`"entityKind"` on a company line): `huf` (s. 2 (31): slab rates of an individual, no s. 87A rebate,
  surcharge 10 / 15 / 25 % above 50 lakh / 1 / 2 crore, cess 4 %); `llp` or `firm` (Finance Act 2025 Sch. I Part I
  para B: 30 %, surcharge 12 % above 1 crore, cess 4 %; the partner's share of profit exempt, s. 10 (2A));
  `charitableTrust` (s. 11 (1) (a): income applied plus 15 % set apart is exempt; donations to other trusts count at
  85 % (Explanation to s. 11 (1), FY 2023-24); the rest at 30 % (s. 115BBI) plus cess; `applied`,
  `donatedToTrusts`). The company income-tax family is not run for these kinds.
-/

namespace InGlobal.Cover
open TaxKernel TaxKernel.Global Lean

def jArr (j : Json) (k : String) : List Json := (arrField j k).toList
def has (j : Json) (k : String) : Bool := match j.getObjVal? k with | .ok _ => true | _ => false

/-- Set a key of the household record (reviewer D8 2026-12-12, audit RG2: every 2026 company line panicked with
`Json.setObjVal!: not an object`): a company line's household record is `null` (`parseGlobal`), and the 2026 routes below
wrote to it with `Json.setObjVal!`, which panics on anything but an object. On an object this is `Json.setObjVal!`
(`setRaw_obj`); anything else is returned as it is (`setRaw_nonobj`), so the company line computes without a panic.
`null` is also the value the panic returned, so no output changes. -/
def setRaw (j : Json) (k : String) (v : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! k v
  | _ => j

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem setRaw_obj (k : String) (v : Json) : ∀ kvs, setRaw (Json.obj kvs) k v = (Json.obj kvs).setObjVal! k v :=
  fun _ => rfl
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem setRaw_nonobj (j : Json) (k : String) (v : Json) (h : ∀ kvs, j ≠ Json.obj kvs) : setRaw j k v = j := by
  cases j <;> simp_all [setRaw]
def incomesOf (g : CanonGlobal) (k : String) : List Json := (jArr g.raw "incomes").filter (strField · "kind" == k)
def sumI (l : List Json) (f : Json → Int) : Int := l.foldl (fun a x => a + f x) 0
def coRaw (g : CanonGlobal) : Json := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null
def kind (g : CanonGlobal) : String := TaxKernel.K.«entityKind».str g.raw ""
/-- concept `lawAsOf` (CXX): the date whose law applies, read on the line, the household or the company; `lawDate` is its alias -/
def lawDate (g : CanonGlobal) : String :=
  TaxKernel.K.«lawAsOf».str g.raw (TaxKernel.K.«lawAsOf».str g.household.raw (TaxKernel.K.«lawAsOf».str (g.raw.getObjValD TaxKernel.K.«company».name) (TaxKernel.K.«lawDate».str g.raw "9999-12-31")))

def slab (x : Int) : Int :=
  let b : List (Int × Int) := [(400000, 0), (800000, 5), (1200000, 10), (1600000, 15), (2000000, 20), (2400000, 25)]
  let rec go (lo : Int) (l : List (Int × Int)) : Int :=
    match l with
    | [] => pos (x - lo) * 30 / 100
    | (hi, r) :: t => pos (min x hi - lo) * r / 100 + (if x > hi then go hi t else 0)
  go 0 b
def cess (t : Int) : Int := t + t * 4 / 100
def surchargeHuf (x t : Int) : Int := if x > 20000000 then t * 25 / 100 else if x > 10000000 then t * 15 / 100 else if x > 5000000 then t / 10 else 0

/-! ## Individuals -/

/-- s. 50AA applies to units bought from 1 April 2023 (line key `lawDate`: before, units held over 36 months gave
long-term gains at 20 % with indexation, s. 112 (1), s. 48) -/
def preFund (g : CanonGlobal) (d : Disposal) : Bool := lawDate g < "2023-04-01" && d.heldMonths > 36

def preFundCharges (g : CanonGlobal) : List Charge :=
  let rs := jArr g.raw "disposals"
  (g.disposals.zipIdx.filter fun (d, i) => TaxKernel.K.«specifiedMutualFund».bool (rs.getD i Json.null) && preFund g d).map fun (d, i) =>
    let gain := pos (d.proceeds - d.cost * d.indexBp / 10000 - d.costs)
    flatCharge .pit s!"Long-term capital gain, mutual fund units (disposal {i + 1})" (cess (gain * 20 / 100)) (base := gain)
      (statute := "Income-tax Act s. 48 (indexed cost), s. 112 (1) (20 %), law before s. 50AA (1 April 2023); cess 4 %")

/-- dividends before 1 April 2020: exempt for the shareholder (s. 10 (34)) save s. 115BBDA (10 % above 10 lakh); the
company paid dividend distribution tax (s. 115-O: 15 % grossed up, surcharge 12 %, cess 4 %) -/
def preDdt (g : CanonGlobal) : Bool := lawDate g < "2020-04-01"

/-- Tax year 2026: a gift record denotes a receipt. For this country's monetary input,
an unrelated gift with only a value denotes ordinary money received without consideration;
use assetKind for property, and inGiftExclusion for a section 92(3) excluded receipt.
The legacy inCashGiftCompleteFacts flag is optional; explicit false records incomplete facts.
An explicit property component, consideration or exclusion takes precedence over that flag.
Income-tax Act 2025 s.92(2)(m)(i),(3), effective 1 April 2026, Gazette 21 August 2025:
https://egazette.gov.in/WriteReadData/2025/265620.pdf,
SHA256 7acfb16fd7f3db8b4f85fc532b6d6924478ef86fa2e5b7683d282f8825f8017c.
"any sum of money without consideration, the total of which exceeds ₹ 50000,
the whole of such sum". Annual aggregation and named recipient are modelled.
Section 92(3) exclusions are represented by inGiftExclusion: relative, marriage,
will, inheritance, contemplationOfDeath, localAuthority, nonprofit, exemptTransfer,
relativeBenefitTrust or prescribedClass; absent/none means an ordinary receipt.
Property valuation under s.92(2)(m)(ii)-(iii) is not modelled here.
The 2025 key remains separate pending authentication of the 1961 Act s.56(2)(x). -/
def cashGiftExcluded2026 (j : Json) : Bool :=
  -- Section 92(3): "shall not apply to any sum of money or any property received".
  let ex := TaxKernel.K.«inGiftExclusion».str j "none"
  (ex != "none" && ex != "") || TaxKernel.K.«occasion».str j == "marriage" ||
    TaxKernel.K.«occasion».str j == "contemplationOfDeath" ||
    TaxKernel.K.«donorKind».str j == "localAuthority" || TaxKernel.K.«donorKind».str j == "nonprofit"

def cashGiftEligible2026 (g : CanonGlobal) (j : Json) : Bool :=
  g.year == 2026 && !g.companyOnly &&
    TaxKernel.K.«kind».str j == "gift" && TaxKernel.K.«relation».str j == "unrelated" &&
    -- Section 92(2)(m)(i): ordinary monetary receipts require no general confirmation election.
    TaxKernel.K.«inCashGiftCompleteFacts».bool j true &&
    (["", "cash", "money"].contains (TaxKernel.K.«assetKind».str j)) &&
    TaxKernel.K.«realPropertyValue».int j <= 0 && TaxKernel.K.«homeValue».int j <= 0 &&
    TaxKernel.K.«businessValue».int j <= 0 && TaxKernel.K.«consideration».int j == 0 &&
    !(cashGiftExcluded2026 j) &&
      (match j.getObjValAs? Nat "person" with | .ok i => i < g.household.adults.length | _ => false)

/-- Act2025s92(2)(m)(i),(3): the same qualifying monetary receipt is assessed
whether supplied in the global or household transfer array. The existing eligibility
rule retains the statutory threshold, exclusions and recipient checks. A nonempty
root array is authoritative; otherwise household.transfers is its input alias.
This precedence prevents mirrored input arrays from taxing a receipt twice.
National India, taxyear2026; Gazette21August2025, effective1April2026,
https://egazette.gov.in/WriteReadData/2025/265620.pdf,
SHA2567acfb16fd7f3db8b4f85fc532b6d6924478ef86fa2e5b7683d282f8825f8017c.
The 2025 key remains unchanged pending the applicable 1961Act provision. -/
def cashReceiptRecords (g : CanonGlobal) : List Json :=
  let root := jArr g.raw "transfers"
  if root.isEmpty then jArr g.household.raw "transfers" else root

/-- Act2025s92(2)(m)(i): "where any person receives in any tax year";
"the total of which exceeds ₹50000, the whole of such sum". Aggregate per recipient. -/
def cashGiftIncomeByAdult2026 (g : CanonGlobal) : List Int :=
  let eligible := (cashReceiptRecords g).filter (cashGiftEligible2026 g)
  (List.range g.household.adults.length).map fun i =>
    let total := sumI (eligible.filter fun j =>
      match j.getObjValAs? Nat "person" with | .ok k => k == i | _ => false)
      (fun j => pos (TaxKernel.K.«value».int j))
    if total > 50000 then total else 0

def cashGiftIncome2026 (g : CanonGlobal) : Int := sumInts (cashGiftIncomeByAdult2026 g)

def cashGiftNeedsFacts2026 (g : CanonGlobal) : Bool :=
  g.year == 2026 && !g.companyOnly && (cashReceiptRecords g).any (fun j =>
    TaxKernel.K.«kind».str j == "gift" && TaxKernel.K.«relation».str j == "unrelated" &&
      !(cashGiftExcluded2026 j) && !cashGiftEligible2026 g j)

def otherIncome (g : CanonGlobal) : Int :=
  let pol := sumI (incomesOf g "lifePolicyMaturity") fun j =>
    let gain := pos (TaxKernel.K.«amount».int j - TaxKernel.K.«premiumsPaid».int j)
    let ap := TaxKernel.K.«annualPremium».int j
    if (TaxKernel.K.«ulip».bool j && ap > 250000) || (!(TaxKernel.K.«ulip».bool j) && TaxKernel.K.«issuedFrom2023».bool j true && ap > 500000) then gain else 0
  let pf := sumI (jArr g.household.raw "adults") fun a =>
    if !(TaxKernel.K.«pfContribution».hasEntry a) then 0 else
    let c := pos (TaxKernel.K.«pfContribution».int a)
    let lim := if TaxKernel.K.«pfNoEmployer».bool a then 500000 else 250000
    if c ≤ lim then 0 else pos (TaxKernel.K.«pfInterest».int a) * (c - lim) / max 1 c
  let reit := sumI (incomesOf g "reitDistribution") fun j =>
    match TaxKernel.K.«component».str j "repayment" with
    | "interest" => pos (TaxKernel.K.«amount».int j)
    | "repayment" => pos (TaxKernel.K.«amount».int j + TaxKernel.K.«earlierRepayments».int j - TaxKernel.K.«issuePrice».int j) - pos (TaxKernel.K.«earlierRepayments».int j - TaxKernel.K.«issuePrice».int j)
    | _ => 0
  let rs := jArr g.raw "disposals"
  let funds := (g.disposals.zipIdx.filter fun (d, i) => TaxKernel.K.«specifiedMutualFund».bool (rs.getD i Json.null) && !(preFund g d)).foldl (fun s (d, _) => s + (d.proceeds - d.cost - d.costs)) 0
  pol + pf + reit + funds + cashGiftIncome2026 g

def withInterest (c : HouseholdLine) (d : Int) : HouseholdLine := addToRaw c { interest := d }

def agriCharge (g : CanonGlobal) : List Charge :=
  -- FinanceAct2026s2(2)/s3(2): core integration includes all ordinary income in the supported cases.
  -- The wrapper must not add the same agricultural rate adjustment again.
  if g.household.capitalGains == 0 && (g.year == 2026 ||
      (g.year == 2025 && (jArr g.household.raw "adults").length == 1)) then [] else
  (jArr g.household.raw "adults").zipIdx.filterMap fun (a, i) =>
    if !(TaxKernel.K.«agriculturalIncome».hasEntry a) then none else
    let ag := pos (TaxKernel.K.«agriculturalIncome».int a)
    let n := pos (TaxKernel.K.«wages».int a - 75000) + TaxKernel.K.«selfEmployment».int a + TaxKernel.K.«pension».int a
    if ag ≤ 5000 || n ≤ 400000 then some (flatCharge .pit s!"Agricultural income (adult {i + 1}): exempt" 0 (statute := "s. 10 (1); Finance Act s. 2 (no partial integration)")) else
    let t1 := pos (slab (n + ag) - slab (ag + 400000))
    let r1 := if n ≤ 1200000 then min t1 60000 else 0
    let r0 := if n ≤ 1200000 then min (slab n) 60000 else 0
    some (flatCharge .pit s!"Income-tax: partial integration of agricultural income (adult {i + 1})" (cess (t1 - r1) - cess (slab n - r0)) (base := ag)
      (statute := "Income-tax Act s. 10 (1); Finance Act 2025 s. 2 (partial integration); s. 115BAC (1A), s. 87A; cess 4 %"))

def propGain (g : CanonGlobal) : List Charge :=
  let rs := jArr g.raw "disposals"
  g.disposals.zipIdx.filterMap fun (d, i) =>
    let j := rs.getD i Json.null
    if !(TaxKernel.K.«reinvestedInHouse».hasEntry j) then none else
    let gain := pos (d.proceeds - d.cost - d.costs)
    let ex := min gain (min (pos (TaxKernel.K.«reinvestedInHouse».int j)) 100000000)
    let t := if d.heldMonths > 24 then cess (pos (gain - ex) * 125 / 1000) else cess (slab (gain - ex))
    some (flatCharge .pit s!"Capital gains: house (disposal {i + 1})" t (base := gain)
      (event := s!"disposal {i + 1}") (onDisposal := true) (statute := "Income-tax Act s. 2 (42A), s. 112 (12.5 %), s. 54, s. 54F (10 crore cap); cess 4 %"))

/-! ## Entities -/

def entityCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company then [] else
  let p := g.company.profit
  match kind g with
  | "huf" =>
    let t := slab (pos p)
    [flatCharge .pit "Income-tax of a Hindu undivided family" (cess (t + surchargeHuf p t)) (base := p)
      (statute := "Income-tax Act s. 2 (31), s. 115BAC (1A) slabs (no s. 87A rebate); surcharge Finance Act 2025 Sch. I; cess 4 %")]
  | "llp" | "firm" =>
    let t := pos p * 30 / 100
    [flatCharge .cit "Income-tax of a firm" (cess (t + (if p > 10000000 then t * 12 / 100 else 0))) (base := p)
      (statute := "Finance Act 2025 Sch. I Part I para B (30 %, surcharge 12 % above 1 crore); cess 4 %; partners' share exempt, s. 10 (2A)")]
  | "charitableTrust" =>
    let c := coRaw g
    let applied := pos (TaxKernel.K.«applied».int c) + pos (TaxKernel.K.«donatedToTrusts».int c) * (if lawDate g < "2023-04-01" then 100 else 85) / 100
    let taxable := pos (p - applied - p * 15 / 100)
    [flatCharge .cit "Income-tax of a charitable trust (income not applied)" (cess (taxable * 30 / 100)) (base := taxable)
      (statute := "Income-tax Act s. 11 (1) (a) (85 % application, Explanation: inter-trust donations at 85 %), s. 115BBI (30 %); cess 4 %")]
  | _ => if preDdt g && g.company.dividendsPaid > 0 then
      [flatCharge .cit "Dividend distribution tax" (g.company.dividendsPaid * 20556 / 100000) (base := g.company.dividendsPaid)
        (statute := "Income-tax Act s. 115-O (law before 1 April 2020: 15 % grossed up, surcharge 12 %, cess 4 %)")] else []

def entityKinds : List String := ["huf", "llp", "firm", "charitableTrust"]

/-- s. 50AA: a gain on units of a specified mutual fund is a short-term gain charged at the slab rates (`family`), or
before 1 April 2023 under s. 112 (`preFundCharges`); such units are not also charged as listed equity under s. 111A or
s. 112A -/
def withoutFunds (g : CanonGlobal) : CanonGlobal :=
  let rs := jArr g.raw "disposals"
  { g with disposals := (g.disposals.zipIdx.filter fun (_, i) => !(TaxKernel.K.«specifiedMutualFund».bool (rs.getD i Json.null))).map (·.1) }

/-- Act2025s198(1)-(3): the individual owner uses the unused ordinary nil band
and one annual listed-gain threshold, rather than a separate flat disposal calculation.
"such long-term capital gains shall be reduced by the amount by which the total income
as so reduced falls short of the maximum amount which is not chargeable to income-tax".
Gazette21August2025, effective1April2026, https://egazette.gov.in/WriteReadData/2025/265620.pdf
SHA2567acfb16fd7f3db8b4f85fc532b6d6924478ef86fa2e5b7683d282f8825f8017c,PDFpp222-223.
Section2(101)(b): listed holdings substitute "twelve months"; qualifying holdings exceed12.
The records supply final assessed gains and owner attribution after basis/transfer/clubbing rules.
Only positive or zero long-held domestic listed-share records, all assigned to one resident,
are folded. Explicit non-STT or foreign facts are excluded. Mixed assets, losses, multiple
owners, investment records and additional optional-income assessments other than eligible
ordinary cash gifts retain the existing family. Eligible gifts are already assigned to their
recipients in core PIT and must not prevent the listed gain from that same assessment.
The2025key is unchanged. -/
def listedDisposalOwner2026 (g : CanonGlobal) (j : Json) : Option Nat :=
  match j.getObjVal? TaxKernel.K.«person».name with
  | .error _ => if g.household.adults.length == 1 then some 0 else none
  | .ok _ => match j.getObjValAs? Nat "person" with
    | .ok i => some i
    | .error _ => none

def listedDisposalAssessment2026 (g : CanonGlobal) : Option (Nat × Int) :=
  /- ITA2025s92(2)(m)(i),(3),s198; FA2026s3(4)(b)Table10(ii),(v):
  "total income (including dividend income or capital gains ... sections196,197 and198)"
  above10000000 and not above20000000: "at the rate of15%"; surcharge on that
  capital-gain tax "shall not exceed15%". Eligible cash gifts are ordinary income,
  so their presence cannot send the gain to a standalone charge without surcharge.
  National India, taxyear2026-27; FA2026Act4,Gazette30Mar2026,pp13-14:
  https://egazette.gov.in/WriteReadData/2026/271439.pdf
  SHA256f01136356e61b2534328153941a68f13afd06fe8587d347757c89101d9cc564f.
  Amounts/rates are not reimplemented here: reuse the existing personal assessment.
  Gift eligibility/recipient checks remain in cashGiftIncome2026; other optional
  income retains its previous scope. FY2025law is not inferred from this provision. -/
  if g.year != 2026 || g.entity == .company || g.household.capitalGains != 0 ||
      g.disposals.isEmpty || !g.incomes.isEmpty || otherIncome g != cashGiftIncome2026 g then none else
  let rows := jArr g.raw "disposals"
  let ownerOpt := listedDisposalOwner2026 g (rows.headD Json.null)
  let owner := ownerOpt.getD 0
  if rows.length != g.disposals.length || !ownerOpt.isSome || owner >= g.household.adults.length ||
      !(rows.all (fun j => listedDisposalOwner2026 g j == some owner)) then none else
  if !(g.disposals.all (fun d => d.kind == .listedShares && d.heldMonths > 12 && d.gain >= 0)) ||
      !(rows.all (fun j => !TaxKernel.K.«specifiedMutualFund».bool j &&
        TaxKernel.K.«sttPaid».bool j true && TaxKernel.K.«capitalGainsSttAcquisition».bool j true &&
        TaxKernel.K.«capitalGainsSttTransfer».bool j true && TaxKernel.K.«assetState».str j "IN" == "IN")) ||
      !TaxKernel.K.«inListedShareLongTermCompleteFacts».bool g.household.raw true ||
      !TaxKernel.K.«capitalGainsSttAcquisition».bool g.household.raw true ||
      !TaxKernel.K.«capitalGainsSttTransfer».bool g.household.raw true ||
      !TaxKernel.K.«resident».bool g.household.raw true ||
      !boolField ((TaxKernel.K.«adults».arr g.household.raw).getD owner Json.null) "resident" true then none else
  let gain := sumInts (g.disposals.map (·.gain))
  if gain > 0 then some (owner, gain) else none

def listedDisposalCanon2026 (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  match listedDisposalAssessment2026 g with
  | none => c
  | some (owner, gain) =>
    let firstMonth := match g.disposals with | [] => 0 | d :: _ => d.heldMonths
    let months := g.disposals.foldl (fun m d => min m d.heldMonths) firstMonth
    let raw0 := setRaw c.raw TaxKernel.K.«capitalGains».name (toJson gain)
    let raw1 := setRaw raw0 TaxKernel.K.«inCapitalGainsOwner».name (toJson owner)
    let raw2 := setRaw raw1 TaxKernel.K.«capitalGainsHeldMonths».name (toJson months)
    let raw3 := setRaw raw2 TaxKernel.K.«capitalGainsAssetKind».name (toJson ("listedShares" : String))
    let raw4 := setRaw raw3 TaxKernel.K.«inListedDisposalsInCore».name (Json.bool true)
    { c with capitalGains := gain, raw := raw4 }

/-- The FY2025 ordinary-interest allocation route takes final assessed interest only.
An optional other-source recomputation can add PF/policy/REIT income to its legacy
aggregate. Keep both its baseline and augmented call outside the narrow allocation
route so that the delta cannot replace a named taxpayer's bank-interest assessment.
CBDT AY2026-27 individual-interest guidance supports the narrow route; mixed-source
allocation is not derived here. No tax rate or receipt eligibility is changed. -/
def interestAllocationScope2025 (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  if g.year == 2025 && otherIncome g != 0 then
    { c with raw := setRaw c.raw TaxKernel.K.«inInterestAllocationOtherSources».name (toJson true) }
  else c

/-- Act2025s92(2)(m)(i), effective1April2026: "any sum of money without consideration,
the total of which exceeds ₹50000, the whole of such sum"; s92(3) exclusions apply.
Official Gazette21August2025 https://egazette.gov.in/WriteReadData/2025/265620.pdf,
SHA2567acfb16fd7f3db8b4f85fc532b6d6924478ef86fa2e5b7683d282f8825f8017c.
Use the already assessed, annually aggregated recipient amounts in core PIT as well as the final total.
Eligibility, money/property classification, exclusions and recipient checks stay in cashGiftEligible2026.
Mixed policy/PF/REIT/fund assessments retain the existing optional-income delta;2025 is unchanged. -/
def withCashReceiptIncome2026 (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  let c := interestAllocationScope2025 g c
  let gift := cashGiftIncome2026 g
  if g.year != 2026 || gift <= 0 || otherIncome g != gift then c else
  let amounts := Json.arr (((cashGiftIncomeByAdult2026 g).map fun x =>
    Json.mkObj [("amount", toJson x)]).toArray)
  { c with raw := setRaw c.raw TaxKernel.K.«inReceiptIncomeByAdult».name amounts }

def wrap (pit : List String → HouseholdLine → Json) (f : Family) : Family :=
  if f.id == some InGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding then
    { f with run := fun a g p => if g.entity == .company && entityKinds.contains (kind g) then [] else f.run a g p }
  else if f.id == some InGlobal.FamilyIds.fam1100CapitalGainsOnListedEquityS111A11 then
    { f with
      run := fun a g p =>
        let g0 := withoutFunds g
        -- Probe the same recipient-specific gift and gain assessment as the routed PIT.
        -- An unsupported combined case must retain the separate disposal charge.
        let c := withCashReceiptIncome2026 g0 (listedDisposalCanon2026 g0 g0.household)
        let included := (listedDisposalAssessment2026 g0).isSome &&
          strField ((pit a c).getObjValD TaxKernel.K.«detail».name) "listedGainsInPersonalTax" == "true"
        -- Keep securities transaction tax in its separate family.
        f.run a (if included then { g0 with disposals := [] } else g0) p }
  else f

/-- 2026 ordinary-income records and assessed cash receipts share the routed PIT baseline.
House-property annual value: Income-tax Act2025 ss20-22; receipt taxation: s92. -/
def ordinaryCanon2026 (g : CanonGlobal) : HouseholdLine :=
  let c := interestAllocationScope2025 g g.household
  if g.year != 2026 then c else
  let s (k : IncomeKind) : Int := sumInts ((g.incomes.filter (·.kind == k)).map (·.amount))
  let i := s .interest
  let d := s .dividend
  let r := s .rent
  let augmented : HouseholdLine := { c with
    interest := c.interest + i
    dividends := c.dividends + d
    rentalIncome := c.rentalIncome + r
    raw := setRaw (setRaw (setRaw c.raw TaxKernel.K.«interest».name (toJson (c.interest + i))) TaxKernel.K.«dividends».name
      (toJson (c.dividends + d))) TaxKernel.K.«rentalIncome».name (toJson (c.rentalIncome + r)) }
  withCashReceiptIncome2026 g (listedDisposalCanon2026 g augmented)

/-- Act2025s92: cash receipts are ordinary income of the named individual,
with no salary deduction and no distribution to other household members. -/
def withOtherIncome2026 (c : HouseholdLine) (shared : Int) (byAdult : List Int) : HouseholdLine :=
  -- Keep confirmed investment totals intact; ordinary extras are a separate assessed input.
  { c with
    raw := setRaw (setRaw c.raw TaxKernel.K.«inSharedOtherIncome».name
      (toJson (shared + pos (TaxKernel.K.«inSharedOtherIncome».int c.raw)))) TaxKernel.K.«inReceiptIncomeByAdult».name
      (Json.arr ((byAdult.map fun x => Json.mkObj [("amount", toJson x)]).toArray)) }

def family (pit : List String → HouseholdLine → Json) : Family :=
  { name := "optional statutory inputs (IN)", covers := [],
    run := fun args g _ =>
      let c := ordinaryCanon2026 g
      let gift := cashGiftIncome2026 g
      let o := if g.companyOnly then 0 else otherIncome g
      let augmented := if g.year == 2026 then
        withOtherIncome2026 c (o - gift) (cashGiftIncomeByAdult2026 g)
        else withInterest c o
      (if o != 0 then [flatCharge .pit "Income-tax: income from other sources (optional inputs)"
          (jsonIncomeTax (pit args augmented) - jsonIncomeTax (pit args c))
          (statute := "Income-tax Act s. 10 (10D), s. 56 (2) (xii), (xiii), s. 10 (11)-(12) with rule 9D, s. 50AA; rates: 1.x model" ++
            (if gift > 0 then "; qualifying cash receipts: Income-tax Act2025s92(2)(m)(i),(3),s202(1),s516; FinanceAct2026s3(4)(b),(5),(15)" else ""))
          (base := if gift > 0 then o else 0)] else [])
      ++ (if g.companyOnly then [] else agriCharge g ++ propGain g ++ preFundCharges g) ++ entityCharges g
      ++ (if g.companyOnly || !(preDdt g) || g.household.dividends == 0 then [] else
          let c0 : HouseholdLine := { g.household with dividends := 0, raw := g.household.raw.setObjVal! TaxKernel.K.«dividends».name (toJson (0 : Int)) }
          [flatCharge .pit "Dividends exempt (s. 10 (34)) with s. 115BBDA" (jsonIncomeTax (pit args c0) - jsonIncomeTax (pit args g.household) + cess (pos (g.household.dividends - 1000000) / 10))
            (statute := "Income-tax Act s. 10 (34), s. 115BBDA (law before 1 April 2020)")]) }

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- D8: the household routes keep a household record that is not an object (a company line's `null`) as it is. -/
theorem interestAllocationScope2025_raw (g : CanonGlobal) (c : HouseholdLine) (h : ∀ kvs, c.raw ≠ Json.obj kvs) :
    (interestAllocationScope2025 g c).raw = c.raw := by
  unfold interestAllocationScope2025; split <;> simp [setRaw_nonobj _ _ _ h]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem listedDisposalCanon2026_raw (g : CanonGlobal) (c : HouseholdLine) (h : ∀ kvs, c.raw ≠ Json.obj kvs) :
    (listedDisposalCanon2026 g c).raw = c.raw := by
  have hs : ∀ k v, setRaw c.raw k v = c.raw := fun k v => setRaw_nonobj _ k v h
  unfold listedDisposalCanon2026; split <;> simp [hs]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem withCashReceiptIncome2026_raw (g : CanonGlobal) (c : HouseholdLine) (h : ∀ kvs, c.raw ≠ Json.obj kvs) :
    (withCashReceiptIncome2026 g c).raw = c.raw := by
  have h1 := interestAllocationScope2025_raw g c h
  have hs : ∀ k v, setRaw c.raw k v = c.raw := fun k v => setRaw_nonobj _ k v h
  unfold withCashReceiptIncome2026; dsimp only; split <;> simp [h1, hs]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- D8: a line whose household record is not an object (every company line) passes the 2026 ordinary-income route
with that record unchanged, through `setRaw` only. -/
theorem ordinaryCanon2026_raw (g : CanonGlobal) (h : ∀ kvs, g.household.raw ≠ Json.obj kvs) :
    (ordinaryCanon2026 g).raw = g.household.raw := by
  have h1 := interestAllocationScope2025_raw g g.household h
  have hs : ∀ k v, setRaw g.household.raw k v = g.household.raw := fun k v => setRaw_nonobj _ k v h
  have step : ∀ c : HouseholdLine, c.raw = g.household.raw →
      (withCashReceiptIncome2026 g (listedDisposalCanon2026 g c)).raw = g.household.raw := by
    intro c hc
    have h2 := listedDisposalCanon2026_raw g c (by rw [hc]; exact h)
    rw [withCashReceiptIncome2026_raw g _ (by rw [h2, hc]; exact h), h2, hc]
  unfold ordinaryCanon2026
  dsimp only
  split
  · exact h1
  · apply step; simp [h1, hs]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem withOtherIncome2026_raw (c : HouseholdLine) (shared : Int) (byAdult : List Int) (h : ∀ kvs, c.raw ≠ Json.obj kvs) :
    (withOtherIncome2026 c shared byAdult).raw = c.raw := by
  have hs : ∀ k v, setRaw c.raw k v = c.raw := fun k v => setRaw_nonobj _ k v h
  simp [withOtherIncome2026, hs]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

/- D8, the RG2 case (`co_profit_1_2026` shape): a 2026 company line has a `null` household record, and the 2026 routes of
`family` keep it; any other non-object record survives too, which a `Json.setObjVal!` would not (its panic returns
`null`), so this check fails if a panicking write comes back. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match Json.parse "{\"schema\": \"global/2.0\", \"kind\": \"company\", \"entity\": \"company\", \"country\": \"IN\", \"year\": 2026, \"company\": {\"turnover\": 1000, \"profit\": 200}, \"id\": \"d8\"}" >>= parseGlobal with
  | .ok g =>
    let s := { g with household := { g.household with raw := Json.str "kept" } }
    g.year == 2026 && g.household.raw == Json.null && (ordinaryCanon2026 g).raw == Json.null &&
      (withOtherIncome2026 (ordinaryCanon2026 g) 0 (cashGiftIncomeByAdult2026 g)).raw == Json.null &&
      (ordinaryCanon2026 s).raw == Json.str "kept" &&
      (withOtherIncome2026 (ordinaryCanon2026 s) 0 []).raw == Json.str "kept"
  | .error _ => false
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

def withCover (m : GlobalModel) : GlobalModel :=
  { m with
    -- Act2025s92: ordinary cash receipts belong in the recipient's personal tax result.
    route := fun g => withCashReceiptIncome2026 g (listedDisposalCanon2026 g (m.route g))
    families := m.families.map (wrap m.pit) ++ [family m.pit]
    unsupported := fun args g => m.unsupported args g ++
      (if cashGiftNeedsFacts2026 g then
        ["Income-tax Act2025s92: property valuation, consideration, incomplete facts or an invalid recipient is outside the ordinary cash-receipt rule"]
       else []) }

def dated : DatedModel := { InGlobal.dated with base := withCover InGlobal.dated.base, years := InGlobal.dated.years.map withCover }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard slab 1200000 == 60000
#guard slab 2500000 == 330000
#guard cess 100 == 104

-- O3C statute tests: begin
/- O3C (wrong-number detection), tax year 2026, Income-tax Act 2025 Schedule II (law/in_egazette_265620_income_tax_act_2025_2025-08-21.txt):
Table Sl. 2 row 5 (policies issued on or after 1 April 2023), unit linked: "aggregate of premium ... ≤ ₹ 2,50,000"; a
maturity of 3000000 on premiums of 2600000 with an annual premium of 260000 -> the gain 400000 is included. Sl. 3 (ii)
"(A) ₹ 5,00,000 ... where no contribution is made by the employer ... (B) ₹ 2,50,000 in other cases": a contribution of
300000 with employer, interest 30000 -> the share above 250000, 30000 x 50000 / 300000 = 5000 (the prescribed manner
read as a pro-rata share: model reading). -/
-- provenance: statute (Income-tax Act 2025 Schedule II Table Sl. 2 row 5, Sl. 3 (a) (ii), law/in_egazette_265620_income_tax_act_2025_2025-08-21.txt)
#guard (match Json.parse "{\"id\":\"p\",\"year\":2026,\"adults\":[{\"age\":40}],\"incomes\":[{\"kind\":\"lifePolicyMaturity\",\"amount\":3000000,\"premiumsPaid\":2600000,\"annualPremium\":260000,\"ulip\":true}]}" >>= parseGlobal with
  | .ok g => otherIncome g == 400000 | .error _ => false)
#guard (match Json.parse "{\"id\":\"p\",\"year\":2026,\"adults\":[{\"age\":40}],\"incomes\":[{\"kind\":\"lifePolicyMaturity\",\"amount\":3000000,\"premiumsPaid\":2600000,\"annualPremium\":250000,\"ulip\":true}]}" >>= parseGlobal with
  | .ok g => otherIncome g == 0 | .error _ => false)
#guard (match Json.parse "{\"id\":\"p\",\"year\":2026,\"adults\":[{\"age\":40}],\"incomes\":[{\"kind\":\"lifePolicyMaturity\",\"amount\":3000000,\"premiumsPaid\":2600000,\"annualPremium\":510000}]}" >>= parseGlobal with
  | .ok g => otherIncome g == 400000 | .error _ => false)
#guard (match Json.parse "{\"id\":\"p\",\"year\":2026,\"adults\":[{\"age\":40}],\"incomes\":[{\"kind\":\"lifePolicyMaturity\",\"amount\":3000000,\"premiumsPaid\":2600000,\"annualPremium\":500000}]}" >>= parseGlobal with
  | .ok g => otherIncome g == 0 | .error _ => false)
#guard (match Json.parse "{\"id\":\"p\",\"year\":2026,\"adults\":[{\"age\":40,\"pfContribution\":300000,\"pfInterest\":30000}]}" >>= parseGlobal with
  | .ok g => otherIncome g == 5000 | .error _ => false)
#guard (match Json.parse "{\"id\":\"p\",\"year\":2026,\"adults\":[{\"age\":40,\"pfContribution\":600000,\"pfInterest\":60000,\"pfNoEmployer\":true}]}" >>= parseGlobal with
  | .ok g => otherIncome g == 10000 | .error _ => false)
/- O3C: Finance Act 2026 s. 3 (4) surcharge for a Hindu undivided family: 10 % above ₹ 50 lakh, 15 % above ₹ 1 crore,
25 % above ₹ 2 crore; on a tax of 1000: 100 / 150 / 250, nil at exactly 50 lakh. A 2026 HUF profit 6000000: s. 202
slabs 20000 + 40000 + 60000 + 80000 + 100000 + 30 % x 3600000 = 1380000, + 10 % = 1518000, + 4 % cess = 1578720. -/
-- provenance: statute (Finance Act 2026 s. 3 (4), (15); Income-tax Act 2025 s. 202, law/in_egazette_271439_finance_act_2026_2026-03-30.txt)
#guard surchargeHuf 5000000 1000 == 0 && surchargeHuf 5000001 1000 == 100 && surchargeHuf 10000001 1000 == 150 && surchargeHuf 20000001 1000 == 250
#guard surchargeHuf 10000000 1000 == 100 && surchargeHuf 20000000 1000 == 150
#guard (match Json.parse "{\"id\":\"h\",\"year\":2026,\"entity\":\"company\",\"entityKind\":\"huf\",\"company\":{\"profit\":6000000}}" >>= parseGlobal with
  | .ok g => (entityCharges g).map (·.due) == [1578720] | .error _ => false)
/- O3C: Income-tax Act 2025 s. 336 (b) ("85% of the regular income ... as reduced by its application"), s. 341 (1) (b)
("85% of the sum paid by way of donation made to any other registered non-profit organisation"), 30 % rate on
specified income (s. 337), cess 4 %: income 1000000, applied 500000, donations to other trusts 100000 -> 850000 -
500000 - 85000 = 265000; 30 % = 79500; + 3180 = 82680. -/
-- provenance: statute (Income-tax Act 2025 ss. 336 (b), 337, 341 (1) (b); Finance Act 2026 s. 3 (15), law/in_egazette_265620_income_tax_act_2025_2025-08-21.txt)
#guard (match Json.parse "{\"id\":\"t\",\"year\":2026,\"entity\":\"company\",\"entityKind\":\"charitableTrust\",\"company\":{\"profit\":1000000,\"applied\":500000,\"donatedToTrusts\":100000}}" >>= parseGlobal with
  | .ok g => (entityCharges g).map (·.due) == [82680] | .error _ => false)
-- O3C statute tests: end

end InGlobal.Cover

-- B8 statute tests: begin
/- B8 (wrong-number detection): Finance Act 2026 First Schedule Part I-B Paragraph C ("In the case of every firm, — 30%")
and the surcharge table ("Every firm or local authority. Where the total income exceeds ₹ 10000000, at the rate of 12%"),
s. 3 (15) cess 4 % (law/in_egazette_271439_finance_act_2026_2026-03-30.txt): a firm's 2026 profit of 20000000 -> 6000000 +
720000 = 6720000 + 268800 = 6988800; of exactly 10000000 (not exceeding) -> 3000000 + 120000 = 3120000. -/
-- provenance: statute (Finance Act 2026 First Schedule Part I-B Paragraph C, s. 3 surcharge table item for firms, s. 3 (15), law/in_egazette_271439_finance_act_2026_2026-03-30.txt)
#guard [(20000000, 6988800), (10000000, 3120000)].all fun (p, due) =>
  (match Lean.Json.parse s!"\{\"id\":\"f\",\"year\":2026,\"entity\":\"company\",\"entityKind\":\"firm\",\"company\":\{\"profit\":{p}}}" with
   | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => (InGlobal.Cover.entityCharges g).map (·.due) == [due] | .error _ => false) | .error _ => false)
-- B8 statute tests: end
