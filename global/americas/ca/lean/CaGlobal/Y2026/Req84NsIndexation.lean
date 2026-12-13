import CaGlobal.Y2026.PitLine
import TaxKernel.Keys
import TaxKernel.WellFormed
import CaGlobal.ChargeIds

/-!
# Canada 2026 (Province of Nova Scotia): Nova Scotia PIT and ITA ss. 8, 22A(2) bracket indexation base rule


Sub-national jurisdiction: Province of Nova Scotia, Canada (`region = "CA-NS"` or `"NS"`, or `provinceDec31 = "NS"` / `"CA-NS"`).
Tax year in force: 2026 only (wired into `CaGlobal.Y2026.plan.extra`; 2025 model untouched).

## Input keys
- `region` or `provinceDec31` (on `household` or top-level JSON): triggers when `"CA-NS"` or `"NS"`.
- `ns22aIndexationBase` (optional string, on `household` or top-level JSON; default `"published"`):
  selects the Nova Scotia *Income Tax Act* (R.S.N.S. 1989, c. 217) ss. 8 and 22A(2) bracket indexation base rule for 2026:
  - `"published"` (default, also when omitted or empty): official 2026 schedule published by the Nova Scotia Department
    of Finance and CRA T4127 (122nd ed.) — 2024 statutory brackets `[29590, 59180, 93000, 150000]` indexed by 3.1 % for
    2025 (`[30507, 61015, 95883, 154650]`, O.I.C. 2024-36) and by 1.6 % for 2026 (`[30995, 61991, 97417, 157124]`,
    O.I.C. 2025-274).
  - `"doubleIndexed2025"` (alias `"literalDouble"`): literal cumulative application of s. 22A(2) 2025 (3.1 %) and 2026
    (1.6 %) indexation onto the 2025 rewritten bracket thresholds `[30507, 61015, 95883, 154650]`, yielding 2025
    `[31453, 62906, 98855, 159444]` and 2026 `[31956, 63912, 100437, 161995]`.
  - `"from2024SingleStep"`: single 2026 indexation step (1.6 %) applied directly to the 2024 statutory brackets
    `[29590, 59180, 93000, 150000]`, yielding 2026 `[30063, 60127, 94488, 152400]`.

## Official sources (all verified 2026)
1. **Personal Income Tax Indexation Regulations** (N.S. Reg. 184/2024, O.I.C. 2024-326 eff. 2024-08-22, made under
   s. 80(1) of the *Income Tax Act*, R.S.N.S. 1989, c. 217):
   - URL: `https://www.novascotia.ca/just/regulations/regs/incindexation.htm`
   - Held sha256: `2d6cb85753e6aea18dbc028c863e6a6bb654f7a701fd460d73a3b57fa4c6f8b3`
   - Verbatim s. 3(1): "For the purposes of clause 22A(2)(b) of the Act, the consumer price index amount is 1 of the
     following: (a) if approved by the Governor in Council, the amount determined by the following formula: A ÷ B - 1 ...
     (b) an amount determined by the Governor in Council." s. 3(3): 12-month average rounded to nearest one-thousandth.
2. **Government of Nova Scotia — Personal income tax rates and indexation**:
   - URL: `https://www.novascotia.ca/personal-income-tax-rates-and-indexation` (fetched 2026-12-04)
   - Verbatim 2026 figures: indexation factor 2025 `3.1%` (OIC 2024-36), 2026 `1.6%` (OIC 2025-274); brackets
     2024 `$29,590 / $59,180 / $93,000 / $150,000`, 2025 `$30,507 / $61,015 / $95,883 / $154,650`,
     2026 `$30,995 / $61,991 / $97,417 / $157,124`; marginal rates `8.79% / 14.95% / 16.67% / 17.50% / 21.00%`;
     indexed NRTC maximums 2026: Basic Personal Amount `$11,932`, Spouse/Common-law Partner `$11,932`, Eligible
     Dependant `$11,932`, Age Amount `$5,826`, Infirm Dependants 18+ `$2,931`.
3. **CRA T4127(E) 122nd ed., effective 2026-01-01** (`exchange/law/CA/adj39_ca_t4127_01_26e.pdf`,
   sha256 `c715b8e6d33e0887119e0462b9a4cf8915370c56381932f1d7ba3a32385ddd8c`):
   - Confirms 2026 Nova Scotia brackets `$30,995 / $61,991 / $97,417 / $157,124`, rates `8.79% / 14.95% / 16.67% /
     17.5% / 21%`, and `BPANS = $11,932` (phase-out removed eff. 2025).
4. **CRA Form TD1NS (2026)** (`https://www.canada.ca/content/dam/cra-arc/formspubs/pbg/td1ns/td1ns-26e.pdf`,
   sha256 `a7135b3903f6f7616dadcfb1d817c5c41824ca1accb92508a953fc905d7f1303`) & **TD1NS-WS (2026)**:
   - Verbatim line 1 BPA `$11,932`; line 2 Age amount `$5,826` (65+, 15% reduction over `$30,828`, nil at `$69,668`);
     line 3 Pension income amount "whichever is less: $1,173 or your estimated annual pension"; lines 6–7 Spouse /
     Eligible dependant `$11,932` ("between $888 and $12,820", base `$12,820`).
5. **CRA Form NS428 (5003-C) 2025** (sha256 `c2cb37e6242ed9e5e5551bcf0fc94f80e516ab28b7981ebf282ff4abe9908530`) and
   **Worksheet NS428 (5003-D) 2025** (sha256 `e6a85bdaa691e1c20753753804c2b0635d0aff864c1e190351f3a1f1516be0b5`),
   cross-checked against **Nova Scotia Budgets 2025-26 and 2026-27** (no changes announced to non-indexed rates/amounts):
   - NRTC rate `8.79%`; charitable donations `8.79%` first `$200`, `21.00%` above `$200`; eligible dividend tax credit
     (line 61520) `8.85%` of taxable eligible dividends; Nova Scotia low-income tax reduction (lines 71–85): `$300` basic
     + `$300` spouse/common-law partner or eligible dependant (max `$600`) + `$165` per other dependent child, phased
     out at `5%` of adjusted family income over `$15,000`.
6. Note on primary Act PDF: `nslegislature.ca` timed out on TCP connection (not bypassed); consolidated statutory text
   of R.S.N.S. 1989, c. 217 ss. 8 and 22A(2) was not directly downloadable from `nslegislature.ca`, while N.S. Reg.
   184/2024 (`novascotia.ca`), Nova Scotia Department of Finance official indexation page, Budgets 2024–2026, CRA T4127
   (2026), and CRA TD1NS (2026) were directly fetched and verified.

## Conditions checklist
- Residence in Nova Scotia on 31 December (`ITR s. 2601(1)`, NS ITA s. 8): **input flag** (`region = "CA-NS"`/`"NS"` or `provinceDec31`).
- Indexation base interpretation (NS ITA ss. 8, 22A(2)): **input flag** (`ns22aIndexationBase`, default `"published"`).
- Progressive 5-bracket schedule (`8.79% / 14.95% / 16.67% / 17.50% / 21.00%`): **modelled**.
- Non-refundable tax credits at `8.79%` (BPA, spouse/eligible dependant, age 65+ tapered 15% over `$30,828`, pension up to `$1,173`, CPP base + EI, charitable donations `8.79% / 21.00%`): **modelled**.
- Eligible dividend tax credit (`8.85%` of taxable eligible dividends): **modelled** (all household dividends treated as eligible, matching `CaTax26`).
- Nova Scotia low-income tax reduction (`$300` + `$300` spouse/eligible dependant + `$165`/child, 5% taper above `$15,000`): **modelled** (non-indexed statutory rule verified from 2025 NS428, unchanged in NS Budget 2026-27).
- Removal of default Ontario PIT (`localIncomeTax`) and Ontario Health Premium (`OntarioHealthPremium`): **modelled**.
- Non-eligible dividends (`1.5%` DTC), NS Age Tax Credit (`$1,000` for qualifying seniors with taxable income < `$24,000`), caregiver/disability/tuition/young-child/volunteer-firefighter/political/equity credits, provincial refundable benefits (NS Affordable Living Tax Credit, NS Child Benefit), and provincial HST rate (`14%` from 2025-04-01 vs Ontario `13%`): **not modelled** (listed in `unsupported`).
-/

namespace CaGlobal.Y2026.Req84NsIndexation
open TaxKernel TaxKernel.Global Lean

private def strField (j : Json) (k : String) : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | _ => ""

private def pos (x : Int) : Int := max 0 x
private def sumInts (xs : List Int) : Int := xs.foldl (· + ·) 0

/-- Indexation base rule for Nova Scotia ITA ss. 8 and 22A(2) in 2026. -/
inductive IndexationBase where
  | published
  | doubleIndexed2025
  | from2024SingleStep
  deriving BEq, Repr, Inhabited

/-- Apply an annual CPI factor expressed in thousandths (N.S. Reg. 184/2024 s. 3(3): rounded to nearest 1/1000),
    rounding the indexed bracket dollar threshold to the nearest whole dollar (half up). -/
def indexDollar (dollars : Int) (factorThousandths : Int) : Int :=
  divR .halfUp (dollars * factorThousandths) 1000

/-- 2024 pre-indexation Nova Scotia ITA s. 8 bracket thresholds in whole dollars. -/
def ns2024BracketsDol : List Int := [29590, 59180, 93000, 150000]

/-- 2025 CPI factor: 3.1 % (`1031 / 1000`, O.I.C. 2024-36; NS Finance official page). -/
def cpiFactor2025 : Int := 1031

/-- 2026 CPI factor: 1.6 % (`1016 / 1000`, O.I.C. 2025-274; NS Finance official page). -/
def cpiFactor2026 : Int := 1016

/-- 2025 published Nova Scotia brackets: 2024 thresholds indexed by 3.1 % (`[30507, 61015, 95883, 154650]`). -/
def ns2025BracketsDol : List Int :=
  ns2024BracketsDol.map (fun d => indexDollar d cpiFactor2025)

/-- 2026 Nova Scotia bracket thresholds in whole dollars under the selected ss. 8 / 22A(2) base rule. -/
def ns2026BracketsDol (mode : IndexationBase) : List Int :=
  match mode with
  | .published =>
    ns2025BracketsDol.map (fun d => indexDollar d cpiFactor2026)
  | .doubleIndexed2025 =>
    -- Literal cumulative application: 2025 rewritten s. 8 amounts indexed by 3.1 % (2025) and 1.6 % (2026).
    (ns2025BracketsDol.map (fun d => indexDollar d cpiFactor2025)).map (fun d => indexDollar d cpiFactor2026)
  | .from2024SingleStep =>
    -- Single 2026 indexation step (1.6 %) directly on the 2024 statutory brackets.
    ns2024BracketsDol.map (fun d => indexDollar d cpiFactor2026)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ns2025BracketsDol == [30507, 61015, 95883, 154650]
#guard ns2026BracketsDol .published == [30995, 61991, 97417, 157124]
#guard ns2026BracketsDol .doubleIndexed2025 == [31956, 63912, 100437, 161995]
#guard ns2026BracketsDol .from2024SingleStep == [30063, 60127, 94488, 152400]

/-- Nova Scotia ITA s. 8 marginal tax rates in basis points: 8.79 %, 14.95 %, 16.67 %, 17.50 %, 21.00 %. -/
def nsLowRate : Int := 879
def nsGiftHighRate : Int := 2100
def nsEligibleDtcRate : Int := 885 -- Worksheet NS428 line 61520: 8.85 % of taxable eligible dividends

def nsSchedule26 (mode : IndexationBase) : Schedule :=
  let bs := ns2026BracketsDol mode
  Schedule.ofList [
    (0, 879),
    (CaTax26.dol (bs.getD 0 30995), 1495),
    (CaTax26.dol (bs.getD 1 61991), 1667),
    (CaTax26.dol (bs.getD 2 97417), 1750),
    (CaTax26.dol (bs.getD 3 157124), 2100)
  ]

/-- 2026 Nova Scotia indexed non-refundable tax credit parameters in cents (CRA TD1NS 2026 / TD1NS-WS 2026 / T4127). -/
def nsBpa26 : Int := CaTax26.dol 11932
def nsSpouseMax26 : Int := CaTax26.dol 11932
def nsSpouseBase26 : Int := CaTax26.dol 12820
def nsSpouseFloor26 : Int := CaTax26.dol 888
def nsAgeMax26 : Int := CaTax26.dol 5826
def nsAgeThreshold26 : Int := CaTax26.dol 30828
def nsPensionMax26 : Int := CaTax26.dol 1173
def nsGiftLowTier : Int := CaTax26.dol 200

/-- 2026 Nova Scotia age amount taper: $5,826 reduced by 15 % of net income over $30,828 (TD1NS-WS 2026 line 2). -/
def nsAgeTaper26 : Taper :=
  { full := nsAgeMax26, start := nsAgeThreshold26, num := 15, den := 100, floor := 0, round := .halfUp }

-- provenance: property (well-formedness of the parameter record)
theorem nsAgeTaper26_valid : TaxKernel.Taper.wf nsAgeTaper26 = true := by decide

/-- Nova Scotia low-income tax reduction parameters in cents (NS428 Part C lines 71–85, non-indexed, unchanged in Budget 2026-27). -/
def nsLitrBasic : Int := CaTax26.dol 300
def nsLitrSpouseOrDep : Int := CaTax26.dol 300
def nsLitrPerChild : Int := CaTax26.dol 165
def nsLitrThreshold : Int := CaTax26.dol 15000
def nsLitrPhaseOutRate : Int := 500 -- 5 %

private def isNsTag (s : String) : Bool :=
  s == "CA-NS" || s == "NS"

def isNovaScotiaHousehold (g : CanonGlobal) : Bool :=
  g.entity == .household &&
    (isNsTag (strField g.household.raw TaxKernel.K.«region».name) ||
     isNsTag (strField g.household.raw TaxKernel.K.«provinceDec31».name) ||
     isNsTag (strField g.raw TaxKernel.K.«region».name) ||
     isNsTag (strField g.raw TaxKernel.K.«provinceDec31».name))

def parseIndexationBase (g : CanonGlobal) : IndexationBase :=
  let raw :=
    let h := strField g.household.raw TaxKernel.K.«ns22aIndexationBase».name
    if h != "" then h else strField g.raw TaxKernel.K.«ns22aIndexationBase».name
  match raw with
  | "doubleIndexed2025" | "literalDouble" => .doubleIndexed2025
  | "from2024SingleStep" => .from2024SingleStep
  | _ => .published

structure NsPersonResult where
  grossTaxCents : Int
  nrtcCents : Int
  dtcCents : Int
  litrCents : Int
  netTaxCents : Int
  deriving Repr, Inhabited

structure NsSummary where
  mode : IndexationBase
  grossTaxCents : Int
  nrtcCents : Int
  dtcCents : Int
  litrCents : Int
  netNsCents : Int
  netNsDollars : Int
  oldOnDollars : Int
  oldOhpDollars : Int
  deriving Repr, Inhabited

/-- Compute 2026 Nova Scotia provincial personal income tax for one adult (in cents). -/
def nsPersonTax26 (sched : Schedule) (p : CaTax26.Person) (inc : CaTax26.Income)
    (f : CaTax26.Family) (claimsLitr : Bool) (litrSpouse : Bool) (litrEligDep : Bool) (litrOtherKids : Nat) : NsPersonResult :=
  let basic := sched.tax { mode := .halfUp } inc.taxable
  -- Spouse / common-law partner or eligible dependant amount (TD1NS-WS 2026 lines 6–7):
  -- max $11,932; $12,820 − net income between $888 and $12,820.
  let sp := match f.spouseNet with
    | some sn => min nsSpouseMax26 (pos (nsSpouseBase26 - sn))
    | none => if f.eligibleDependant then nsSpouseMax26 else 0
  let age := if 65 ≤ p.age then nsAgeTaper26.amount inc.net else 0
  let pen := min nsPensionMax26 (pos p.pension)
  let baseAmounts := nsBpa26 + sp + age + pen + inc.social.creditBase
  let g := pos f.gifts
  let giftCredit := CaTax26.pct nsLowRate (min g nsGiftLowTier) +
    CaTax26.pct nsGiftHighRate (pos (g - nsGiftLowTier))
  let nrtc := CaTax26.pct nsLowRate baseAmounts + giftCredit
  -- Worksheet NS428 line 61520: 8.85 % of taxable eligible dividends (cash dividends + 38 % gross-up).
  let taxableEligDiv := pos p.dividends + inc.grossUp
  let dtc := CaTax26.pct nsEligibleDtcRate taxableEligDiv
  let taxAfterCredits := pos (basic - nrtc - dtc)
  -- NS428 Part C lines 71–85: Nova Scotia low-income tax reduction (one claimant per family).
  let litr :=
    if !claimsLitr then 0 else
    let spouseOrDep := if litrSpouse || litrEligDep then nsLitrSpouseOrDep else 0
    let maxRed := nsLitrBasic + spouseOrDep + nsLitrPerChild * (litrOtherKids : Int)
    let clawback := CaTax26.pct nsLitrPhaseOutRate (pos (f.familyNet - nsLitrThreshold))
    min taxAfterCredits (pos (maxRed - clawback))
  let netTax := taxAfterCredits - litr
  { grossTaxCents := basic, nrtcCents := nrtc, dtcCents := dtc, litrCents := litr, netTaxCents := netTax }

/-- Compute 2026 Nova Scotia provincial PIT summary for a household alongside the default Ontario amounts it replaces. -/
def computeNs26 (args : List String) (c : HouseholdLine) (mode : IndexationBase := .published) : NsSummary :=
  let c26 := { c with year := 2026 }
  let o : CaTax26.Options := { splitPension := args.contains "--split-pension" }
  let y := CaTax26.y2026
  let ps := CaTax26.toPersons c26 o
  let incs := ps.map fun p => CaTax26.income p y
  let spouses := CaTax26.isSpouses c26
  let nk := (CaTax26.kids c26).length
  let nets := incs.map (·.net)
  let familyNet := if spouses then sumInts nets else nets.headD 0
  let hiIdx : Nat := if spouses && (nets.getD 1 0) > (nets.headD 0) then 1 else 0
  let sched := nsSchedule26 mode
  let results : List NsPersonResult := (List.range ps.length).map fun i =>
    let p := ps.getD i default
    let inc := incs.getD i default
    let f : CaTax26.Family :=
      { spouseNet := if spouses then some (nets.getD (1 - i) 0) else none
        eligibleDependant := !spouses && i = 0 && nk > 0
        onDependants := if i = hiIdx then nk else 0
        familyNet := if spouses then familyNet else nets.getD i 0
        gifts := if i = hiIdx then CaTax26.dol c26.charitable else 0 }
    let claimsLitr := if spouses then i = hiIdx else true
    let litrEligDep := !spouses && i = 0 && nk > 0
    let litrOtherKids :=
      if spouses then (if i = hiIdx then nk else 0)
      else if i = 0 && nk > 0 then nk - 1
      else 0
    nsPersonTax26 sched p inc f claimsLitr spouses litrEligDep litrOtherKids
  let grossTaxCents := sumInts (results.map (·.grossTaxCents))
  let nrtcCents := sumInts (results.map (·.nrtcCents))
  let dtcCents := sumInts (results.map (·.dtcCents))
  let litrCents := sumInts (results.map (·.litrCents))
  let netNsCents := sumInts (results.map (·.netTaxCents))
  let netNsDollars := CaTax26.toDollars netNsCents
  let h0 := CaTax26.household c26 o
  let oldOnDollars := CaTax26.toDollars h0.onTax
  let oldOhpDollars := CaTax26.toDollars h0.ohp
  { mode, grossTaxCents, nrtcCents, dtcCents, litrCents, netNsCents, netNsDollars, oldOnDollars, oldOhpDollars }

private def modeStatuteNote : IndexationBase → String
  | .published =>
    "Nova Scotia Income Tax Act, R.S.N.S. 1989, c. 217, ss. 8, 22A(2); Personal Income Tax Indexation Regulations (N.S. Reg. 184/2024, O.I.C. 2024-326) s. 3; O.I.C. 2024-36 (2025 factor 3.1 %), O.I.C. 2025-274 (2026 factor 1.6 %): published 2026 brackets $30,995 / $61,991 / $97,417 / $157,124 (rates 8.79 / 14.95 / 16.67 / 17.50 / 21.00 %); 2026 BPA $11,932 (CRA T4127 122nd ed., TD1NS 2026)"
  | .doubleIndexed2025 =>
    "Nova Scotia Income Tax Act, R.S.N.S. 1989, c. 217, ss. 8, 22A(2) (doubleIndexed2025 literal base conflict mode): 2025 rewritten brackets ($30,507 / $61,015 / $95,883 / $154,650) indexed cumulatively by 3.1 % (2025) and 1.6 % (2026) to $31,956 / $63,912 / $100,437 / $161,995 (rates 8.79 / 14.95 / 16.67 / 17.50 / 21.00 %); 2026 BPA $11,932"
  | .from2024SingleStep =>
    "Nova Scotia Income Tax Act, R.S.N.S. 1989, c. 217, ss. 8, 22A(2) (from2024SingleStep base conflict mode): 2024 statutory brackets ($29,590 / $59,180 / $93,000 / $150,000) indexed once by 1.6 % (2026) to $30,063 / $60,127 / $94,488 / $152,400 (rates 8.79 / 14.95 / 16.67 / 17.50 / 21.00 %); 2026 BPA $11,932"

def charges (args : List String) (g : CanonGlobal) : List Charge :=
  if !isNovaScotiaHousehold g then [] else
  let mode := parseIndexationBase g
  let r := computeNs26 args g.household mode
  let totalTaxableDollars :=
    let c26 := { g.household with year := 2026 }
    let ps := CaTax26.toPersons c26 { splitPension := args.contains "--split-pension" }
    CaTax26.toDollars (sumInts (ps.map fun p => (CaTax26.income p CaTax26.y2026).taxable))
  (if r.oldOnDollars == 0 then [] else
    [flatCharge .pit "localIncomeTax" (-r.oldOnDollars) (level := .local)
      (statute := "Income Tax Regulations s. 2601(1) (residence in Nova Scotia on 31 December); Ontario Taxation Act, 2007 s. 4(1): Ontario provincial income tax removed for Nova Scotia residents")])
  ++ (if r.oldOhpDollars == 0 then [] else
    [flatCharge .pit "OntarioHealthPremium" (-r.oldOhpDollars) (chargeId := some CaGlobal.ChargeIds.ohp)
      (statute := "Income Tax Regulations s. 2601(1) (residence in Nova Scotia on 31 December); Ontario Taxation Act, 2007 s. 24(1): Ontario Health Premium removed for Nova Scotia residents")])
  ++ (if r.netNsDollars == 0 then [] else
    [flatCharge .pit "Nova Scotia provincial personal income tax" r.netNsDollars
      (base := totalTaxableDollars) (level := .local)
      (statute := modeStatuteNote mode)])

def family : Family :=
  { name := "1100 Nova Scotia provincial personal income tax and ITA ss. 8, 22A(2) bracket indexation",
    covers := [],
    run := fun args g _ => charges args g }

def unsupported (g : CanonGlobal) : List String :=
  if !isNovaScotiaHousehold g then [] else
  let adults := g.household.adults
  ["Nova Scotia residence (region = CA-NS): Nova Scotia ITA ss. 8 and 22A(2) bracket indexation base defaults to the published 2026 schedule ($30,995 / $61,991 / $97,417 / $157,124; NS Finance and CRA T4127 122nd ed.); optional input key ns22aIndexationBase selects published, doubleIndexed2025, or from2024SingleStep",
   "Nova Scotia residence (region = CA-NS): provincial refundable benefits (Nova Scotia Affordable Living Tax Credit, Nova Scotia Child Benefit) and non-core NS428 credits (caregiver, disability, tuition, young child, political, equity) are not modelled; Ontario income tax and Ontario Health Premium are removed",
   "Nova Scotia residence (region = CA-NS): consolidated R.S.N.S. 1989, c. 217 PDF on nslegislature.ca was unreachable (connection timeout); 2026 parameters verified from N.S. Reg. 184/2024 (novascotia.ca), NS Department of Finance official indexation page, NS Budgets 2024-2026, CRA T4127 (122nd ed., 2026), and CRA TD1NS (2026)"]
  ++ (if adults.any (fun a => 65 ≤ a.age) then
      ["Nova Scotia residence (region = CA-NS): Nova Scotia Age Tax Credit ($1,000 for qualifying seniors with taxable income under $24,000, NS428 line 98) is not modelled"]
      else [])

/-! ### Compile-time verification guards (2026 figures, verified independently from NS Finance, N.S. Reg. 184/2024, CRA T4127 & TD1NS) -/

private def sampleNsJson (wages : Int) (mode : String := "") : Json :=
  let baseFields : List (String × Json) := [
    ("id", Json.str "CA_ns22a"),
    ("country", Json.str "CA"),
    ("year", toJson (2026 : Int)),
    ("region", Json.str "CA-NS"),
    ("adults", Json.arr #[Json.mkObj [("age", toJson (40 : Nat)), ("wages", toJson wages)]])
  ]
  Json.mkObj (if mode == "" then baseFields else baseFields ++ [("ns22aIndexationBase", Json.str mode)])

private def sampleNsSummary (wages : Int) (mode : IndexationBase := .published) : NsSummary :=
  match parseCanon (sampleNsJson wages) with
  | .ok c => computeNs26 [] c mode
  | .error _ => default

-- Example CA_ns22a: $90,000 wages, age 40, CA-NS, 2026:
--   CPP enh deduction = $1,127.00 -> taxable income = $88,873.00; CPP base = $3,519.45; EI = $1,123.07
--   NRTC = 8.79% * ($11,932 + $3,519.45 + $1,123.07) = 8.79% * $16,574.52 = $1,456.90
--   Published 2026 brackets [30995, 61991, 97417, 157124]: gross = $11,839.59, net = $10,382.69 -> $10,383
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (sampleNsSummary 90000 .published).grossTaxCents == 1183959
#guard (sampleNsSummary 90000 .published).nrtcCents == 145690
#guard (sampleNsSummary 90000 .published).netNsCents == 1038269
#guard (sampleNsSummary 90000 .published).netNsDollars == 10383
#guard (sampleNsSummary 90000 .published).oldOnDollars == 5032
#guard (sampleNsSummary 90000 .published).oldOhpDollars == 750

-- Literal double-indexed 2025 base [31956, 63912, 100437, 161995]: gross = $11,747.35, net = $10,290.45 -> $10,290 (-$92.24 vs published)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (sampleNsSummary 90000 .doubleIndexed2025).grossTaxCents == 1174735
#guard (sampleNsSummary 90000 .doubleIndexed2025).netNsCents == 1029045
#guard (sampleNsSummary 90000 .doubleIndexed2025).netNsDollars == 10290

-- Single-step 2024 base [30063, 60127, 94488, 152400]: gross = $11,929.06, net = $10,472.16 -> $10,472 (+$89.47 vs published)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (sampleNsSummary 90000 .from2024SingleStep).grossTaxCents == 1192906
#guard (sampleNsSummary 90000 .from2024SingleStep).netNsCents == 1047216
#guard (sampleNsSummary 90000 .from2024SingleStep).netNsDollars == 10472

-- High-income ($200,000 wages, TI $198,873.00): spans all 4 indexed thresholds
--   Published = $31,023; doubleIndexed2025 = $30,735 (-$288 CAD); from2024SingleStep = $31,302 (+$279 CAD)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (sampleNsSummary 200000 .published).netNsDollars == 31023
#guard (sampleNsSummary 200000 .doubleIndexed2025).netNsDollars == 30735
#guard (sampleNsSummary 200000 .from2024SingleStep).netNsDollars == 31302

-- Boundary: $0 wages -> $0 Nova Scotia tax, $0 Ontario tax
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (sampleNsSummary 0 .published).netNsDollars == 0
#guard (sampleNsSummary 0 .published).oldOnDollars == 0

-- Non-NS household is untouched
private def nonNsGlobal : CanonGlobal :=
  match parseCanon (Json.mkObj [("id", Json.str "CA_ON"), ("year", toJson (2026 : Int)),
    ("region", Json.str "CA-ON"),
    ("adults", Json.arr #[Json.mkObj [("age", toJson (40 : Nat)), ("wages", toJson (90000 : Int))]])]) with
  | .ok c => { id := "CA_ON", entity := .household, year := 2026, household := c, raw := Json.mkObj [("household", c.raw)] }
  | .error _ => default
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges [] nonNsGlobal).isEmpty

end CaGlobal.Y2026.Req84NsIndexation

-- B6 statute tests: begin (cents, 2026, one Nova Scotia adult aged 40 with interest only; expected values by arithmetic from the anchored 2026 brackets, rates and basic personal amount (CaGlobal/Anchors.lean); not the model's output)
/- Nova Scotia Income Tax Act s. 8 with the 2026 indexed brackets (CRA T4127 Table 8.1): 8.79 % to $30,995, 14.95 % to $61,991;
   basic personal amount $11,932 (Table 8.2) credited at 8.79 % = $1,048.82; NS428 Part C low-income reduction $300 less
   5 % of family net income above $15,000.
   $50,000: 30 995 x 8.79 % + 19 005 x 14.95 % = 2,724.46 + 2,841.25 = 5,565.71; less 1,048.82 = 4,516.89 (reduction 300 - 1,750 = 0)
   $30,995: 2,724.46 - 1,048.82 = 1,675.64
   $15,000: 1,318.50 - 1,048.82 = 269.68, reduced by min(269.68, 300) to 0 -/
-- provenance: statute (Nova Scotia Income Tax Act s. 8 2026 brackets, via anchor anchor_CaGlobal_Y2026_Req84NsIndexation_nsSchedule26; basic personal amount, via anchor anchor_CaGlobal_Y2026_Req84NsIndexation_nsBpa26)
#guard (CaGlobal.Y2026.Req84NsIndexation.computeNs26 [] { id := "n", year := 2026, interest := 50000 }).grossTaxCents == 556571
#guard (CaGlobal.Y2026.Req84NsIndexation.computeNs26 [] { id := "n", year := 2026, interest := 50000 }).nrtcCents == 104882
#guard (CaGlobal.Y2026.Req84NsIndexation.computeNs26 [] { id := "n", year := 2026, interest := 50000 }).netNsCents == 451689
#guard (CaGlobal.Y2026.Req84NsIndexation.computeNs26 [] { id := "n", year := 2026, interest := 30995 }).netNsCents == 167564
#guard (CaGlobal.Y2026.Req84NsIndexation.computeNs26 [] { id := "n", year := 2026, interest := 15000 }).litrCents == 26968
#guard (CaGlobal.Y2026.Req84NsIndexation.computeNs26 [] { id := "n", year := 2026, interest := 15000 }).netNsCents == 0
-- B6 statute tests: end

-- B7 statute tests: begin (cents, 2026, one Nova Scotia adult without family; expected values by arithmetic from the anchored 2026 brackets and basic personal amount (CaGlobal/Anchors.lean); not the model's output)
section B7NsPerson
private def b7inc (x : Int) : CaTax26.Income := { (default : CaTax26.Income) with total := x, net := x, taxable := x }
private def b7fam (x : Int) : CaTax26.Family := { spouseNet := none, eligibleDependant := false, onDependants := 0, familyNet := x, gifts := 0 }
private def b7ns (x : Int) (litr : Bool) : CaGlobal.Y2026.Req84NsIndexation.NsPersonResult :=
  CaGlobal.Y2026.Req84NsIndexation.nsPersonTax26 (CaGlobal.Y2026.Req84NsIndexation.nsSchedule26 .published) default (b7inc x) (b7fam x) litr false false 0
/- Nova Scotia Income Tax Act s. 8 with the 2026 brackets (CRA T4127 122nd ed., Table 8.1): 8.79 % to $30,995, 14.95 % to
   $61,991; basic personal amount $11,932 (Table 8.2) credited at 8.79 % = $1,048.82; NS428 Part C low-income reduction
   $300 less 5 % of family net income above $15,000.
   $50,000: 2,724.46 + 2,841.25 = 5,565.71 gross; less 1,048.82 = 4,516.89. $30,995: 2,724.46 - 1,048.82 = 1,675.64.
   $15,000 with the reduction claimed: 1,318.50 - 1,048.82 = 269.68, reduced by min(269.68, 300): 0. -/
-- provenance: statute (Nova Scotia Income Tax Act s. 8, via anchors anchor_CaGlobal_Y2026_Req84NsIndexation_nsSchedule26 / anchor_CaGlobal_Y2026_Req84NsIndexation_nsBpa26)
#guard (let r := CaGlobal.Y2026.Req84NsIndexation.nsPersonTax26 (CaGlobal.Y2026.Req84NsIndexation.nsSchedule26 .published) default (b7inc 5000000) (b7fam 5000000) false false false 0; [r.grossTaxCents, r.nrtcCents, r.netTaxCents]) == [556571, 104882, 451689]
#guard (CaGlobal.Y2026.Req84NsIndexation.nsPersonTax26 (CaGlobal.Y2026.Req84NsIndexation.nsSchedule26 .published) default (b7inc 3099500) (b7fam 3099500) false false false 0).netTaxCents == 167564
#guard (let r := CaGlobal.Y2026.Req84NsIndexation.nsPersonTax26 (CaGlobal.Y2026.Req84NsIndexation.nsSchedule26 .published) default (b7inc 1500000) (b7fam 1500000) true false false 0; [r.litrCents, r.netTaxCents]) == [26968, 0]
end B7NsPerson
-- B7 statute tests: end
