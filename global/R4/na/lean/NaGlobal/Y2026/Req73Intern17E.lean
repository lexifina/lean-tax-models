import NaGlobal.Model
import TaxKernel.Keys
import TaxKernel.KeyRead
import NaGlobal.FamilyIds

/-!
# Namibia 2026: additional corporate deduction for intern training costs — Income Tax Act 24 of 1981 s. 17E (inserted by s. 2 of Act 4 of 2024)

## Official statutory sources (in force for tax year 2026)
1. Income Tax Act, 1981 (Act No. 24 of 1981), consolidated at 16 September 2024 (incorporating Income Tax Amendment Act,
   2024, Act No. 4 of 2024):
   - Held official copy: `R4/na/law/namiblii_ita_2024-09-16_wayback20260212.txt`
     (sha256 `3b4592ccae826cc429289dce526d742287b3c294d1f05e52ebbdc9b0c698d3ac`).
   - URL: `https://namiblii.org/akn/na/act/1981/24/eng@2024-09-16`.
   - Version date: 2024-09-16 (Act 4 of 2024 in force for years of assessment commencing on or after 1 January 2025).
2. Legal Assistance Centre Government Gazette lists for 2025 and 2026 (up to Government Gazette No. 9080, 27 November 2026):
   - URL: `https://www.lac.org.na/index.php/laws/gazettes-2026/` (updated 2026-12-02).
   - Confirms no 2025 or 2026 Income Tax Amendment Act, no amendment to s. 17E or Schedule 4 para. 3, and no Gazette
     notice designating certifying authorities under s. 17E(1).

## Verbatim statutory text
- **ITA s. 17E (inserted by s. 2 of Act 4 of 2024)**:
  - (1) `"registered internship agreement" means an agreement between an employer and an intern and certified by a designated authority; and "designated authority" means any institution or organisation designated by the Minister, by notice in the Gazette, to be an institution or organisation that may certify an internship agreement.`
  - (2) `In addition to actual costs deductions allowable in terms of this Act, where an intern and employer are parties to a registered internship agreement during a year of assessment there shall, in that year of assessment, be allowed to be deducted an internship allowance from the income derived by such employer from the trade carried on by such employer.`
  - (3) `The internship allowance referred to in subsection (2) shall be determined in accordance with the following formula: (A/B) x C - C = Internship allowance in which formula- (a) "A" represents 50 per cent of the amount represented by "C"; (b) "B" represents the corporate tax rate per cent; and (c) "C" represents the actual cost incurred per annum or N$50 000, whichever is the lesser.`
  - (4) `Where a registered internship agreement is for a period of less than 12 months during the year of assessment, the amount of the internship allowance that is allowed to be deducted shall be limited to an amount which is proportionate to the number of months which the intern was a party to the agreement.`
  - (5) `An employer shall not claim an internship allowance for an internship period that exceeds 36 months of internship.`
- **ITA Schedule 4 para. 3 (1)** (as amended by s. 6 (b) of Act 4 of 2024, in force for years of assessment on or after 1 January 2025):
  - (a)(ii) non-mining company: `30 cents` per N$ (`30 %`);
  - (b) mining other than diamonds (and services to licensed miners): `37,5 cents` per N$ (`37.5 %`);
  - (c) diamond mining (and services): `50 cents` per N$ plus `10 %` surcharge (`55 %`);
  - petroleum companies: taxed under Petroleum (Taxation) Act 3 of 1991 (outside ITA; no s. 17E deduction).

## Formula readings under s. 17E (3)
The enacted text defines `"A"` as `50 per cent of the amount represented by "C"` (`0.5 * C`), while `"B"` is the
corporate tax rate per cent and `"C"` is `min(actual cost, N$50 000)`. That wording makes `(A / B) * C - C` quadratic in
`C`:
- **`"purposive"` (default)**: reads `"A"` as the rate `50` (per cent) and `"B"` as the corporate tax rate per cent (`30`,
  `37.5`, `55`), giving `C * (50 - B) / B = C * (5000 - bH) / bH`, floored at 0. At 30 % CIT and `C = N$50 000`, the
  allowance is `N$33 333` (corporate tax reduction `N$10 000`, so the ordinary cost deduction plus the s. 17E allowance
  reduces tax by `50 %` of `C`).
- **`"literal"` (alias `"literal_pct"`)**: applies the enacted text literally with `A = 0.5 * C` and `B = bH / 100`
  (corporate tax rate expressed as a percentage number: `30`, `37.5`, `55`), giving `(50 * C * C) / bH - C`, floored at 0.
  At 30 % CIT and `C = N$50 000`, the allowance is `N$41 616 666`.
- **`"literal_decimal"`**: applies the enacted text literally with `A = 0.5 * C` and `B = bH / 10000` (corporate tax rate
  expressed as a decimal: `0.30`, `0.375`, `0.55`), giving `(5000 * C * C) / bH - C`, floored at 0.
  At 30 % CIT and `C = N$50 000`, the allowance is `N$4 166 616 666`.

## Conditions checklist (Eight Checks #4)
- Corporate employer (`g.entity == .company`) subject to ITA normal tax (excludes `sector == "petroleum"`): **modelled**.
- Registered internship agreement certified by a designated authority (s. 17E(1)-(2)): **input flag** (`registered`,
  `certified`, both default `true`; note in `unsupported` that no Gazette notice designating authorities has been
  published to Gazette No. 9080).
- Trade income & additional to actual costs deductions (s. 17E(2)): **modelled** (added to `company.exemptIncome`, which
  reduces corporate taxable income in `R4.citCharge` on top of the net profit already reflecting actual costs).
- Annual cost cap `min(cost, N$50 000)` (s. 17E(3)(c)): **modelled**.
- Sector corporate tax rate `B` (`30 %`, `37.5 %`, `55 %`) (s. 17E(3)(b) & Sch. 4 para. 3(1)): **modelled**.
- Formula reading (`purposive` vs `literal` / `literal_decimal`) (s. 17E(3)): **input flag** (`naInternFormulaMode` on
  `company` or per-intern `formulaMode`, default `"purposive"`).
- Partial-year proration `months / 12` (s. 17E(4)): **modelled** (`months`, default `12`, clamped to `0..12`).
- Cumulative 36-month internship cap (s. 17E(5)): **modelled** (`priorMonths`, default `0`, remaining `max 0 (36 - priorMonths)`).
- Non-corporate employers (individuals carrying on a trade): **not modelled** (corporate family only).
- Assessed loss creation / carry-forward into subsequent years from excess s. 17E allowance: **not modelled**
  (single-year corporate taxable income is floored at 0).

## Inputs (under `company`)
- `naInterns` (array of objects; preserved for full backwards compatibility with `NaGlobal.Y2026.Interns`) and/or
  `naIntern17E` (array of objects; optional alias). Each object accepts:
  - `cost` (Int, N$ per annum; capped at `50000`),
  - `months` (Int, default `12`; clamped to `0..12`),
  - `priorMonths` (Int, default `0`; cumulative months already claimed against the 36-month limit),
  - `registered` (Bool, default `true`; whether parties hold a registered internship agreement under s. 17E(1)-(2)),
  - `certified` (Bool, default `true`; whether certified by a designated authority under s. 17E(1)),
  - `formulaMode` (String, optional per-intern override of `company.naInternFormulaMode`).
- `naInternFormulaMode` (String, optional on `company`, default `"purposive"`; accepted values: `"purposive"`,
  `"literal"`, `"literal_pct"`, `"literal_decimal"`).
- Absent: every existing 2026 line is unchanged.
-/

namespace NaGlobal.Y2026.Req73Intern17E
open TaxKernel TaxKernel.Global

def cj (g : CanonGlobal) : Lean.Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok j => j
  | .error _ => Lean.Json.mkObj []

/-- All intern entries supplied under `company.naInterns` and/or `company.naIntern17E`. -/
def interns (g : CanonGlobal) : List Lean.Json :=
  if g.entity != .company then [] else
  (TaxKernel.K.«naInterns».arr (cj g)).toList ++ (TaxKernel.K.«naIntern17E».arr (cj g)).toList

/-- Whether the company is outside the Income Tax Act (e.g. petroleum companies taxed under Act 3 of 1991). -/
def isOutsideIta (g : CanonGlobal) : Bool :=
  (NaGlobal.citSec.outsideOf g).isSome

/-- "B": the company's corporate tax rate per cent, in hundredths of a percent (`3000` = 30 %, `3750` = 37.5 %, `5500` = 55 %). -/
def rateH (g : CanonGlobal) : Int :=
  let s := TaxKernel.K.«sector».str (cj g) ""
  if s == "diamondMining" then 5500 else if s == "mining" then 3750 else 3000

/-- Company-level default formula mode (`"purposive"`, `"literal"`, `"literal_pct"`, or `"literal_decimal"`). -/
def companyMode (g : CanonGlobal) : String :=
  let m := TaxKernel.K.«naInternFormulaMode».str (cj g) "purposive"
  if m == "" then "purposive" else m

/-- Effective formula mode for a single intern entry. -/
def itemMode (dflt : String) (j : Lean.Json) : String :=
  let m := TaxKernel.K.«formulaMode».str j ""
  if m == "" then dflt else m

/-- Whether an intern entry satisfies s. 17E(1)-(2) registered and certified agreement conditions. -/
def isRegistered (j : Lean.Json) : Bool :=
  TaxKernel.K.«registered».bool j true && TaxKernel.K.«certified».bool j true

/-- Compute the s. 17E(3)-(5) internship allowance for a single intern under the specified mode and rate `bH`. -/
def allowanceOf (bH : Int) (dfltMode : String) (j : Lean.Json) : Int :=
  if !isRegistered j || bH ≤ 0 then 0 else
  let c := min (pos (TaxKernel.K.«cost».int j)) 50000
  if c ≤ 0 then 0 else
  let months := min 12 (pos (TaxKernel.K.«months».int j 12))
  let allowed := min months (pos (36 - pos (TaxKernel.K.«priorMonths».int j)))
  if allowed ≤ 0 then 0 else
  let mode := itemMode dfltMode j
  let full :=
    if mode == "literal" || mode == "literal_pct" then
      -- Enacted s. 17E(3)(a)-(c): A = 0.5 * C, B = bH / 100 => (A / B) * C - C = (50 * C^2) / bH - C
      pos (divR .down (50 * c * c) bH - c)
    else if mode == "literal_decimal" then
      -- Enacted s. 17E(3)(a)-(c) with B as decimal (bH / 10000) => (5000 * C^2) / bH - C
      pos (divR .down (5000 * c * c) bH - c)
    else
      -- Purposive reading: A = 50 (per cent), B = bH / 100 => C * (5000 - bH) / bH
      pos (divR .down (c * (5000 - bH)) bH)
  divR .down (full * allowed) 12

/-- Total s. 17E internship allowance for the company (0 for non-companies or petroleum companies outside ITA). -/
def allowance (g : CanonGlobal) : Int :=
  if g.entity != .company || isOutsideIta g then 0 else
  let bH := rateH g
  let dflt := companyMode g
  (interns g).foldl (fun s j => s + allowanceOf bH dflt j) 0

private def hasLiteralMode (g : CanonGlobal) : Bool :=
  let dflt := companyMode g
  (interns g).any fun j =>
    let m := itemMode dflt j
    m == "literal" || m == "literal_pct" || m == "literal_decimal"

def note (g : CanonGlobal) (a : Int) : String :=
  if hasLiteralMode g then
    s!"; ITA s. 17E (Act 4 of 2024): internship allowance {a} under enacted literal formula (A/B) x C - C with A = 50 % of C and B = corporate tax rate (C capped at N$50 000, prorated by months, max 36 months); literal wording squares C"
  else
    s!"; ITA s. 17E (Act 4 of 2024): internship allowance {a} under purposive reading of (A/B) x C - C with A = 50 % and B = corporate tax rate per cent (C capped at N$50 000, prorated by months, max 36 months); enacted text defines A as 50 % of C (use formulaMode='literal' for enacted quadratic formula)"

/-- The 2026 corporate family (`1200 Normal tax on companies`) incorporating ITA s. 17E internship allowance. -/
def family : Family := Family.withFamilyId (
  { name := NaGlobal.corporate.name, covers := NaGlobal.corporate.covers,
    run := fun a g p =>
      let x := allowance g
      if x == 0 then NaGlobal.corporate.run a g p else
      let g' := { g with company := { g.company with exemptIncome := g.company.exemptIncome + x } }
      (NaGlobal.corporate.run a g' p).map fun ch =>
        if ch.tax == NaGlobal.citR.name then { ch with statute := ch.statute ++ note g x } else ch }) NaGlobal.FamilyIds.fam1200NormalTaxOnCompanies

/-- Diagnostic notes emitted only when intern inputs (`naInterns` or `naIntern17E`) are supplied on a company. -/
def unsupported (g : CanonGlobal) : List String :=
  let xs := interns g
  if xs.isEmpty then [] else
  let dflt := companyMode g
  let knownMode (m : String) : Bool :=
    m == "purposive" || m == "literal" || m == "literal_pct" || m == "literal_decimal"
  (if isOutsideIta g then
    ["1200 ITA s. 17E: petroleum company is taxed under the Petroleum (Taxation) Act 3 of 1991 (outside ITA); s. 17E internship allowance is not applied"]
   else []) ++
  (if xs.any (fun j => !isRegistered j) then
    ["1200 ITA s. 17E (1)-(2): one or more intern entries excluded because registered or certified flag is false"]
   else []) ++
  (if xs.any (fun j => !knownMode (itemMode dflt j)) then
    ["1200 ITA s. 17E (3): unrecognised formulaMode defaulted to purposive (accepted: purposive, literal, literal_pct, literal_decimal)"]
   else []) ++
  ["1200 ITA s. 17E (1): Minister's Gazette designation of certifying authorities not gazetted up to Government Gazette No. 9080 (27 Nov 2026); certification is controlled by the input flag registered/certified"]

/-! ## Unit checks -/

private def mkIntern (cost : Int) (m : Int := 12) (pm : Int := 0) (reg : Bool := true) (mode : String := "") : Lean.Json :=
  Lean.Json.mkObj <|
    [("cost", Lean.toJson cost), ("months", Lean.toJson m), ("priorMonths", Lean.toJson pm),
     ("registered", Lean.toJson reg)] ++
    (if mode == "" then [] else [("formulaMode", Lean.toJson mode)])

-- Purposive mode at 30 % (general): C=50000 -> 33333; C=40000 -> 26666; cap at 50000; 6m proration; 36m cap
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard allowanceOf 3000 "purposive" (mkIntern 50000) == 33333
#guard allowanceOf 3000 "purposive" (mkIntern 40000) == 26666
#guard allowanceOf 3000 "purposive" (mkIntern 80000) == 33333
#guard allowanceOf 3000 "purposive" (mkIntern 40000 6) == 13333
#guard allowanceOf 3000 "purposive" (mkIntern 50000 6) == 16666
#guard allowanceOf 3000 "purposive" (mkIntern 40000 12 30) == 13333
#guard allowanceOf 3000 "purposive" (mkIntern 40000 12 36) == 0
#guard allowanceOf 3000 "purposive" (mkIntern 50000 12 0 false) == 0

-- Purposive mode across sectors: mining 37.5 %, diamondMining 55 %
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard allowanceOf 3750 "purposive" (mkIntern 50000) == 16666
#guard allowanceOf 3750 "purposive" (mkIntern 40000) == 13333
#guard allowanceOf 5500 "purposive" (mkIntern 50000) == 0

-- Enacted literal mode (A = 0.5 * C, B = corporate rate per cent): (50 * C^2) / bH - C
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard allowanceOf 3000 "literal" (mkIntern 50000) == 41616666
#guard allowanceOf 3000 "literal" (mkIntern 40000) == 26626666
#guard allowanceOf 3000 "literal" (mkIntern 80000) == 41616666
#guard allowanceOf 3000 "literal" (mkIntern 40000 6) == 13313333
#guard allowanceOf 3000 "literal" (mkIntern 50000 12 30) == 20808333
#guard allowanceOf 3000 "literal" (mkIntern 50000 12 36) == 0
#guard allowanceOf 3750 "literal" (mkIntern 50000) == 33283333
#guard allowanceOf 5500 "literal" (mkIntern 50000) == 22677272

-- Enacted literal decimal mode (A = 0.5 * C, B = corporate rate as decimal): (5000 * C^2) / bH - C
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard allowanceOf 3000 "literal_decimal" (mkIntern 50000) == 4166616666

-- End-to-end family check: baseline vs purposive vs literal vs petroleum
private def parseG (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default

private def exBase : CanonGlobal :=
  parseG "{\"schema\":\"global/2.0\",\"id\":\"NA_int17e\",\"country\":\"NA\",\"year\":2026,\"entity\":\"company\",\"company\":{\"id\":\"NA_int17e\",\"country\":\"NA\",\"year\":2026,\"revenue\":5000000,\"profit\":500000}}"

private def exPurp : CanonGlobal :=
  parseG "{\"schema\":\"global/2.0\",\"id\":\"NA_int17e_p\",\"country\":\"NA\",\"year\":2026,\"entity\":\"company\",\"company\":{\"revenue\":5000000,\"profit\":500000,\"naInterns\":[{\"cost\":50000,\"months\":12}]}}"

private def exLit : CanonGlobal :=
  parseG "{\"schema\":\"global/2.0\",\"id\":\"NA_int17e_l\",\"country\":\"NA\",\"year\":2026,\"entity\":\"company\",\"company\":{\"revenue\":5000000,\"profit\":500000,\"naInternFormulaMode\":\"literal\",\"naIntern17E\":[{\"cost\":50000,\"months\":12}]}}"

private def exPet : CanonGlobal :=
  parseG "{\"schema\":\"global/2.0\",\"id\":\"NA_int17e_pet\",\"country\":\"NA\",\"year\":2026,\"entity\":\"company\",\"company\":{\"revenue\":5000000,\"profit\":500000,\"sector\":\"petroleum\",\"naInterns\":[{\"cost\":50000,\"months\":12}]}}"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((family.run [] exBase []).map (·.due)) == [150000]
#guard ((family.run [] exPurp []).map (·.due)) == [140000]
#guard ((family.run [] exLit []).map (·.due)) == [0]
#guard ((family.run [] exPet []).map (·.due)) == []
#guard allowance exPet == 0
#guard unsupported exBase == []

end NaGlobal.Y2026.Req73Intern17E
