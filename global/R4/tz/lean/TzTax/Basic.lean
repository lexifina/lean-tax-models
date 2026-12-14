import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Tanzania (Mainland): income tax of a resident individual, Income Tax Act Cap. 332 R.E. 2023, year of income 2025

Sources (Tanzania Revenue Authority "Acts" page, tra.go.tz/resource-center/8; files in `tz/law/`):
* The Income Tax Act [CAP. 332 R.E. 2023] (`The_Income_Tax_Act.pdf`, 146 pages). s. 20(1): "the year of income for
  every person shall be the calendar year". First Schedule para. 1(1) (history notes end "7 of 2023 s. 31"): "1.
  Where the total income does not exceed 3,240,000 | NIL | 2. ... exceeds 3,240,000/= but does not exceed
  Tshs.6,240,000/= | 8% of the amount in excess of Tshs. 3,240,000/= | 3. ... exceeds 6,240,000/= but does not exceed
  9,120,000/= | Tshs.240,000/= plus 20% of the amount in excess of 6,240,000/= | 4. ... exceeds 9,120,000/= but does
  not exceed 12,000,000/= | Tshs. 816,000/= plus 25% ... | 5. Where the total income exceeds 12,000,000/= |
  Tshs.1,536,000/= plus 30% of the amount in excess of 12,000,000/=". Para. 1(7): the Zanzibar rate is set separately
  (the model is Mainland Tanzania). s. 61(1)-(2): an individual's income is reduced by "retirement contributions made
  during the year of income by (a) the individual" to an approved retirement fund, "the actual contribution or the
  statutory amount required whichever is lesser".
* Finance Act 2024 (No. 6 of 2024) s. 46 and Finance Act 2025 (No. 11 of 2025, in force "1st day of July, 2025") s. 60
  amend the First Schedule only in paras. 2 (presumptive tax for transport) and 4 (withholding rates): para. 1 is
  unchanged in 2025.
* National Social Security Fund Act [CAP. 50 R.E. 2023] (nssf.go.tz "Acts"; `nssf_cap50_re2023.pdf`) First Schedule
  "CONTRIBUTIONS FOR EMPLOYEES": one month: "Ten cents for every complete shilling of wages" deductible from wages,
  "Twenty cents for every complete shilling of wages" statutory contribution; "employee's share" means "that portion of
  a statutory contribution set out in the First Schedule to be the employee's share" (the column heading itself reads
  "Employer's share deductible from wages by Employer": FINDINGS). No ceiling.
-/

namespace TzTax
open TaxKernel

/-- First Schedule para. 1(1), annual. -/
def sched : Schedule :=
  Schedule.ofList [(0, 0), (3240000, 800), (6240000, 2000), (9120000, 2500), (12000000, 3000)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide
/-- NSSF Act First Schedule: ten cents for every complete shilling of monthly wages. -/
def nssfMonth (m : Int) : Int := divR .down (10 * pos m) 100

/- NSSF Act Cap.50 R.E.2023, First Schedule (one month):
"Ten cents for every complete shilling of wages". Retain the cents across
all twelve monthly contributions; convert to whole output shillings only
at the end, using the existing downward whole-unit presentation.
National Mainland Tanzania, private-sector NSSF assumption; both 2025 and
2026 use this rule. Official held nssf_cap50_re2023.pdf, NSSF Acts index
https://www.nssf.go.tz/pages/acts, SHA256
2a820e67ed109cd360595ab9c732b7006e94027e16e5a0d4b751ff5e197bec98.
The Finance Acts 2024, 2025 and 2026 have no NSSF amendment part.
-/
def nssfYear (annual : Int) : Int :=
  divR .down (perPeriod 12 (fun m => 10 * pos m) (pos annual)) 100

structure Person where
  tax : Int
  total : Int
  nssf : Int

def person (a : Adult) (member : Bool := true) : Person :=
  let w := pos a.wages
  -- ITA s.61: only retirement contributions actually made to an approved fund reduce income; member=false (input tzApprovedFundMember) = no contribution
  let nssf := if member then nssfYear w else 0 -- NSSF First Schedule: preserve statutory cents until annual output
  let total := pos (w - nssf) + pos a.pension -- ITA ss.7(2)(d),61: periodic pension; contributions on wages only
  { tax := sched.tax Rule.unitDown total, total := total, nssf := nssf }

/-!
2025 and 2026: ITA Cap.332 R.E.2023 ss.7(2)(d),7(3)(a),(h),9(2)(b),61,63;
First Schedule para.1(1)-(3). Official held The_Income_Tax_Act.pdf, TRA index
https://www.tra.go.tz/resource-center/8, SHA256
 a128d3293c3d9c5c019a36d1b3a0d2d1c30d4c79b524eeee6818af5ee3560516.
Pension operative words: "retirement contributions and retirement payments";
exclusion: "retirement contributions and retirement payments ... exempted
under the Public Service Social Security Fund Act". Ordinary periodically paid
private employment pension is the default; an explicit exempt PSSSF payment
is excluded. Commuted and unapproved-fund payments need their separate facts.
Gains operative words: "net gains from the realisation of investment assets".
Para.1(2)(b)(i) limits the special gain to A-B, where A is "any gain from the
realisation of shares and securities in the United Republic" and B the stated
losses. Para.1(3)(a) reserves the greater of other income or "Tshs.3,240,000/="
for the ordinary scale; (b) charges the balance "at the rate of ten percent".
Canonical capitalGains follows the shared contract: domestic long-held listed
shares. Resident DSE shares are excluded by s.3(d). Other net taxable investment
gains require tzCapitalGainsKind=taxableInvestment; a positive
tzShareSecurityNetGains separately establishes taxable domestic securities.
Household aggregates retain
the contract's equal split convention; individual gains require separate returns.
FA2024 s.46, FA2025 s.60 and FA2026 s.27 leave para.1 unchanged.
-/
def pensionStr (raw : Lean.Json) (key : String) : String :=
  match raw.getObjVal? key with | .ok (.str v) => v | _ => ""

def pensionAmount (a : Adult) (raw : Lean.Json) : Int :=
  let k := pensionStr raw "pensionKind"
  if k == "psssfExempt" || k == "commuted" || k == "unapproved" then 0 else pos a.pension

/-- Resident individual's annual tax, ordinary income plus net gains, applying
only the established domestic-share/security portion to para.1(2)-(3). -/
def taxWithGains (ordinary gains special : Int) : Int :=
  let total := pos ordinary + pos gains
  let special := min (pos gains) (pos special)
  if special == 0 || total <= 3240000 then sched.tax Rule.unitDown total else
    let regular := max (total - special) 3240000
    sched.tax Rule.unitDown regular + pos (total - regular) * 1000 / 10000

/-! Resident Mainland share gains, both 2025 and 2026. ITA Cap.332
R.E.2023 s.3, investment asset exclusion (d): "shares or securities listed on
the Dar es Salaam Stock Exchange that are owned by a resident person or a
non-resident person who either alone or with other associate controls less
than twenty five percent of the controlling shares of the issuer company".
The resident alternative is this model's scope; non-resident ownership rules
are not modelled. Canonical capitalGains means domestic long-held listed
shares (shared CONTRACT.md), mapped here to DSE shares. Explicitly declared
taxableInvestment gains and taxable domestic securities remain chargeable
under s.9(2)(b) and First Schedule para.1(1)-(3).
Official held The_Income_Tax_Act.pdf, R.E.2023, TRA
https://www.tra.go.tz/resource-center/8, SHA256
 a128d3293c3d9c5c019a36d1b3a0d2d1c30d4c79b524eeee6818af5ee3560516.
FA2024 s.33 and FA2025 s.47 change other definitions; the FA2026 Income Tax
part leaves s.3(d) unchanged (its DSE reference is in the s.33A cash rule).
-/
def taxableCapitalGains (c : HouseholdLine) : Int :=
  if pensionStr c.raw "tzCapitalGainsKind" == "taxableInvestment"
      || TaxKernel.K.«tzShareSecurityNetGains».int c.raw > 0 then pos c.capitalGains else 0

def gainSplit (c : HouseholdLine) (i : Nat) (x : Int) : Int :=
  if c.adults.length >= 2 then
    if i == 0 then half1 (pos x) else if i == 1 then half2 (pos x) else 0
  else if i == 0 then pos x else 0

def out (c : HouseholdLine) : Out :=
  let raws := (TaxKernel.K.«adults».arr c.raw).toList
  let ps := c.adults.zipIdx.map fun (a, i) =>
    let p := person { a with pension := pensionAmount a (raws.getD i Lean.Json.null) } (TaxKernel.K.«tzApprovedFundMember».bool (raws.getD i Lean.Json.null) true)
    let gain := gainSplit c i (taxableCapitalGains c)
    let special := gainSplit c i (min (taxableCapitalGains c) (pos (TaxKernel.K.«tzShareSecurityNetGains».int c.raw)))
    { p with tax := taxWithGains p.total gain special, total := p.total + gain }
  let pensionNotes := c.adults.zipIdx.filterMap fun (a, i) =>
    let k := pensionStr (raws.getD i Lean.Json.null) "pensionKind"
    if a.pension > 0 && (k == "commuted" || k == "unapproved") then
      some "Pension amount not computed: commuted approved-fund payment or unapproved-fund gain needs statutory classification and contribution basis (ITA s.63; First Schedule para.1(2)-(3))"
    else none
  let unsup :=
    (if (c.adults.map (·.selfEmployment)).any (· ≠ 0) then ["business income (and presumptive tax, First Schedule para.2) not modelled"] else []) ++
    (if c.interest ≠ 0 || c.dividends ≠ 0 || c.rentalIncome ≠ 0 then ["interest, dividends and rents: assessed separately by global income families"] else []) ++
    (if c.capitalGains > 0 then ["capitalGains defaults to resident DSE listed shares excluded by ITA s.3(d); other net taxable investment gains require tzCapitalGainsKind=taxableInvestment, and taxable domestic share/security net portion requires tzShareSecurityNetGains; household ownership uses equal split convention"] else []) ++ pensionNotes
  Out.make c "TZ" "TZS" (sumInts (ps.map (·.tax))) (employeeSocial := sumInts (ps.map (·.nssf)))
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (·.total))), Out.d "nssf" (sumInts (ps.map (·.nssf))),
      Out.dStr "note" (if c.capitalGains > 0 || c.adults.any (fun a => a.pension > 0) then "Mainland Tanzania; individual taxation; ordinary periodic private pension and net taxable gains included; NSSF contributions on actual wages only" else "Mainland Tanzania; individual taxation; First Schedule para. 1(1) on employment income less NSSF 10 % (s. 61)")])
    (unsupported := unsup ++ ["Zanzibar rates (para. 1(7)) not modelled", "PSSSF (public servants) not modelled: private-sector NSSF assumed",
      "wages paid evenly over 12 months (NSSF is monthly)"])

def country : Country := { code := "TZ", name := "Tanzania (Mainland, Income Tax Act Cap. 332)", currency := "TZS", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- The printed fixed amounts of First Schedule para. 1(1): 240,000 at 6,240,000; 816,000 at 9,120,000; 1,536,000 at
   12,000,000 (checked against the bands). -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sched.tax Rule.unitDown 6240000 = 240000
#guard sched.tax Rule.unitDown 9120000 = 816000
#guard sched.tax Rule.unitDown 12000000 = 1536000
/- NSSF: 10 % of complete shillings. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard nssfMonth 1000000 = 100000

/- O5C survivor pins (13 Dec 2026). Source: ITA Cap.332 R.E.2023 (TRA The_Income_Tax_Act.pdf, SHA256 a128d329...0516), in force 2025 and 2026
   (FA2024-FA2026 leave First Schedule para 1(1)-(2) unchanged). -/
-- provenance: statute (ITA Cap.332 First Schedule para 1(1): "Tshs.1,536,000/= plus 30% of the amount in excess of 12,000,000/="): 20,000,000 -> 1,536,000 + 30% x 8,000,000 = 3,936,000
#guard sched.tax Rule.unitDown 20000000 = 3936000
-- provenance: statute (ITA Cap.332 First Schedule para 1(1) top band "30%" and para 1(2) gains on shares "ten percent"): ordinary 20,000,000 + special gains 5,000,000 -> regular 20,000,000 taxed 3,936,000 + 10% x 5,000,000 = 4,436,000
#guard taxWithGains 20000000 5000000 5000000 = 4436000
-- provenance: statute (ITA Cap.332 First Schedule para 1(1) "(ii) Tshs. 3,240,000/=" nil band; para 1(2) "ten percent"): total 4,000,000 -> regular = max(1,000,000, 3,240,000) = 3,240,000 taxed 0; 760,000 x 10% = 76,000
#guard taxWithGains 1000000 3000000 3000000 = 76000
-- provenance: statute (NSSF Act Cap.50 R.E.2023 First Schedule: "Ten cents for every complete shilling of wages"): annual 1,234,567 = 12 months (7 x 102,881 + 5 x 102,880); 10 cents x 1,234,567 = 12,345,670 cents = 123,456.70 -> 123,456
#guard nssfYear 1234567 = 123456

/- PwC Tanzania, Individual - Taxes on personal income (last reviewed 09 Sep 2026), resident rates, monthly: "0 270,000 - 0; 270,000 520,000 - 8; 520,000 760,000 20,000 20; 760,000 1,000,000 68,000 25; 1,000,000 And above 128,000 30". Annual thresholds = 12 x monthly: 3,240,000; 6,240,000; 9,120,000; 12,000,000. -/
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries Tanzania, 2026)
#guard sched == Schedule.ofList [(0, 0), (12 * 270000, 800), (12 * 520000, 2000), (12 * 760000, 2500), (12 * 1000000, 3000)]

end TzTax
