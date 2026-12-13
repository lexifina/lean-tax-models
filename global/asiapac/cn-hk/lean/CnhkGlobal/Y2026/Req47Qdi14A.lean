import CnhkGlobal.Corporate
import TaxKernel.Keys
import TaxKernel.KeyRead
import CnhkGlobal.FamilyIds

/-!
# Hong Kong 2026/27: qualifying debt instruments (QDI) profits tax regime (1200), IRO (Cap. 112) ss. 14A & 26A

## Official source (tax year 2026 / YA 2026/27)
* Official Hong Kong Department of Justice current legislation XML bundle on data.gov.hk:
  URL: `https://resource.data.one.gov.hk/doj/data/hkel_c_leg_cap_1_cap_300_en.zip`
  (Last-Modified: `2026-11-30 13:00:05 GMT`)
  Member: `cap_112_en_c\cap_112_20261113000000_en_c.xml` (Inland Revenue Ordinance, Cap. 112,
  `docStatus: In effect`, version date `2026-11-13`,
  SHA-256: `50d7ff5d8fc1e47e01609eb0935c4665e59f29c61c01329b371f46ed84234c1c`).
* Applies to tax year 2026 (YA 2026/27). Tax year 2025 is unchanged.

## Operative statutory provisions and figures
* **Schedule 8** (rate of profits tax for a corporation): "For the year of assessment 2008/09 and for each
  year after that year 16 1/2%".
* **Schedule 8B s. 2(a)** (two-tiered rates on "section 14 assessable profits"): 8.25% up to $2,000,000,
  16.5% over $2,000,000.
* **s. 14A(1)**: interest paid or payable on, or gain/profit on sale/disposal/redemption of, a
  `medium term debt instrument` or `short term debt instrument` "are chargeable to tax under this Part at
  one-half of the rate specified in Schedule 1 or Schedule 8, as the case may be" — for corporations,
  16.5% / 2 = **8.25%** (`825 / 10000`), charged separately outside Sch. 8B "section 14 assessable profits".
* **s. 14A(1A)**: s. 14A(1) does not apply to a medium term debt instrument issued on or after
  `25 March 2011`, or a short term debt instrument, if at receipt/accrual the person is an `associate` of
  the issuer.
* **s. 14A(1B)**: "interest paid or payable on a debt instrument issued on or after 1 April 2018; and (b)
  any gain or profit on the sale or other disposal, or on the redemption on maturity or presentment, of the
  debt instrument, received by or accrued to a person are not chargeable to tax under this Part" (**0%**).
* **s. 14A(1C)**: s. 14A(1B) does not apply if at receipt/accrual the person is an `associate` of the issuer.
* **s. 14A(4) `debt instrument`** — "an instrument specified in Part 1 of Schedule 6" (bill of exchange
  Cap. 19 s. 3; promissory note Cap. 19 s. 89; or other transferable obligation other than a regulatory
  capital security) that satisfies all of:
  - `(a)` "(i) in respect of a debt issue which in its entirety has been lodged with and cleared by the
    Central Moneymarkets Unit operated by the Monetary Authority; or (ii) listed on a stock exchange in Hong
    Kong" (Replaced 32 of 2018 s. 18; s. 14A(8));
  - `(b)` "subject to subsection (5), is issued by a person and has at all relevant times a credit rating
    acceptable to the Monetary Authority from a credit rating agency recognized by the Monetary Authority";
  - `(d)` "subject to subsection (5), has— (i) where it is issued before 1 April 1999, a minimum
    denomination of $500,000 or its equivalent in a foreign currency; or (ii) where it is issued on or after
    1 April 1999, a minimum denomination of $50,000 or its equivalent in a foreign currency";
  - `(e)` "is, at issuance, issued in Hong Kong to— (i) 10 or more persons; or (ii) less than 10 persons
    none of whom is an associate of the issuer of the instrument";
  - `(f)` "if it is a scripless instrument, it is one that would qualify in the terms of this definition if
    it were in a physical form";
  - `(g)` "is issued on or after 24 May 1996".
* **s. 14A(4) `medium term debt instrument`**:
  - `(a)` issued before `5 March 2003`, original maturity >= 5 years or undated, cannot be redeemed within
    5 years from issue; or
  - `(b)` issued `5 March 2003` to `31 March 2018`, original maturity >= 3 years and < 7 years or undated,
    can be redeemed within 7 years from issue but not within the first 3 years.
* **s. 14A(4) `short term debt instrument`**: issued `25 March 2011` to `31 March 2018`, original maturity
  < 3 years or undated, can be redeemed within 3 years from issue.
* **s. 14A(4A)**: carve-out from `associated corporation` para (c) (common control) for instruments issued
  on or after `25 March 2011` where both holder and issuer are wholly owned by HK Government / same central
  government, or >50% voting power is held by government investment vehicle(s) / wholly owned subsidiary
  (Cap. 622 s. 357(3)), or separate government enterprises.
* **s. 14A(5)**: Financial Secretary order waiving credit rating (`(a)`) or fixing a different minimum
  denomination (`(b)`).
* **s. 14A(7)**: "An amount of loss incurred or sustained by a person from a transaction in or related to a
  debt instrument issued on or after 1 April 2018 in a year of assessment cannot be set off against the
  person's assessable profits for the year of assessment or any subsequent year of assessment."
* **s. 26A(1)(h)-(i), (1B), (2)**: interest and gains on a `long term debt instrument` (a s. 14A `debt
  instrument` issued `5 March 2003` to `31 March 2018`, original maturity >= 7 years or undated, cannot be
  redeemed within 7 years from issue) "shall not be included in the profits of any corporation or other
  person chargeable to tax under this Part" (**0%**), except for an associate on instruments issued on or
  after `25 March 2011` (s. 26A(1B)).

## Condition checklist (Eight Checks #4)
* s. 14A(4) `debt instrument` Schedule 6 Part 1 (excl. regulatory capital security): input flag `schedule6Part1` (default true).
* s. 14A(4)(a) CMU lodgement / HK stock exchange listing: modelled via input flags `lodgedCmu` / `listedHkStockExchange`.
* s. 14A(4)(b) & (5)(a) credit rating / FS waiver: modelled via `acceptableCreditRating` / `fsCreditRatingWaiver`.
* s. 14A(4)(d) & (5)(b) minimum denomination ($500,000 pre-1999-04-01; $50,000 from 1999-04-01; FS order): modelled via `denominationHkd` / `fsMinDenominationHkd`.
* s. 14A(4)(e) issued in HK to >=10 persons or <10 non-associates: modelled via `issuedInHk`, `initialHoldersCount`, `initialHoldersNonAssociate`.
* s. 14A(4)(f) scripless physical-form equivalence: input flag `scriplessQualifiesIfPhysical` (default true).
* s. 14A(4)(g) issued on or after 1996-05-24: modelled on `issueDate`.
* s. 14A(4) medium/short & s. 26A(2) long maturity/redemption tests: modelled on `originalMaturityYears`, `undated`, `earliestRedemptionYears` (with fallback to `term` when omitted).
* s. 14A(1A)/(1C), s. 26A(1B) associate bar & s. 14A(4A) government common-control carve-out: input flags `associate` and `govCommonControlCarveOut` (corporate group shareholding graph not modelled).
* s. 14A(7) non-set-off of post-2018 QDI losses: current-year loss add-back modelled via negative `amount` or positive `loss`; multi-year carry-forward disallowance not modelled.
* s. 14A(6) / Sch. 17A s. 21 specified alternative bond scheme (sukuk) modifications: not modelled.
* Non-corporate Sch. 1 half-rate (7.5%): not modelled (this family covers `entity = company`).

## Input keys (`company.qdiIncome`)
Array of objects on `company.qdiIncome` (absent: ordinary profits tax unchanged):
* `amount` (Int, default 0): QDI interest/gains included in `company.profit` (if negative on a post-2018 QDI, treated as a s. 14A(7) disallowed loss already deducted in `profit`).
* `loss` (Int, default 0): positive loss from a post-2018 QDI already deducted in `company.profit`, added back under s. 14A(7).
* `issueDate` (String YYYY-MM-DD, default `"2018-04-01"`).
* `term` (String `"short" | "medium" | "long"`, default `"medium"`, used for pre-2018 instruments if explicit maturity/redemption keys are omitted).
* `originalMaturityYears` (Int, optional), `undated` (Bool, optional), `earliestRedemptionYears` (Int, optional).
* `associate` (Bool, default false), `govCommonControlCarveOut` (Bool, default false).
* `schedule6Part1` (Bool, default true), `lodgedCmu` (Bool, optional), `listedHkStockExchange` (Bool, optional).
* `acceptableCreditRating` (Bool, default true), `fsCreditRatingWaiver` (Bool, default false).
* `denominationHkd` (Int, optional), `fsMinDenominationHkd` (Int, optional).
* `issuedInHk` (Bool, default true), `initialHoldersCount` (Int, optional), `initialHoldersNonAssociate` (Bool, default false).
* `scriplessQualifiesIfPhysical` (Bool, default true).
-/

namespace CnhkGlobal.Y2026.Req47Qdi14A
open TaxKernel TaxKernel.Global

def cj (g : CanonGlobal) : Lean.Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok j => j
  | .error _ => Lean.Json.mkObj []

def items (g : CanonGlobal) : List Lean.Json :=
  if g.entity != .company then [] else (TaxKernel.K.«qdiIncome».arr (cj g)).toList

/-- IRO s. 14A(4) `debt instrument` qualification test (with s. 14A(5) FS order waivers). -/
def isQualifyingDebtInstrument (j : Lean.Json) : Bool :=
  let d := TaxKernel.K.«issueDate».str j "2018-04-01"
  -- (g) issued on or after 24 May 1996
  let okDate := !(d < "1996-05-24")
  -- Part 1 of Schedule 6 (excluding regulatory capital security)
  let okSch6 := TaxKernel.K.«schedule6Part1».bool j true
  -- (a)(i) CMU lodgement/clearing OR (a)(ii) listed on a stock exchange in Hong Kong (s. 14A(8))
  let okClearingOrListing :=
    if TaxKernel.K.«lodgedCmu».has j || TaxKernel.K.«listedHkStockExchange».has j then
      TaxKernel.K.«lodgedCmu».bool j false || TaxKernel.K.«listedHkStockExchange».bool j false
    else true
  -- (b) acceptable credit rating, subject to s. 14A(5)(a) Financial Secretary waiver
  let okRating := TaxKernel.K.«fsCreditRatingWaiver».bool j false || TaxKernel.K.«acceptableCreditRating».bool j true
  -- (d) minimum denomination ($500,000 before 1999-04-01; $50,000 from 1999-04-01), subject to s. 14A(5)(b)
  let minDenom : Int :=
    if TaxKernel.K.«fsMinDenominationHkd».has j then pos (TaxKernel.K.«fsMinDenominationHkd».int j)
    else if d < "1999-04-01" then 500000
    else 50000
  let okDenom :=
    if TaxKernel.K.«denominationHkd».has j then TaxKernel.K.«denominationHkd».int j >= minDenom
    else true
  -- (e) issued in Hong Kong to >=10 persons, or <10 persons none of whom is an associate
  let okIssuedHk := TaxKernel.K.«issuedInHk».bool j true
  let okInitialHolders :=
    if TaxKernel.K.«initialHoldersCount».has j then
      let n := TaxKernel.K.«initialHoldersCount».int j
      n >= 10 || (n > 0 && TaxKernel.K.«initialHoldersNonAssociate».bool j false)
    else true
  -- (f) scripless physical-form equivalence
  let okScripless := TaxKernel.K.«scriplessQualifiesIfPhysical».bool j true
  okDate && okSch6 && okClearingOrListing && okRating && okDenom && okIssuedHk && okInitialHolders && okScripless

/-- Effective associate status after s. 14A(4A) government common-control carve-out (from 2011-03-25). -/
def isEffectiveAssociate (j : Lean.Json) (d : String) : Bool :=
  if !TaxKernel.K.«associate».bool j false then false
  else if !(d < "2011-03-25") && TaxKernel.K.«govCommonControlCarveOut».bool j false then false
  else true

/-- Treatment code for a single QDI item:
  0 = exempt / not chargeable (s. 14A(1B) or s. 26A(1)(h)-(i)),
  1 = concessionary half-rate 8.25% (s. 14A(1)),
  2 = ordinary profits tax (disqualified under s. 14A(4) or associate-excluded under s. 14A(1A)/(1C)/s. 26A(1B)). -/
def treat (j : Lean.Json) : Nat :=
  if !isQualifyingDebtInstrument j then 2
  else
    let d := TaxKernel.K.«issueDate».str j "2018-04-01"
    let a := isEffectiveAssociate j d
    -- Post-1 April 2018 debt instrument: s. 14A(1B) exempt unless associate (s. 14A(1C))
    if !(d < "2018-04-01") then
      if a then 2 else 0
    -- Pre-1 April 2018: classify using explicit s. 14A(4)/s. 26A(2) maturity & redemption fields if given
    else if TaxKernel.K.«originalMaturityYears».has j || TaxKernel.K.«undated».has j || TaxKernel.K.«earliestRedemptionYears».has j then
      let undated := TaxKernel.K.«undated».bool j false
      let mat := TaxKernel.K.«originalMaturityYears».int j 0
      let hasRed := TaxKernel.K.«earliestRedemptionYears».has j
      let red := if hasRed then TaxKernel.K.«earliestRedemptionYears».int j 0 else mat
      if d < "2003-03-05" then
        -- s. 14A(4) medium term para (a): >= 5y or undated, cannot be redeemed within 5y
        if (undated || mat >= 5) && (!undated || hasRed) && red >= 5 then 1 else 2
      else
        -- Issued 2003-03-05 to 2018-03-31
        if undated && !hasRed then 2
        else if (undated || mat >= 7) && red >= 7 then
          -- s. 26A(2) long term debt instrument
          if a && !(d < "2011-03-25") then 2 else 0
        else if (undated || (mat >= 3 && mat < 7)) && red >= 3 && red < 7 then
          -- s. 14A(4) medium term debt instrument para (b)
          if a && !(d < "2011-03-25") then 2 else 1
        else if !(d < "2011-03-25") && (undated || mat < 3) && red < 3 then
          -- s. 14A(4) short term debt instrument
          if a then 2 else 1
        else 2
    -- Fallback to `term` string when explicit maturity/redemption fields are absent
    else
      let t := TaxKernel.K.«term».str j "medium"
      if t == "long" then
        if a && !(d < "2011-03-25") then 2 else if d < "2003-03-05" then 1 else 0
      else if t == "short" then
        if a || d < "2011-03-25" then 2 else 1
      else if t == "medium" then
        if a && !(d < "2011-03-25") then 2 else 1
      else 2

def sumOf (g : CanonGlobal) (k : Nat) : Int :=
  ((items g).filter (fun j => treat j == k)).foldl (fun s j => s + pos (TaxKernel.K.«amount».int j)) 0

/-- IRO s. 14A(7): loss on a qualifying debt instrument issued on or after 1 April 2018 cannot be set off
against assessable profits, so any such loss already deducted in `company.profit` is added back. -/
def disallowedPost2018Loss (g : CanonGlobal) : Int :=
  (items g).foldl (fun s j =>
    let d := TaxKernel.K.«issueDate».str j "2018-04-01"
    if isQualifyingDebtInstrument j && !(d < "2018-04-01") then
      let amt := TaxKernel.K.«amount».int j 0
      let negAmt := if amt < 0 then -amt else 0
      let expLoss := pos (TaxKernel.K.«loss».int j 0)
      s + negAmt + expLoss
    else s) 0

def note (e h lossAddBack : Int) : String :=
  s!"; IRO s. 14A(1B)/(4) & s. 26A(1)(h)-(i): qualifying debt instrument profits {e} not chargeable; s. 14A(1)/(4): {h} charged at one-half of Sch. 8 rate (8.25% separate charge, outside Sch. 8B s. 14 assessable profits)"
  ++ (if lossAddBack == 0 then "" else s!"; s. 14A(7): post-2018 QDI loss {lossAddBack} disallowed and added back")

def halfCharge (h : Int) : Charge :=
  charge .cit "Profits tax at the concessionary rate (qualifying debt instruments)" h id
    (fun b => divR .down (825 * b) BP)
    (statute := "IRO (Cap. 112) s. 14A(1), (4): qualifying medium/short term debt instruments \"at one-half of the rate specified in Schedule 1 or Schedule 8\" (16.5% / 2 = 8.25%)")

/-- The 2026 profits tax family with full IRO s. 14A(4) QDI qualification, concessionary half-rate,
post-2018 / long-term exemption, s. 14A(4A) carve-out, and s. 14A(7) loss add-back. -/
def family : Family :=
  { name := "1200 corporate income tax and withholding", id := some CnhkGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding, covers := [.cit],
    run := fun _ g _ => if g.entity != .company then [] else
      let co0 := Corporate.companyAfterRetirementRecords g
      let e := sumOf g 0
      let h := sumOf g 1
      let l := disallowedPost2018Loss g
      let changed := e + h + l != 0
      let co := if !changed then co0 else
        { co0 with exemptIncome := co0.exemptIncome + e + h, addBacks := co0.addBacks + l }
      let st := Corporate.citStatute ++ Corporate.employerMpfStatute g ++ Corporate.rorEmployerRefundStatute g
      [Corporate.sch43 g (Corporate.cit.citCharge co (if !changed then st else st ++ note e h l))]
      ++ (if h == 0 then [] else [halfCharge h])
      ++ Corporate.wht.charges g.company
      ++ Corporate.royaltyCharges g }

/-! ## Verification guards against enacted Cap. 112 ss. 14A & 26A -/

private def mkQ (kvs : List (String × Lean.Json)) : Lean.Json := Lean.Json.mkObj kvs

-- Backwards-compatible cases (post-2018, medium, short, long, associate)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard treat (mkQ [("amount", 400000), ("issueDate", "2020-06-01"), ("term", "medium"), ("associate", false)]) == 0
#guard treat (mkQ [("amount", 400000), ("issueDate", "2020-06-01"), ("term", "medium"), ("associate", true)]) == 2
#guard treat (mkQ [("amount", 400000), ("issueDate", "2015-01-01"), ("term", "medium"), ("associate", false)]) == 1
#guard treat (mkQ [("amount", 400000), ("issueDate", "2015-01-01"), ("term", "medium"), ("associate", true)]) == 2
#guard treat (mkQ [("amount", 400000), ("issueDate", "2010-01-01"), ("term", "medium"), ("associate", true)]) == 1
#guard treat (mkQ [("amount", 400000), ("issueDate", "2012-01-01"), ("term", "short"), ("associate", false)]) == 1
#guard treat (mkQ [("amount", 400000), ("issueDate", "2012-01-01"), ("term", "long"), ("associate", false)]) == 0

-- s. 14A(4)(g): issued before 1996-05-24 is disqualified
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard treat (mkQ [("amount", 400000), ("issueDate", "1996-05-23"), ("term", "medium")]) == 2
#guard treat (mkQ [("amount", 400000), ("issueDate", "1996-05-24"), ("term", "medium")]) == 1

-- s. 14A(4)(a): CMU or HK stock exchange listing
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard treat (mkQ [("amount", 400000), ("issueDate", "2024-01-01"), ("lodgedCmu", false), ("listedHkStockExchange", false)]) == 2
#guard treat (mkQ [("amount", 400000), ("issueDate", "2024-01-01"), ("lodgedCmu", false), ("listedHkStockExchange", true)]) == 0

-- s. 14A(4)(b) & (5)(a): credit rating / FS waiver
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard treat (mkQ [("amount", 400000), ("issueDate", "2024-01-01"), ("acceptableCreditRating", false)]) == 2
#guard treat (mkQ [("amount", 400000), ("issueDate", "2024-01-01"), ("acceptableCreditRating", false), ("fsCreditRatingWaiver", true)]) == 0

-- s. 14A(4)(d) & (5)(b): minimum denomination ($500,000 pre-1999-04-01; $50,000 from 1999-04-01)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard treat (mkQ [("amount", 400000), ("issueDate", "1998-06-01"), ("denominationHkd", 400000)]) == 2
#guard treat (mkQ [("amount", 400000), ("issueDate", "1998-06-01"), ("denominationHkd", 500000)]) == 1
#guard treat (mkQ [("amount", 400000), ("issueDate", "2024-01-01"), ("denominationHkd", 49999)]) == 2
#guard treat (mkQ [("amount", 400000), ("issueDate", "2024-01-01"), ("denominationHkd", 50000)]) == 0
#guard treat (mkQ [("amount", 400000), ("issueDate", "2024-01-01"), ("denominationHkd", 10000), ("fsMinDenominationHkd", 10000)]) == 0

-- s. 14A(4)(e): issued in HK to >=10 persons or <10 non-associates
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard treat (mkQ [("amount", 400000), ("issueDate", "2024-01-01"), ("issuedInHk", false)]) == 2
#guard treat (mkQ [("amount", 400000), ("issueDate", "2024-01-01"), ("initialHoldersCount", 5), ("initialHoldersNonAssociate", false)]) == 2
#guard treat (mkQ [("amount", 400000), ("issueDate", "2024-01-01"), ("initialHoldersCount", 5), ("initialHoldersNonAssociate", true)]) == 0
#guard treat (mkQ [("amount", 400000), ("issueDate", "2024-01-01"), ("initialHoldersCount", 10), ("initialHoldersNonAssociate", false)]) == 0

-- s. 14A(4)(f) & Schedule 6 Part 1
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard treat (mkQ [("amount", 400000), ("issueDate", "2024-01-01"), ("schedule6Part1", false)]) == 2
#guard treat (mkQ [("amount", 400000), ("issueDate", "2024-01-01"), ("scriplessQualifiesIfPhysical", false)]) == 2

-- s. 14A(4A): government common-control carve-out from associate bar (from 2011-03-25)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard treat (mkQ [("amount", 400000), ("issueDate", "2024-01-01"), ("associate", true), ("govCommonControlCarveOut", true)]) == 0

-- Explicit s. 14A(4) / s. 26A(2) maturity & redemption windows
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard treat (mkQ [("amount", 400000), ("issueDate", "2000-01-01"), ("originalMaturityYears", 4)]) == 2
#guard treat (mkQ [("amount", 400000), ("issueDate", "2000-01-01"), ("originalMaturityYears", 5)]) == 1
#guard treat (mkQ [("amount", 400000), ("issueDate", "2015-01-01"), ("originalMaturityYears", 10), ("earliestRedemptionYears", 4)]) == 2
#guard treat (mkQ [("amount", 400000), ("issueDate", "2015-01-01"), ("originalMaturityYears", 5)]) == 1
#guard treat (mkQ [("amount", 400000), ("issueDate", "2015-01-01"), ("originalMaturityYears", 7)]) == 0
#guard treat (mkQ [("amount", 400000), ("issueDate", "2015-01-01"), ("originalMaturityYears", 2)]) == 1

-- Half-rate & two-tier interaction check
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (halfCharge 400000).due == 33000
#guard Corporate.cit.citTax { profit := 3000000, exemptIncome := 400000 } == 264000
#guard Corporate.cit.citTax { profit := 1000000, exemptIncome := 1000000 } == 0
#guard Corporate.cit.citTax { profit := 1000000, addBacks := 200000 } == 99000

end CnhkGlobal.Y2026.Req47Qdi14A
