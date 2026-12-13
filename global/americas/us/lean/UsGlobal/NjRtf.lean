import UsGlobal.Place
import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# New Jersey deed realty transfer fee, 2025 and 2026

Primary rule: N.J.A.C. 18:16-4.2(a),(b),(e), adopted August 1, 2006,
38 N.J.R. 3658(b), September 5, 2006:
https://www.nj.gov/treasury/taxation/pdf/lpt/regs/reg1816.pdf
SHA256 87043be927773ef115debe66c2c36878af0d386fb91f6aa44ec43fa9ce25c726.
The Division's current schedule, updated November 13, 2026, reproduces all
these base-fee figures and separately describes the 2025 supplemental fee:
https://www.nj.gov/treasury/taxation/realty.shtml
SHA256 686000d1c288819dd0f501cc7aa5b80a68d992798985b52141078487b1703947.

Scope: New Jersey state/county combined RTF, paid by the grantor. Each input
purchase event is a deed transaction with the grantor as the taxable party.
Input flag usNjRtfEligibilityEstablished confirms complete taxable deed
consideration (including assumed debt), no full exemption, and the selected
category's requirements. Partial eligibility (one/two-family owner occupancy,
qualifying owners or qualifying low/moderate-income housing, affidavit and
recording requirements: 18:16-1.1, 2.5, 5.2 and 5.12) is supplied, not determined here.
New-construction deed designation is supplied (18:16-2.5(c), 4.9);
an affidavit is not required solely because the property is new construction. No separate graduated
percent fee, non-deed controlling-interest tax, recording fee or valuation
calculation. The unchanged base schedule applies in both 2025 and 2026.
-/
namespace UsGlobal.NjRtf
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def facts (g : CanonGlobal) (i : Nat) : Json :=
  (TaxKernel.K.«purchases».arr g.raw).getD i Json.null

def eligible (g : CanonGlobal) (p : Purchase) (i : Nat) : Bool :=
  let j := facts g i
  let cat := TaxKernel.K.«usNjRtfCategory».str j
  (g.year == 2025 || g.year == 2026) && UsGlobal.UsPlace.ofText p.region == UsGlobal.UsPlace.«NJ» &&
    p.kind.isRealEstate && p.price >= 100 &&
    TaxKernel.K.«usNjRtfEligibilityEstablished».bool j &&
    (["ordinary", "partial", "newConstruction"].contains cat)

/-- 18:16-4.2(e): "any fractional part of the $500.00 amount is rounded up
to the nearest $500.00 increment". Dollar inputs; cents retained to the end. -/
def portion (price lo hi cents : Int) : Int :=
  ((pos (min price hi - lo) + 499) / 500) * cents

def centsDue (price : Int) (isPartial : Bool) : Int :=
  if isPartial then
    if price <= 350000 then
      -- (b), consideration <=$350,000: "$.50/$500.00 ... not in excess of $150,000";
      -- "$1.25/$500.00 ... in excess of $150,000 ... not in excess of $350,000".
      portion price 0 150000 50 + portion price 150000 350000 125
    else
      -- (b), total >$350,000: "$1.40/$500.00" through $150,000;
      -- "$2.15/$500.00" to $550,000; "$2.65/$500.00" to $850,000;
      -- "$3.15/$500.00" to $1,000,000; "$3.40/$500.00" above $1,000,000.
      portion price 0 150000 140 + portion price 150000 550000 215 +
      portion price 550000 850000 265 + portion price 850000 1000000 315 +
      portion price 1000000 price 340
  else if price <= 350000 then
    -- (a), standard/new construction, total <=$350,000:
    -- "$2.00/$500.00" through $150,000; "$3.35/$500.00" to $200,000;
    -- "$3.90/$500.00" to $350,000.
    portion price 0 150000 200 + portion price 150000 200000 335 +
    portion price 200000 350000 390
  else
    -- (a), standard/new construction, total >$350,000:
    -- "$2.90/$500.00" through $150,000; "$4.25/$500.00" to $200,000;
    -- "$4.80/$500.00" to $550,000; "$5.30/$500.00" to $850,000;
    -- "$5.80/$500.00" to $1,000,000; "$6.05/$500.00" above $1,000,000.
    portion price 0 150000 290 + portion price 150000 200000 425 +
    portion price 200000 550000 480 + portion price 550000 850000 530 +
    portion price 850000 1000000 580 + portion price 1000000 price 605

def fee : Family :=
  { name := "4400 New Jersey deed realty transfer fee", covers := [.transactions],
    run := fun _ g _ =>
      (g.purchases.zipIdx.filter fun (p,i) => eligible g p i).map fun (p,i) =>
        charge .transactions "New Jersey Realty Transfer Fee" p.price id
          (fun price => divR .down (centsDue price (TaxKernel.K.«usNjRtfCategory».str (facts g i) == "partial")) 100)
          (event := s!"purchase {i+1}") (level := .state)
          (statute := "N.J.A.C. 18:16-4.2(a),(b),(e); N.J.S.A. 46:15-7,7.1; New Jersey state/county combined grantor RTF; partial category eligibility supplied (18:16-1.1, 2.5, 5.2, 5.12); 2025/2026 base schedule confirmed by NJ Treasury 2026-11-13") }

/-- P.L. 2025, c. 69 (in force 10 July 2025; N.J. Division of Taxation notices read 3 Dec 2026): the former grantee 1 %
fee becomes a Graduated Percent Fee on the grantor, "a straight application of a percentage of total consideration":
1 % above $1,000,000 to $2,000,000, 2 % to $2,500,000, 2.5 % to $3,000,000, 3 % to $3,500,000, 3.5 % above, on Class 2,
3A, 4A and 4C property (not vacant land), in addition to the realty transfer fee. Deeds recorded from 10 July 2025. -/
def gpfRateBp (price : Int) : Int :=
  if price > 3500000 then 350 else if price > 3000000 then 300 else if price > 2500000 then 250
  else if price > 2000000 then 200 else if price > 1000000 then 100 else 0

def gpfApplies (g : CanonGlobal) (p : Purchase) (i : Nat) : Bool :=
  let j := facts g i
  let d := TaxKernel.K.«date».str j
  eligible g p i && p.kind != .land && TaxKernel.K.«usNjRtfCategory».str j != "partial" &&
    (g.year == 2026 || (g.year == 2025 && d.length >= 10 && d >= "2025-07-10")) && gpfRateBp p.price > 0

def gpf : Family :=
  { name := "4400 New Jersey graduated percent fee (P.L. 2025, c. 69)", covers := [.transactions],
    run := fun _ g _ =>
      (g.purchases.zipIdx.filter fun (p,i) => gpfApplies g p i).map fun (p,i) =>
        charge .transactions "New Jersey Graduated Percent Fee" p.price id
          (fun price => divR .down (price * gpfRateBp price) 10000)
          (event := s!"purchase {i+1}") (level := .state)
          (statute := "P.L. 2025, c. 69 (N.J.S.A. 46:15-7.2 as amended), from 10 July 2025: grantor fee of 1 / 2 / 2.5 / 3 / 3.5 % of the total consideration above $1,000,000, $2,000,000, $2,500,000, $3,000,000, $3,500,000; Class 2, 3A, 4A, 4C") }

def families : List Family := [fee, gpf]

/-- A specifically established New Jersey deed is outside the Los Angeles levy.
Every pre-existing event without the explicit eligibility flag is unchanged. -/
def wrapLa (fs : List Family) : List Family := fs.map fun f =>
  { f with run := fun args g pit =>
      let keep := g.purchases.zipIdx.filter fun (p,i) => !eligible g p i
      if keep.length == g.purchases.length then f.run args g pit
      else f.run args { g with purchases := keep.map (·.1) } pit }

def unsupported (g : CanonGlobal) : List String :=
  when (g.purchases.zipIdx.any fun (p,i) => eligible g p i)
    "New Jersey RTF: grantor deed consideration and category eligibility are supplied facts; the graduated percent fee is charged from 10 July 2025 on non-partial categories; non-deed transfers and recording fees are not included"

end UsGlobal.NjRtf
