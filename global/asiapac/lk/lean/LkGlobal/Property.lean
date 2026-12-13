import LkGlobal.Place
import LkGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Sri Lanka 2025-2026: stamp duty on transfer of immovable property (4400, Western Province); recurrent rates not modelled (4100)

Sub-national level and place: Provincial Council — Western Province (districts of Colombo, Gampaha and Kalutara; reference
province when no province is stated; other provinces emit no charge and an `unsupported` line).

Official primary sources (held in `global/owners/LK/sources/`):
1. Inland Revenue Department, "Stamp Duty (SD)", `https://www.ird.gov.lk/en/Type%20of%20Taxes/SitePages/StampDuty.aspx?menuid=1209`
   (last updated 15-07-2026; `ird_stamp_duty_1209.html`, sha256 `e9ad10a869037f8db70075d9b612f40663ece887037a2ca640471b89857ed565`),
   and Provincial Councils (Transfer of Stamp Duty) Act, No. 13 of 2011 (`pc_transfer_stamp_duty_act_13_2011.pdf`, sha256
   `6c841502fd62e1e73488daffaf93b95ce3e43465434588c462a5300094fae7bc`) as amended by Act No. 6 of 2022 (`pc_transfer_stamp_duty_amd_act_06_2022.pdf`,
   sha256 `5f78dbbcdb91fb702fd8e27684da0dd88355a2c34d05a7aa8e810b3eed0c0af1`): stamp duty on conveyances and transfers of
   immovable property is devolved to the Provincial Councils under the Thirteenth Amendment to the Constitution; central
   Stamp Duty (Special Provisions) Act No. 12 of 2006 applies only to ten specified non-conveyance instruments.
2. Financial Statute of the Western Province No. 06 of 1990 (`http://www.revenuedept.wp.gov.lk/en/wp-content/uploads/2016/11/Financilastatute06of1990.pdf`,
   `wp_financial_statute_06_1990.pdf`, sha256 `28eb515117fac7d327c8dff92332a4c56c4800a42f8bc34016cdf6ca22e93869`):
   * **s. 37 (a)**: "There shall be charged on— (a) every instrument relating to a transfer of immovable property situated in
     the Western Province ... a stamp duty at the prescribed rate."
   * **s. 39**: exempts "(2) conveyance or transfer of any immovable property or motor vehicle by the Government or by a person
     for or on behalf of the Government; (3) instrument executed by, or on behalf of, or in favour of, the Government in cases
     where, but for this exemption, the Government would be liable to pay the duty chargeable in respect of such instrument;
     (4) instrument executed by or on behalf of, or in favour of, the Government of any country, being a country, in respect of
     which an Order under Section 76(2) is in force".
   * **s. 48 (1)-(2)** and **s. 75 ("value")**: stamp duty is calculated on "the value of the property conveyed" without
     deduction for mortgages or encumbrances; "'value' with reference— (a) to any property (other than immovable property which
     is gifted) and to any date, means the price which in the opinion of the Assessor, that property would have fetched in the
     open market on that date".
   * **s. 51 (a)**: "Except where there is an agreement to the contrary stamp duty shall be payable: (a) in the case of an
     instrument of transfer by the grantee".
   * **s. 77 (1) (a)**: empowers the Minister to make regulations prescribing rates.
3. Gazette Extraordinary of the Democratic Socialist Republic of Sri Lanka No. 637/8 of November 20, 1990 (`http://www.revenuedept.wp.gov.lk/en/wp-content/uploads/2016/05/637-8-1990.11.20-2.pdf`,
   `wp_gazette_637_8_19901120.pdf`, sha256 `a0c5d7b6c30d13ab552ba656d4fce43658a51f0d6d9b9f796365d733ebb45179`), Regulation
   under s. 77 (1) (a) read with s. 37 (in operation from 1 January 1991; confirmed as the schedule in force by Department of
   Revenue — Western Province, "Stamp Duty", `http://www.revenuedept.wp.gov.lk/en/?page_id=18045`, `wp_stamp_duty_page_18045.html`,
   sha256 `9e39531000f14544752b77949c851ae2d6cf0a3c41e76b9bba04859d9c998b72`; unamended by Western Provincial Finance
   Amendment Statutes up to No. 01 of 2016, `wp_financial_amd_01_2016_1986_30E.pdf`, sha256
   `77dc9bece34b11d297811da7b5e24cb758eab2a8ad64ef9002c0af0b827c95ea`; in force throughout 2025 and 2026), **Schedule Item 3 (a)**:
   * "Transfer or conveyance of any immovable property, otherwise than by way of gift, not including a transfer or conveyance
     of such property, without consideration by an executor or administrator of an estate of a deceased to a person
     beneficially entitled to such property or to a trustee appointed under the will of the deceased, or by a trustee to a
     beneficiary or by an order of court in matrimonial proceedings—
     (i) for every Rs. 100 [or part thereof] of the value not exceeding Rs. 100,000: Rs. 3.00;
     (ii) for every Rs. 100 or part thereof of the value in excess of Rs. 100,000: Rs. 4.00."
4. Land (Restrictions on Alienation) Act, No. 38 of 2014 (`rgd_land_alienation_2014_38E.pdf`, sha256 `9a5a4f54a96ed52df61519cf91245a2081a2ab158ce8a670c32386f8ae3f367b`)
   as amended by Act No. 3 of 2017 (`rgd_land_alienation_2017_3E.pdf`, sha256 `b8574529466de7c273205519f2b3a9123ef381593a1b425a19f42c7bc179e5bc`)
   and Act No. 21 of 2018 (`rgd_land_alienation_2018_21E.pdf`, sha256 `00d6274e0c87d6e5512b4262aa27386f0c187527b91d0ec993f4e938f414aff6`):
   no stamp-duty surcharge on non-resident or foreign purchasers (outright freehold land transfers to non-citizens are
   restricted under s. 2 (1) subject to s. 3 (1) exemptions including condominium parcels under s. 3 (1) (b)).
-/

namespace LkGlobal.Property
open TaxKernel TaxKernel.Global

def isImmovableKind (k : AssetKind) : Bool :=
  [.home, .realEstate, .land].contains k

def isWesternProvince (r : String) : Bool := LkGlobal.LkPlace.ofText r == .westernProvince

def transferBase (p : Purchase) : Int :=
  if 0 ≤ p.assessed then max p.price p.assessed else p.price

/-- Gazette Extraordinary No. 637/8 of 20.11.1990 Schedule Item 3 (a):
Rs. 3.00 for every Rs. 100 or part thereof up to Rs. 100,000 (Rs. 3,000 at Rs. 100,000),
and Rs. 4.00 for every Rs. 100 or part thereof of the value in excess of Rs. 100,000. -/
def wpTransferDuty (b : Int) : Int :=
  if b ≤ 0 then 0 else
  let u := (b + 99) / 100
  if u ≤ 1000 then 3 * u else 3000 + 4 * (u - 1000)

def wpTransferApplies (g : CanonGlobal) (p : Purchase) (i : Nat) : Bool :=
  let j := (TaxKernel.K.«purchases».arr g.raw).getD i Lean.Json.null
  isImmovableKind p.kind &&
    (LkGlobal.LkPlace.ofText p.region == .unstated || isWesternProvince p.region) &&
    0 ≤ transferBase p &&
    !TaxKernel.K.«lkGovernmentTransferExempt».bool j && !TaxKernel.K.«lkGovernmentTransferExempt».bool g.raw &&
    !TaxKernel.K.«lkFiduciaryOrMatrimonialTransferExempt».bool j && !TaxKernel.K.«lkFiduciaryOrMatrimonialTransferExempt».bool g.raw

def wpTransferStatute : String :=
  "Financial Statute of the Western Province No. 06 of 1990 ss. 37 (a), 39, 48 (1), 51 (a), 75, 77 (1) (a); Gazette Extraordinary No. 637/8 of 20.11.1990 Schedule Item 3 (a) (3 % up to Rs. 100,000, 4 % above, per Rs. 100 or part thereof)"

def wpTransferCharges (g : CanonGlobal) : List Charge :=
  (g.purchases.zipIdx.filter fun (p, i) => wpTransferApplies g p i).map fun (p, i) =>
    charge .transactions "Stamp duty on transfer of immovable property (Western Province)" p.price
      (fun _ => transferBase p) wpTransferDuty
      (event := s!"purchase {i + 1}") (level := .state)
      (statute := wpTransferStatute)

def families : List Family :=
  [{ name := "4400 Stamp duty on transfer of immovable property (Western Province)", covers := [.transactions],
     run := fun _ g _ => wpTransferCharges g }]

def absent : List Absent :=
  []

def notes : List String :=
  ["LK 4400 Stamp duty on transfer of immovable property (Western Province): Financial Statute of the Western Province No. 06 of 1990 ss. 37 (a), 48 (1), 51 (a), 77 (1) (a) and Gazette Extraordinary No. 637/8 of 20.11.1990 Schedule Item 3 (a) (in force 2025 and 2026)"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.assets.any (·.kind.isRealEstate) then
     ["4100 Local authority assessment rates on immovable property: municipal, urban and Pradeshiya Sabha rates not modelled"]
   else [])
  ++ (if g.purchases.any (fun p => isImmovableKind p.kind && LkGlobal.LkPlace.ofText p.region != .unstated && !isWesternProvince p.region) then
        ["4400 Stamp duty on transfer of immovable property outside Western Province: provincial statute not modelled"]
      else [])
  ++ (if g.purchases.any (fun p => isImmovableKind p.kind && LkGlobal.LkPlace.ofText p.region == .unstated) then
        ["4400 Western Province taken as the reference province when no province is stated; other provincial stamp duty statutes not modelled; Assessor open-market valuation (ss. 48, 75) approximated by max(price, assessed); s. 39 Government exemptions, Gazette 637/8 Item 3 (a) executor/trustee/matrimonial exclusions, Item 1 exchanges, s. 50 lot-splitting and Land (Restrictions on Alienation) Act No. 38 of 2014 ss. 2-3 non-citizen freehold land restrictions not tested unless supplied"]
      else if g.purchases.any (fun p => isImmovableKind p.kind && isWesternProvince p.region) then
        ["4400 Western Province stamp duty: Assessor open-market valuation (ss. 48, 75) approximated by max(price, assessed); s. 39 Government exemptions, Gazette 637/8 Item 3 (a) executor/trustee/matrimonial exclusions, Item 1 exchanges, s. 50 lot-splitting and Land (Restrictions on Alienation) Act No. 38 of 2014 ss. 2-3 non-citizen freehold land restrictions not tested unless supplied"]
      else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard absent.length == 0
#guard wpTransferDuty 0 == 0
#guard wpTransferDuty 1 == 3
#guard wpTransferDuty 100 == 3
#guard wpTransferDuty 101 == 6
#guard wpTransferDuty 100000 == 3000
#guard wpTransferDuty 100001 == 3004
#guard wpTransferDuty 1144046 == 44764
#guard wpTransferDuty 893998 == 34760

end LkGlobal.Property
