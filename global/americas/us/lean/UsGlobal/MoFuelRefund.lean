import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Missouri highway motor fuel refund, fiscal years ending 2025 and 2026
Official texts fetched/read 2026-11-26.

RSMo142.822(1)-(3),(6), effective2021-08-28:
https://revisor.mo.gov/main/OneSection.aspx?section=142.822
SHA256754d5d791e6f32f20c45fceb1f41977b39b9738b10048b2f37597b0554e68e0a.
"motor vehicles on highways", "tax has been paid and no refund has been
previously issued"; "on a fiscal year basis"; "shall not be transferred or
assigned"; "on or after July first, but not later than September thirtieth,
following the fiscal year" = claim months7..9, days valid for each month.
"gross weight ... twenty-six thousand pounds or less" = upper limit26000lb.
Written verification, required invoice/vehicle/transaction facts and retained
supporting records are established by flags; no personal data is required here.

RSMo142.803(3), effective2021-08-28:
https://revisor.mo.gov/main/OneSection.aspx?section=142.803
SHA2567a9cfb06db5d8ec154ccb1146eddfe00eb0e19bbd651652da6ec3e8aaf79721e.
"from July 1, 2024, to June 30, 2025, ten cents per gallon" =100/1000USD,
fiscal year ending2025; "on and after July 1, 2025, twelve and a half cents
per gallon" =125/1000USD, fiscal year ending2026. These fixed dated amounts
are read separately; there is no indexed-rate carry-forward.

RSMo301.010(20), effective2025-08-28 and prior effective2023-01-02 texts:
https://revisor.mo.gov/main/OneSection.aspx?section=301.010
SHA25694d0152e7bb764fed33c7ee18006228ecbeab1ed6a6ec88444c2abae4b0d1a4b.
Prior version https://revisor.mo.gov/main/OneSection.aspx?section=301.010&bid=51525
SHA256d67d9f11c4694d66c8f17a8fbf380e28bdcb6371bdb36538c7e17856fad409d4.
The quoted definition is identical across the2025-08-28 boundary and in2026.
"Gross weight", "weight of vehicle and/or vehicle combination without load,
plus the weight of any load thereon". Established statutory gross weight is
supplied; curb weight or registration class is not substituted.

Conditions: Missouri, gasoline/diesel, positive gross weight<=26000lb,
valid July1..September30 claim date, matching claim/fiscal/model year2025/2026
and nonnegative whole gallons are modelled. Highway use, paid qualifying tax,
no previous refund, original claimant, verified claim/receipts/retained records,
gross-weight basis are input flags. RSMo142.822(5) says “If an exemption and
refund is not issued within forty-five days of an accurate and complete filing
... the director shall pay interest”; interest is separate from principal and
is not computed. The supplied
quantity is wholly from the fiscal year ending on June30 of the named year.
Mixed periods, fractional-gallon claim rounding, other products, interest and
administrative investigation are not modelled. Negative excise records the
gross refund, separately from gross taxes; existing charges are preserved.
Final integer-dollar truncation occurs after summing eligible gallons.
-/
namespace UsGlobal.MoFuelRefund
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def eligible (year : Nat) (j : Json) : Bool :=
  let month := TaxKernel.K.«usMoRefundClaimMonth».int j
  let day := TaxKernel.K.«usMoRefundClaimDay».int j
  let weight := TaxKernel.K.«usMoRefundVehicleGrossWeightPounds».int j
  TaxKernel.K.«region».str j == "MO" &&
  (["gasoline", "diesel"].contains (TaxKernel.K.«usMoRefundFuelCategory».str j)) &&
  TaxKernel.K.«usMoRefundClaimYear».int j == Int.ofNat year &&
  TaxKernel.K.«usMoRefundFiscalYearEnding».int j == Int.ofNat year &&
  month >= 7 && month <= 9 && day >= 1 && day <= (if month == 9 then 30 else 31) &&
  weight > 0 && weight <= 26000 && TaxKernel.K.«usMoRefundGallons».int j >= 0 &&
  TaxKernel.K.«usMoRefundHighwayUse».bool j && TaxKernel.K.«usMoRefundTaxPaid».bool j &&
  TaxKernel.K.«usMoRefundNoPriorRefund».bool j && TaxKernel.K.«usMoRefundVerifiedClaimAndReceipts».bool j &&
  TaxKernel.K.«usMoRefundOriginalClaimant».bool j && TaxKernel.K.«usMoRefundGrossWeightEstablished».bool j

def refund : Family :=
  { name := "5121 Missouri highway motor fuel refund", covers := [.excise],
    run := fun _ g _ =>
      if !(g.year == 2025 || g.year == 2026) then [] else
      let lines := (TaxKernel.K.«consumption».arr g.raw).toList.filter (eligible g.year)
      if lines.isEmpty then [] else
      let gallons := (lines.map fun j => TaxKernel.K.«usMoRefundGallons».int j).foldl (· + ·) 0
      let mills : Int := if g.year == 2025 then 100 else 125
      [charge .excise "Missouri highway motor fuel refund" gallons id
        (fun value => -(divR .down (value * mills) 1000))
        (event := "eligible fiscal year highway fuel") (level := .state)
        (statute := "RSMo142.803(3),142.822(1)-(3),(6),301.010(20); paid highway motor fuel, original timely verified claimant, gross weight<=26000lb; FYending2025 ten cents/gallon, FYending2026 twelve and a half cents/gallon; gross refund before interest")] }

def families : List Family := [refund]
end UsGlobal.MoFuelRefund
