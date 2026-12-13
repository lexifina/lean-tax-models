import UsGlobal.Pit
import Compare.Extra
import TaxKernel.Keys
import UsGlobal.FamilyIds

/-!
# United States: valuation of gifts by rule and the generation-skipping transfer tax (both years)

A line whose `transfers` carry none of `keys` is computed by the 4300 family at each transfer's market value (OWN3: `assessed` set aside), no
GST charge). With them, the gift's statutory value (`assessed`) is computed here and the 4300 family taxes it:
* § 2702 (a) (2) (A), (b): a retained interest in a trust for family members is valued at zero unless it is a
  qualified annuity interest ("annuity": the annuity's present value under § 7520 at the month's rate, term
  certain, is subtracted) or the trust is a personal residence trust (§ 2702 (a) (3) (A) (ii), "residenceTerm": the
  gift is the remainder after the term, discounted at the § 7520 rate; the grantor's contingent reversion is not
  valued, which overstates the gift slightly);
* fair market value of a fractional interest (Treas. Reg. § 25.2512-1): `minorityDiscountBp`, the appraised
  discount for lack of control and marketability; restrictions disregarded by § 2704 (b) are not part of it;
* a transfer for consideration is a gift only of the excess of value over the consideration (§ 2512 (b)): a sale to a
  trust for a note at full value is no gift;
* chapter 13: a direct skip or a transfer to a trust for skip persons (`generationSkipping`) bears the GST tax at
  the maximum estate tax rate (40 %, § 2641) times the inclusion ratio, one minus the GST exemption allocated over the
  value (§ 2642), the exemption being $13,990,000 in 2025 and $15,000,000 in 2026 (§ 2631 (c); Rev. Proc. 2024-40,
  2025-32). The GST tax is computed only when `gstExemptionAllocated` is given.
-/

namespace UsGlobal.TransferX
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def keys : List String :=
  ["retainedInterest", "annuityAmount", "termYears", "section7520RateBp", "minorityDiscountBp", "consideration",
   "gstExemptionAllocated", "generationSkipping"]

def rawTransfers (g : CanonGlobal) : List Json :=
  match g.raw.getObjVal? TaxKernel.K.«transfers».name with
  | .ok (.arr a) => a.toList
  | _ => []

def ji (j : Json) (k : String) (d : Int := 0) : Int := Compare.Extra.gi j k d

/-- The statutory value of one transfer. -/
def xValue (t : Transfer) (j : Json) : Int :=
  let v := t.value -- OWN3 2026-11-29: 26 U.S.C. § 2512 (a) / § 2031 (a): the value at the date of the gift / at death
  let r := ji j "section7520RateBp"
  let n := (ji j "termYears").toNat
  let ri := Compare.Extra.gs j "retainedInterest"
  let v1 :=
    if ri == "annuity" then pos (v - pos (ji j "annuityAmount") * Compare.Extra.annuityFactor r n / 1000000)
    else if ri == "residenceTerm" then v * Compare.Extra.discountFactor r n / 1000000
    else v
  let v2 := v1 * (10000 - min 10000 (pos (ji j "minorityDiscountBp"))) / 10000
  pos (v2 - pos (ji j "consideration"))

/-- OWN3 2026-11-29. 26 U.S.C. § 2031 (a) (govinfo.gov, USCODE-2023 title 26): «the value at the time of his death of all
property, real or personal, tangible or intangible, wherever situated»; § 2512 (a): «If the gift is made in property, the value
thereof at the date of the gift shall be considered the amount of the gift.» The federal 4300 family therefore values a
transfer at its market value (`value`), never at a supplied `assessed` value (a property-tax or other assessment). The § 2032A
special-use value (an election for qualified farm or business real property) is not modelled. Both year keys use this. -/
def valued (g : CanonGlobal) : CanonGlobal :=
  let raws := rawTransfers g
  { g with transfers := g.transfers.zipIdx.map fun (t, i) =>
      let j := raws.getD i Json.null
      if Compare.Extra.hasAny j keys then { t with assessed := xValue t j } else { t with assessed := -1 } }

def gstExemption (year : Nat) : Int := if year ≥ 2026 then 15000000 else 13990000

def gstCharges (g : CanonGlobal) : List Charge :=
  (g.transfers.zip (rawTransfers g)).zipIdx.filterMap fun ((t, j), i) =>
    if (j.getObjVal? TaxKernel.K.«gstExemptionAllocated».name).toOption.isNone then none else
    if !(t.relation == .grandchild || Compare.Extra.gb j "generationSkipping") then none else
    let base := xValue t j
    let alloc := min (pos (ji j "gstExemptionAllocated")) (gstExemption g.year)
    let inc := if base == 0 then 0 else pos (base - alloc)
    some (charge .estate "Generation-skipping transfer tax" base id (fun _ => 40 * inc / 100)
      (event := s!"transfer {i + 1}")
      (statute := "26 U.S.C. §§ 2601, 2611, 2631 (c) ($13,990,000 2025, $15,000,000 2026), 2641, 2642"))

def wrapEstate (f : Family) : Family :=
  if f.id != some UsGlobal.FamilyIds.federalEstate then f else
  { f with run := fun a g x => f.run a (valued g) x ++ gstCharges g }

end UsGlobal.TransferX
