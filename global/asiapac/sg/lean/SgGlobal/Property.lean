import SgGlobal.Pit
import TaxKernel.Keys
import TaxKernel.WellFormed
import SgGlobal.FamilyIds

/-!
# Singapore 2025-2026: recurrent property tax and buyer stamp duty (4100, 4400)

The existing model cites Property Tax Act 1960 s. 9 (1). Singapore Statutes Online returned HTTP 403 for the Act page; the statutory text remains unread. The rate and rebate schedules below are from the official IRAS pages: Property Tax Rates (https://www.iras.gov.sg/taxes/property-tax/property-owners/property-tax-rates) and Property Tax Reliefs (https://www.iras.gov.sg/taxes/property-tax/property-owners/property-tax-reliefs).

Owner-occupied residential annual-value rates are 0% on the first S$12,000; 4% on the next S$28,000; then 6%, 10%, 14%, 20%, 26%, and 32% across the published bands. Non-owner residential rates are 12% on the first S$30,000; 20% on the next S$15,000; 28% on the next S$15,000; then 36%. IRAS owner-occupied rebates are 2025: HDB 20%, private 15% capped at S$1,000; 2026: HDB 15%, private 10% capped at S$500. Non-residential property remains 10% of annual value. Residential profiles are supplied in raw asset field `sgPropertyTaxProfile` as `ownerOccupiedHdb`, `ownerOccupiedPrivate`, or `nonOwnerResidential`.

Stamp Duties Act 1929 First Schedule art. 3(a)(iv), S 68/2023 effective 15 Feb 2023,
"for the amount of the consideration": BSD residential 1% first S$180,000, 2% next
S$180,000, 3% next S$640,000, 4% next S$500,000, 5% next S$1.5m, 6% above S$3m.
First Schedule art. 3(bi)(iii), (xviii), S 243/2023 effective 27 Apr 2023:
"Singapore citizen owning one property" 20%; "foreigner" 60%. The existing
`additionalHome` and `nonResident` inputs approximate only these two profiles;
other buyer classes, joint buyers and remissions are not represented here.
Official Gazette S 68/2023:
https://assets.egazette.gov.sg/2023/Legislative%20Supplements/Subsidiary%20Legislation%20Supplement/068.pdf
SHA-256 5034769cef6eb354ac5f3821c82a8c20697782681546d20ebdd8f22bee52d018;
S 243/2023:
https://assets.egazette.gov.sg/2023/Legislative%20Supplements/Subsidiary%20Legislation%20Supplement/243.pdf
SHA-256 d840630175ec9de8d6790837dc10aeb01c2eb56d628c78a23568ae7386e8b664.
Both notifications precede the 2025 and 2026 model keys; conditions and the
open valuation question are detailed in owners/SG/TRANSFER_REVIEW.md.
-/

namespace SgGlobal.Property
open TaxKernel TaxKernel.Global

def prop0 : PropertyTax :=
  { name := "Property tax (non-residential 10 %)", sched := Schedule.flat 1000, onAnnualValue := true, ratioNum := 1, ratioDen := 1, exempt := 0, kinds := [.realEstate] }

-- provenance: property (well-formedness of the parameter record)
theorem prop0_valid : TaxKernel.Global.PropertyTax.wf prop0 = true := by decide

def ownerOccupiedRates : Schedule :=
  Schedule.ofList [(0, 0), (12000, 400), (40000, 600), (50000, 1000), (75000, 1400), (85000, 2000), (100000, 2600), (140000, 3200)]

-- provenance: property (well-formedness of the parameter record)
theorem ownerOccupiedRates_valid : TaxKernel.Schedule.wf ownerOccupiedRates = true := by decide

def nonOwnerResidentialRates : Schedule :=
  Schedule.ofList [(0, 1200), (30000, 2000), (45000, 2800), (60000, 3600)]

-- provenance: property (well-formedness of the parameter record)
theorem nonOwnerResidentialRates_valid : TaxKernel.Schedule.wf nonOwnerResidentialRates = true := by decide

def residentialPropertyTax (s : Schedule) : PropertyTax :=
  { name := "Residential property tax", sched := s, onAnnualValue := true, kinds := [.home] }

def rawAssets (g : CanonGlobal) : List Lean.Json :=
  match g.raw.getObjVal? TaxKernel.K.«assets».name with
  | .ok (.arr xs) => xs.toList
  | _ => []

def residentialProfile (j : Lean.Json) : String :=
  match j.getObjVal? TaxKernel.K.«sgPropertyTaxProfile».name with
  | .ok (.str s) => s
  | _ => ""

def residentialSchedule? (profile : String) : Option Schedule :=
  if profile == "ownerOccupiedHdb" || profile == "ownerOccupiedPrivate" then some ownerOccupiedRates
  else if profile == "nonOwnerResidential" then some nonOwnerResidentialRates
  else none

def rebateBp (year : Nat) (profile : String) : Int :=
  if profile == "ownerOccupiedHdb" then
    if year == 2025 then 2000 else if year == 2026 then 1500 else 0
  else if profile == "ownerOccupiedPrivate" then
    if year == 2025 then 1500 else if year == 2026 then 1000 else 0
  else 0

def rebateCap (year : Nat) (profile : String) : Int :=
  if profile == "ownerOccupiedPrivate" && year == 2025 then 1000
  else if profile == "ownerOccupiedPrivate" && year == 2026 then 500
  else -1

def rebateCredit (year : Nat) (profile : String) (gross : Int) : Int :=
  let amount := divR .down (max 0 gross * rebateBp year profile) 10000
  let cap := rebateCap year profile
  if cap < 0 then amount else min cap amount

def residentialCharge (year : Nat) (a : Asset) (raw : Lean.Json) (idx : Nat) : List Charge :=
  if year != 2025 && year != 2026 then [] else
  match residentialSchedule? (residentialProfile raw) with
  | none => []
  | some rates =>
    if 0 ≤ a.annualValue then
      let gross := (residentialPropertyTax rates).amount a
      let credit := rebateCredit year (residentialProfile raw) gross
      [charge .propertyRecurrent "Residential property tax" (max 0 a.annualValue) (fun x => max 0 x)
        (fun _ => gross) credit (event := s!"asset {idx + 1}") (level := .central)
        (statute := "Property Tax Act 1960 s. 9 (1) (text unread after SSO HTTP 403); IRAS Property Tax Rates and Property Tax Reliefs")]
    else []

def residentialCharges (g : CanonGlobal) : List Charge :=
  ((g.assets.zip (rawAssets g)).zipIdx).flatMap fun ((a, raw), idx) =>
    if a.kind == .home then residentialCharge g.year a raw idx else []

def fam0 : Family :=
  { name := "4100 recurrent taxes on immovable property", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      prop0.charges g.assets "Property Tax Act 1960 s. 9 (1)" (level := .central) ++ residentialCharges g }

def bsd : TransferDuty :=
  { name := "Buyer's stamp duty + ABSD (residential)", sched := Schedule.ofList [(0, 100), (180000, 200), (360000, 300), (1000000, 400), (1500000, 500), (3000000, 600)],
    additionalBp := 2000, nonResidentBp := 6000, kinds := [.home] }

-- provenance: property (well-formedness of the parameter record)
theorem bsd_valid : TaxKernel.Global.TransferDuty.wf bsd = true := by decide
def bsdF : Family :=
  { name := "4400 buyer's stamp duty", id := some SgGlobal.FamilyIds.fam4400BuyerSStampDuty, covers := [.transactions],
    run := fun _ g _ =>
      let ps := g.purchases.map fun p => if p.nonResident then { p with additionalHome := false } else p
      bsd.charges ps "Stamp Duties Act 1929 First Schedule art. 3(a)(iv), 3(bi)(iii), (xviii)" }

def families : List Family := [fam0, bsdF]

def absent : List Absent :=
  []

def notes : List String := []

def hasUnmodeledResidential (g : CanonGlobal) : Bool :=
  let raws := rawAssets g
  (g.assets.zipIdx).any fun (a, idx) =>
    if a.kind != .home then false
    else
      let known := match (raws.drop idx).head? with
        | some raw => (residentialSchedule? (residentialProfile raw)).isSome
        | none => false
      (yearSupported g.year && known && decide (0 ≤ a.annualValue)) == false
where
  yearSupported (year : Nat) : Bool := year == 2025 || year == 2026

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if hasUnmodeledResidential g then ["residential property tax needs a 2025/2026 annual value and a recognized sgPropertyTaxProfile"] else [])
  ++ (if g.purchases.any (fun p => p.kind != .home) then ["BSD on non-residential property and stamp duty on shares (0.2 %) not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard prop0.amount { kind := .realEstate, value := 0, annualValue := 100000 } == 10000
#guard bsd.amount { kind := .home, price := 1000000 } == 1800 + 3600 + 19200
#guard (residentialPropertyTax ownerOccupiedRates).amount { kind := .home, value := 100000, annualValue := 100000 } == 8620
#guard (residentialPropertyTax nonOwnerResidentialRates).amount { kind := .home, value := 100000, annualValue := 100000 } == 25200
#guard rebateCredit 2025 "ownerOccupiedPrivate" 8620 == 1000
#guard rebateCredit 2026 "ownerOccupiedHdb" 8620 == 1293

end SgGlobal.Property
