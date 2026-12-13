import IeGlobal.Place
import IeGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# IE 2025: Property family not reached (grade C)

* 4400 Real-estate transfer and stamp duties (Stamp Duties Consolidation Act 1999 Sch. 1 (1 % / 2 % / 6 %)): tried not read in the P5 pass; would unlock: the act's 2025 rate articles (and the reference region's rate where regional)
* 4100 Recurrent property tax (Finance (Local Property Tax) Act 2012): tried not read in the P5 pass; would unlock: the act and the reference municipality's 2025 rate (registry choice)


## 4400 Stamp duty on conveyances (residential property) (pass 6)
Source: Revenue, Notes for Guidance, Stamp Duties Consolidation Act 1999 (2025 edition), Schedules & Appendices, head of charge "CONVEYANCE or TRANSFER on sale" (`ie/law/sdca_nfg2025_schedules.txt`; the revised Act is not on revisedacts.lawreform.ie).
* residential property: 1 % where the consideration does not exceed EUR 1 million, 2 % on the excess up to EUR 1,5 million, 6 % on the excess above EUR 1,5 million
* 3 or more units in an apartment block: 1 % to EUR 1 million, 2 % on the balance; relevant residential units of s. 31E (10 or more houses in 12 months): 15 %
* non-residential property: 7,5 %
* grade B: Revenue's official guide; the Act's Schedule 1 text itself is not on disk


## 4400 Stamp duty on conveyances (non-residential property) (pass 6)
Source: Revenue, Notes for Guidance, Stamp Duties Consolidation Act 1999 (2025 edition), Schedules & Appendices, head of charge "CONVEYANCE or TRANSFER on sale" (`ie/law/sdca_nfg2025_schedules.txt`; the revised Act is not on revisedacts.lawreform.ie).
* land is taken as non-residential property (7,5 %)
-/

namespace IeGlobal.Property
open TaxKernel TaxKernel.Global

/-- SDCA 1999 Sch. 1, CONVEYANCE or TRANSFER on sale: residential property 1 % to EUR 1 000 000, 2 % to EUR 1 500 000, 6 % above -/
def p6ieSdRes : TransferDuty := { name := "Stamp duty on conveyances (residential property)", sched := Schedule.ofList [(0, 100), (1000000, 200), (1500000, 600)], kinds := [.home, .realEstate] }

-- provenance: property (well-formedness of the parameter record)
theorem p6ieSdRes_valid : TaxKernel.Global.TransferDuty.wf p6ieSdRes = true := by decide

/-- SDCA 1999 Sch. 1, CONVEYANCE or TRANSFER on sale: non-residential property 7,5 % -/
def p6ieSdNonRes : TransferDuty := { name := "Stamp duty on conveyances (non-residential property)", sched := Schedule.flat 750, kinds := [.land] }

-- provenance: property (well-formedness of the parameter record)
theorem p6ieSdNonRes_valid : TaxKernel.Global.TransferDuty.wf p6ieSdNonRes = true := by decide

/-- SDCA 1999 s. 1(1) & Sch. 1, head "CONVEYANCE or TRANSFER on sale of any stocks or marketable securities":
"stock" includes "any share ... in the capital stock or funded debt of any ... company, or society in the State"
(both listed and unlisted shares: https://www.irishstatutebook.ie/eli/1999/act/31/section/1/enacted/en/html).
Rate: "1 per cent of the consideration ... rounded up to the nearest" euro
(https://www.irishstatutebook.ie/eli/1999/act/31/schedule/1/enacted/en/html; Revenue Notes for Guidance SDCA 1999
2025 Schedules & Appendices p. 5, `ie/law/sdca_nfg2025_schedules.pdf` sha256 bb044bb3...; unchanged for 2026,
FA 2025 s. 80(c) https://www.irishstatutebook.ie/eli/2025/act/18/section/80/enacted/en/html).
Applies to both 2025 and 2026 (`Y2026/Model.lean` carries this family forward with `.same`).
Note: the <= EUR 1,000 exemption for paper stock transfer forms (executed on or after 24 Dec 2008) is not
modelled because the canonical `Purchase` input has no instrument-form field. -/
def ot9ShareDuty : TransferDuty :=
  { name := "Stamp duty on stocks or marketable securities", sched := Schedule.flat 100,
    kinds := [.listedShares, .unlistedShares], round := Rule.unitUp }

-- provenance: property (well-formedness of the parameter record)
theorem ot9ShareDuty_valid : TaxKernel.Global.TransferDuty.wf ot9ShareDuty = true := by decide


/-! ## Local property tax, 2025 (standard national basic rates)
Finance (Local Property Tax) Act 2012 s. 17, substituted by Finance (Local Property Tax) (Amendment) Act 2021
s. 24: https://www.irishstatutebook.ie/eli/2021/act/31/section/24/enacted/en/html . Bands 1-2: EUR 90/225;
bands 3-11: midpoint x 0.001029; bands 12-19: EUR 1,050,000 x 0.001029 + excess midpoint x 0.0025;
above EUR 1,750,000: first EUR 1,050,000 x 0.001029 + next EUR 700,000 x 0.0025 + remainder x 0.003.
Valuation date: 1 November 2021 (Revenue historical 2022-2025 guidance). Existing asset.assessed gives that
valuation; value is a flagged fallback. Only home identifies a residential dwelling reliably.
Section 17(8): property of a local authority or approved housing body falls into band 1 (lptSocialHousing=true).
Section 20(1): an authority may vary basic rates by up to 15 % (lptAdjustmentBp; 0 = standard basic rates).
Section 5 (as amended by 2021 Act s. 9): certified long-term infirmity/nursing-home exemption (lptExempt=true
represents a qualifying exemption; occupancy and certification conditions must be satisfied).
No local rate is inferred; remaining exemptions, ownership allocation, deferral and local determinations are unsupported.
-/
def lptUpper : List Int := [200000, 262500, 350000, 437500, 525000, 612500, 700000, 787500, 875000, 962500, 1050000, 1137500, 1225000, 1312500, 1400000, 1487500, 1575000, 1662500, 1750000]
def lptMidpoints : List Int := [0, 0, 306250, 393750, 481250, 568750, 656250, 743750, 831250, 918750, 1006250, 1093750, 1181250, 1268750, 1356250, 1443750, 1531250, 1618750, 1706250]
/-- Amount multiplied by one million, preserving the statutory 0.001029 coefficient. -/
def lptMicro (value : Int) : Int :=
  let v := pos value
  if v ≤ 200000 then 90000000 else if v ≤ 262500 then 225000000 else
  let band := (lptUpper.filter fun hi => hi < v).length
  if band < 11 then lptMidpoints.getD band 0 * 1029 else
  let upper := if v ≤ 1750000 then lptMidpoints.getD band 1750000 else 1750000
  1050000 * 1029 + (upper - 1050000) * 2500 + (if v > 1750000 then (v - 1750000) * 3000 else 0)
def lptAmount (value adjustmentBp : Int) (exempt socialHousing : Bool) : Int :=
  if exempt then 0 else
  divR .down ((if socialHousing then 90000000 else lptMicro value) * (10000 + clamp (-1500) 1500 adjustmentBp)) 10000000000
def lptCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2025 then [] else
  (g.assets.zipIdx.filter fun (a, _) => a.kind == .home).map fun (a, i) =>
    charge .propertyRecurrent "Local property tax" a.statutoryValue id
      (fun v => lptAmount v (TaxKernel.K.«lptAdjustmentBp».int g.raw) (TaxKernel.K.«lptExempt».bool g.raw) (TaxKernel.K.«lptSocialHousing».bool g.raw))
      (event := s!"asset {i + 1}") (level := .local)
      (statute := "Finance (Local Property Tax) Act 2012 ss. 5, 17, 20; Finance (Local Property Tax) (Amendment) Act 2021 ss. 9, 24, 26; 2025, valuation 1 November 2021")

/-- SDCA 1999 Sch. 1, CONVEYANCE or TRANSFER on sale, para. (2) (as substituted by FA 2012 Sch. 2; unchanged by FA 2024
s. 90 and FA 2025 s. 80): where the transaction "forms part of a larger transaction or of a series of transactions", the
duty is A x B / C, A being the duty of para. (1) on the aggregate residential consideration C of that transaction or
series and B the consideration of the sale concerned, rounded down to the euro. Purchases carrying the same
`ieLinkedGroup` form one such series; the duty of each instrument alone is booked by the residential family, the
difference to the para. (2) duty here. -/
def ieLinkedKey (g : CanonGlobal) (i : Nat) : String :=
  strField (((TaxKernel.K.«purchases».arr g.raw)[i]?).getD Lean.Json.null) "ieLinkedGroup"

def ieLinkedCharges (g : CanonGlobal) : List Charge :=
  let st := "SDCA 1999 Sch. 1, CONVEYANCE or TRANSFER on sale, para. (2): larger transaction or series of transactions (A x B / C)"
  let alone (p : Purchase) : Int := isum ((p6ieSdRes.charges [p] st).map (·.due))
  let tagged := (g.purchases.zipIdx.filter fun (p, i) => p6ieSdRes.kinds.contains p.kind && !(ieLinkedKey g i).isEmpty)
  let keys := (tagged.map fun (_, i) => ieLinkedKey g i).eraseDups
  keys.filterMap fun k =>
    let parts := (tagged.filter fun (_, i) => ieLinkedKey g i == k).map (·.1)
    match parts.head? with
    | none => none
    | some p0 =>
      let c := isum (parts.map (·.price))
      if parts.length < 2 || c ≤ 0 then none else
      let a := alone { p0 with price := c }
      let due := isum (parts.map fun p => divR .down (a * p.price) c)
      let extra := due - isum (parts.map alone)
      if extra == 0 then none else
      some (charge .transactions "Stamp duty on conveyances (residential property): linked transactions" c id (fun _ => extra)
        (event := s!"series {k}") (statute := st))

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4400 Stamp duty on conveyances (residential property): linked transactions", covers := [.transactions],
     run := fun _ g _ => ieLinkedCharges g },
   { name := "4400 Stamp duty on conveyances (residential property)", covers := [.transactions],
     run := fun args g prev =>
       p6ieSdRes.charges g.purchases "SDCA 1999 Sch. 1, CONVEYANCE or TRANSFER on sale: residential property 1 % to EUR 1 000 000, 2 % to EUR 1 500 000, 6 % above" },
   { name := "4400 Stamp duty on conveyances (non-residential property)", covers := [.transactions],
     run := fun args g prev =>
       p6ieSdNonRes.charges g.purchases "SDCA 1999 Sch. 1, CONVEYANCE or TRANSFER on sale: non-residential property 7,5 %" },
   { name := "4400 Stamp duty on stocks or marketable securities", covers := [.transactions],
     run := fun _ g _ =>
       ot9ShareDuty.charges (g.purchases.filter fun p =>
         IeGlobal.IePlace.ofText p.region == IeGlobal.IePlace.unstated || IeGlobal.IePlace.ofText p.region == IeGlobal.IePlace.ireland || IeGlobal.IePlace.ofText p.region == IeGlobal.IePlace.ireland)
         "SDCA 1999 Sch. 1, CONVEYANCE or TRANSFER on sale of stocks or marketable securities (1 %)" },
   { name := "4100 local property tax (2025)", covers := [.propertyRecurrent], run := fun _ g _ => lptCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["IE 4400 Stamp duty on conveyances (residential property): Notes for Guidance 2025 (rates for instruments executed from 2 October 2024, Finance Act 2024 s. 90) (grade B)", "IE 4400 Stamp duty on conveyances (non-residential property): Notes for Guidance 2025 (rates for instruments executed from 2 October 2024, Finance Act 2024 s. 90) (grade B)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.assets.any (·.kind.isRealEstate) && g.year != 2025 then ["4100 local property tax: 2026 rates and valuation period not modelled (grade C)"] else [])
  ++ (if g.year == 2025 && g.assets.any (·.kind.isRealEstate) then ["4100 LPT: home identifies a residential property; other real estate's residential status, ownership allocation, other exemptions and deferral not modelled; lptAdjustmentBp=0 uses national basic rates, no authority-specific rate inferred"] else [])
  ++ (if g.year == 2025 && g.assets.any (fun a => a.kind == .home && a.assessed < 0) then ["4100 LPT: asset.assessed must be the 1 November 2021 valuation; missing valuation uses value as a flagged fallback"] else [])
  ++ (if g.purchases.any (fun p => p.kind == .realEstate) then ["4400 stamp duty: other real estate is taken as residential property (1 / 2 / 6 %); commercial property bears 7,5 %"] else [])
  ++ (if g.purchases.any (fun p => p.kind == .land) then ["4400 stamp duty: land is taken as non-residential (7,5 %); residential land follows the residential rates"] else [])
  ++ (if g.purchases.any (fun p => p.kind == .home || p.kind == .realEstate) then ["4400 stamp duty: the apartment-block rates, the s. 31E 15 % rate, consanguinity relief and the aggregation of linked transactions are not applied"] else [])
  ++ (if g.purchases.any (fun p => p.kind == .listedShares || p.kind == .unlistedShares) then ["4400 stamp duty (stocks or marketable securities, SDCA 1999 s. 1(1), Sch. 1): 1 % rounded up applies to both listed and unlisted Irish-company shares; the <= EUR 1,000 paper stock-transfer-form exemption, foreign-loan-security exemption and Part 7 reliefs (e.g. group/reconstruction relief) are not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p6ieSdRes.amount { kind := .home, price := 200000 } == 2000
#guard ot9ShareDuty.amount { kind := .listedShares, price := 77542 } == 776
#guard ot9ShareDuty.amount { kind := .unlistedShares, price := 77542 } == 776
#guard ot9ShareDuty.amount { kind := .unlistedShares, price := 100000 } == 1000
#guard p6ieSdRes.amount { kind := .home, price := 2000000 } == 50000
#guard p6ieSdRes.amount { kind := .vehicle, price := 100000 } == 0
#guard p6ieSdNonRes.amount { kind := .land, price := 200000 } == 15000
#guard p6ieSdNonRes.amount { kind := .land, price := 2000000 } == 150000
#guard p6ieSdNonRes.amount { kind := .vehicle, price := 100000 } == 0

-- Revenue 2022-2025 table and statutory fixed charges / coefficient formula.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard lptAmount 200000 0 false false == 90
#guard lptAmount 200001 0 false false == 225
#guard lptAmount 350000 0 false false == 315
#guard lptAmount 1750000 0 false false == 2721
#guard lptAmount 2000000 0 false false == 3580
#guard lptAmount 350000 0 true false == 0
#guard lptAmount 2000000 0 false true == 90
#guard lptAmount 200000 (-1500) false false == 76

end IeGlobal.Property
