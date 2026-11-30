import UsGlobal.StatePitUsb2b
/-!
# Ohio school district income tax (usbaws1, 30 Nov 2026)

Official text read (read through archived copies of codes.ohio.gov,
fetched 2026-11-30):
- R.C. 5748.01 (version in force to 31 Dec 2025, "Last updated July 13, 2022"): (E) "Taxable income" means (1) for an
  individual, as specified in the resolution imposing the tax, "(a) Modified adjusted gross income for the taxable
  year, as defined in section 5747.01 of the Revised Code, less the exemptions provided by section 5747.02" or "(b)
  Wages, salaries, tips, and other employee compensation to the extent included in modified adjusted gross income ...
  and net earnings from self-employment, as defined in section 1402(a) of the Internal Revenue Code, to the extent
  included in modified adjusted gross income"; (2) for an estate, taxable income under 5747.01 (S).
  (F) (1) "Resident" of the school district: a resident of this state "during all or a portion of the taxable year"
  who "is domiciled in the school district or lives in and maintains a permanent place of abode in the school
  district". (G) (1) "School district income": "the portion of the taxable income of an individual that is received
  by the individual during the portion of the taxable year that the individual is a resident of the school district".
- R.C. 5748.01 version effective January 1, 2026 (H.B. 96, 136th G.A.): (E) (1) MAGI "less the exemptions provided by
  section 5747.025"; (E) (2) the same earned-income base; the estate limb is removed and (F) defines a resident
  individual only.
- R.C. 5748.02 (A): the rate proposed is the commissioner's estimate "rounded to the nearest one-fourth of one per
  cent"; the rate of each district is set by its resolution and voters.
- R.C. 5748.06: "For a taxpayer sixty-five years of age or older during the taxable year, a credit shall be permitted
  against the tax otherwise due under this chapter for such year equal to fifty dollars for each return ... The
  credit allowed under this section shall not exceed the tax otherwise due."

Conditions: Ohio resident (household `resident` not false) - modelled; resident of a taxing school district
(`schoolDistrict` given, `schoolDistrictResident` default true) - input; the district's rate (`ohSchoolDistrictRateBp`,
basis points; the district rate table was not reachable: tax.ohio.gov rate page 404, The Finder 404) - input; tax
base type (`schoolTaxBase` = "traditional" (default) or "earnedIncome") - input; part-year residence
(`schoolDistrictIncome`, the taxable income received while resident; default the full-year base) - input; age 65 or
older - modelled from adults' ages; estates - not modelled (households only). MAGI and the exemptions are those of the
Ohio income tax module (UsGlobal/StatePitUsb2b.lean, ohCompute); MAGI includes the business income deduction added
back (5747.01 (A) (31) via ohCompute). Net earnings from self-employment: IRC 1402(a) including the (a) (12)
deduction (92.35 %). In force 2025 and 2026.
-/
namespace UsGlobal.OhSchoolDistrict
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def hr (g : CanonGlobal) : Json := g.household.raw
def has (j : Json) (k : String) : Bool := (j.getObjVal? k).toOption.isSome

/-- 5748.01 (E) (1) (b) / (E) (2) (2026): wages plus IRC 1402(a) net earnings from self-employment, at most MAGI. -/
def earnedBase (wages se magi : Int) : Int :=
  min (pos magi) (pos wages + pos (divR .down (se * 9235) 10000))

/-- 5748.06: $50 per return for a taxpayer 65 or older, at most the tax. -/
def seniorCredit (senior : Bool) (tax : Int) : Int := if senior then min 50 (pos tax) else 0

def sdCharges (g : CanonGlobal) : List Charge :=
  let h := hr g
  if !(g.year == 2025 || g.year == 2026) then [] else
  if strField h "usState" != "OH" || !has h "schoolDistrict" then [] else
  if (h.getObjValD "resident") == Json.bool false || (h.getObjValD "schoolDistrictResident") == Json.bool false then [] else
  if !has h "ohSchoolDistrictRateBp" then [] else
  let bp := pos (intField h "ohSchoolDistrictRateBp")
  if bp == 0 then [] else
  match UsGlobal.StatePitB2.ohCompute g with
  | none => []
  | some r =>
    let earned := strField h "schoolTaxBase" == "earnedIncome"
    let wages := isum (g.household.adults.map (·.wages))
    let se := isum (g.household.adults.map (·.selfEmployment))
    let full := if earned then earnedBase wages se r.magi else pos (r.magi - r.exemption)
    let base := if has h "schoolDistrictIncome" then min full (pos (intField h "schoolDistrictIncome")) else full
    let filers := if g.household.married then g.household.adults.take 2 else g.household.adults.take 1
    let tax := divR .halfUp (base * bp) 10000
    let cr := seniorCredit (filers.any (fun a => a.age ≥ 65)) tax
    [charge .pit "Ohio school district income tax" base id (fun x => divR .halfUp (x * bp) 10000)
      (credit := cr) (level := .local)
      (statute := s!"R.C. 5748.01 (E) ({if earned then "(1) (b) / 2026 (2) earned income: wages + IRC 1402(a) net earnings" else "(1) (a) traditional: MAGI " ++ toString r.magi ++ " less exemptions " ++ toString r.exemption}), (F), (G) (school district income {base}); district {strField h "schoolDistrict"} rate {bp} bp (5748.02 resolution; input); 5748.06 senior credit {cr}; {g.year}")]

def family : Family :=
  { name := "1320 US Ohio school district income tax", covers := [.pit], run := fun _ g _ => sdCharges g }

def families : List Family := [family]

#guard earnedBase 50000 0 80000 == 50000
#guard earnedBase 0 150000 150000 == 138525
#guard seniorCredit true 30 == 30
#guard seniorCredit true 600 == 50
end UsGlobal.OhSchoolDistrict
