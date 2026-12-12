import UsGlobal.Pit
import UsGlobal.Y2026.Pit.Compare.Us
import UsGlobal.IncomePaymentFacts
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Massachusetts estate tax, deaths in 2025 and 2026

M.G.L. c. 65C § 2A (General Court text, record of 2026-10-16) with IRC § 2011 (b) as in effect on 31 December 2000
(United States Code, 1996 edition text in force 2000-12-31). transfers[] with `maTaxableEstate` (the federal taxable estate
as § 2A (a) computes it), optional `maResident` false with `maProperty` (Massachusetts real and tangible property),
`federalGrossEstate`, `federalTaxableEstate` and `deathDate` ("YYYY-MM-DD").
-/

namespace UsGlobal.MaEstate
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

/-- IRC § 2011 (b) (2000): maximum credit for state death taxes on the adjusted taxable estate (taxable estate less $60,000). -/
def credit2011 (taxable : Int) : Int :=
  let a := pos (taxable - 60000)
  let rows : List (Int × Int × Int) := [(40000, 0, 80), (90000, 400, 160), (140000, 1200, 240), (240000, 3600, 320),
    (440000, 10000, 400), (640000, 18000, 480), (840000, 27600, 560), (1040000, 38800, 640), (1540000, 70800, 720),
    (2040000, 106800, 800), (2540000, 146800, 880), (3040000, 190800, 960), (3540000, 238800, 1040),
    (4040000, 290800, 1120), (5040000, 402800, 1200), (6040000, 522800, 1280), (7040000, 650800, 1360),
    (8040000, 786800, 1440), (9040000, 930800, 1520), (10040000, 1082800, 1600)]
  if a ≤ 40000 then 0 else
  let r := (rows.filter (fun (lo, _, _) => lo < a)).getLastD (40000, 0, 80)
  r.2.1 + divR .down ((a - r.1) * r.2.2) BP

/-- § 2A (a), (b), (f), (g): the tax equals the § 2011 credit, less a credit of at most $99,600; none when the federal
taxable estate is $2,000,000 or less. Nonresidents: before 1 August 2025 the share of the credit that Massachusetts real
and tangible property bears to the federal gross estate; from 1 August 2025 (St. 2025, c. 9, § 35) the credit computed on a
gross estate equal to that property. -/
def charges (g : CanonGlobal) : List Charge :=
  let ts : List Json := match g.raw.getObjValD TaxKernel.K.«transfers».name with | .arr a => a.toList | _ => []
  ts.zipIdx.filterMap fun (t, i) =>
    match t.getObjVal? TaxKernel.K.«maTaxableEstate».name with
    | .ok (.num _) =>
      let te := pos (TaxKernel.K.«maTaxableEstate».int t)
      let resident := TaxKernel.K.«maResident».bool t true
      let date := TaxKernel.K.«deathDate».str t s!"{g.year}-07-01"
      let fedTaxable := TaxKernel.K.«federalTaxableEstate».int t te
      let prop := pos (TaxKernel.K.«maProperty».int t)
      let c : Int :=
        if resident then credit2011 te
        else if decide (date ≥ "2025-08-01") then credit2011 prop
        else
          let fge := pos (TaxKernel.K.«federalGrossEstate».int t)
          if fge == 0 then 0 else divR .down (credit2011 fedTaxable * min prop fge) fge
      let exempt := (if resident then te else fedTaxable) ≤ 2000000
      let tax := if exempt then 0 else pos (c - 99600)
      some (charge .estate "Massachusetts estate tax" te id (fun _ => tax) (event := s!"transfer {i + 1}") (level := .state)
        (statute := s!"M.G.L. c. 65C § 2A ({if resident then "a" else "b"}), (f) (credit to $99,600), (g) (no tax at or below $2,000,000); IRC § 2011 (b) (2000) credit {c}"))
    | _ => none

/-- Massachusetts sales tax (M.G.L. c. 64H, General Court record of 2026-10-16) on purchases[] with `salesTaxState` "MA":
§ 2 6.25 % of the sales price of tangible personal property and meals; § 6 (h) food products for human consumption
exempt (`category` "food"), (k) clothing and footwear exempt up to $175 of the sales price of each article (`category`
"clothing", `price` per article, `items`), (l) prescription medicine exempt (`category` "prescription"). There is no
general local sales tax on goods in c. 64H; the local meals and room excises (c. 64L, 64G) are not modelled; the
§ 6A holiday is not modelled. Kept in this MA file to avoid another shared module (usb1). -/
def salesCharges (g : CanonGlobal) : List Charge :=
  let ps : List Json := match g.raw.getObjValD TaxKernel.K.«purchases».name with | .arr a => a.toList | _ => []
  ps.zipIdx.filterMap fun (p, i) =>
    if TaxKernel.K.«salesTaxState».str p != "MA" then none else
    let cat := TaxKernel.K.«category».str p
    let price := pos (TaxKernel.K.«price».int p)
    let n : Int := max 1 (TaxKernel.K.«items@count».int p 1)
    let base : Int :=
      if cat == "food" || cat == "prescription" then 0
      else if cat == "clothing" then n * pos (price - 175)
      else n * price
    some (charge .salesTax "Massachusetts sales tax" base id (fun b => divR .halfUp (b * 625) BP) (event := s!"purchase {i + 1}") (level := .state)
      (statute := s!"M.G.L. c. 64H § 2 (6.25 %), § 6 (h) (food), (k) (clothing to $175 an article), (l) (prescription medicine); category {cat}"))

end UsGlobal.MaEstate
