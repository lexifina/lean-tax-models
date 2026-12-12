import IeGlobal.Property
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Ireland: local property tax, 2026
Finance (Local Property Tax and Other Provisions) (Amendment) Act 2025, ss. 3, 8, 9
(2 July 2025): https://www.irishstatutebook.ie/eli/2025/act/6/section/8/enacted/en/html
"by the substitution of ‘€95’ for ‘€90’"; "‘€235’ for ‘€225’";
"by the substitution of ‘0.000906’ for ‘0.001029’".
Revenue: "Valuation bands and basic rates for the valuation period from 2026 to 2030"
https://www.revenue.ie/en/property/local-property-tax/valuing-your-property/valuation-bands-rates.aspx
(published 27 October 2026). Each pair below is the upper valuation and basic charge of
one row of that official table. Valuation date: 1 November 2025. Values above EUR 2.1m:
"0.0906% of the first €1.26 million", "0.25% ... between €1.26 million and €2.1 million",
"0.3% ... above €2.1 million". Whole-euro output truncates fractional amounts.
Section 9: the local factor shall not "increase the basic rate by more than 25 per cent"
or "decrease the basic rate by more than 15 per cent". The input supplies the factor;
no municipal place or local determination is inferred. Existing exemption and social-housing
flags represent qualifying statutory facts. Other exemptions and deferral remain unsupported.
-/
namespace IeGlobal.Y2026.Property
open TaxKernel TaxKernel.Global

def publishedBands : List (Int × Int) :=
  [(240000,95),(315000,235),(420000,333),(525000,428),(630000,523),
   (735000,618),(840000,713),(945000,808),(1050000,903),(1155000,998),
   (1260000,1094),(1365000,1272),(1470000,1535),(1575000,1797),
   (1680000,2060),(1785000,2322),(1890000,2585),(1995000,2847),(2100000,3110)]

def basic (v : Int) : Int :=
  if v ≤ 2100000 then ((publishedBands.filter fun b => v ≤ b.1).head?.map Prod.snd).getD 95
  else divR .down (1260000 * 906 + 840000 * 2500 + pos (v - 2100000) * 3000) 1000000

def amount (v factor : Int) (exempt socialHousing : Bool) : Int :=
  if exempt then 0 else
  divR .down ((if socialHousing then 95 else basic v) * (10000 + clamp (-1500) 2500 factor)) 10000

def family : Family :=
  { name := "4100 local property tax (2026)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      (g.assets.zipIdx.filter fun (a,_) => a.kind == .home).map fun (a,i) =>
        charge .propertyRecurrent "Local property tax" a.statutoryValue id
          (fun v => amount v (TaxKernel.K.«lptAdjustmentBp».int g.raw)
            (TaxKernel.K.«lptExempt».bool g.raw) (TaxKernel.K.«lptSocialHousing».bool g.raw))
          (event := s!"asset {i+1}") (level := .local)
          (statute := "Finance (Local Property Tax) Act 2012 ss. 5, 17, 20; 2025 Amendment Act ss. 3, 8, 9; Revenue 2026-2030 valuation bands/basic rates (27 October 2026); valuation 1 November 2025; municipal adjustment supplied by input") }

def notes (g : CanonGlobal) : List String :=
  (if g.assets.any (·.kind.isRealEstate) then
    ["4100 LPT 2026: home identifies a residential dwelling; lptAdjustmentBp=0 uses national basic rates; any Irish local authority factor must be supplied explicitly; other exemptions, ownership allocation and deferral not modelled"] else [])
  ++ (if g.assets.any (fun a => a.kind == .home && a.assessed < 0) then
    ["4100 LPT 2026: asset.assessed must give the 1 November 2025 valuation; missing valuation uses value as a flagged fallback"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard basic 240000 == 95
#guard basic 240001 == 235
#guard basic 420000 == 333
#guard basic 2100000 == 3110
#guard basic 3000000 == 5941
#guard amount 240000 2500 false false == 118
#guard amount 240000 (-1500) false false == 80
#guard amount 3000000 0 false true == 95
#guard amount 3000000 0 true false == 0
end IeGlobal.Y2026.Property
