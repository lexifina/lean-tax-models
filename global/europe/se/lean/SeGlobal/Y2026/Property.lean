import SeGlobal.Property
import TaxKernel.Global2

/-!
# SE 2026: kommunal fastighetsavgift for småhus (4100), builder Y1

Lag (2007:1398) om kommunal fastighetsavgift 3 § a): 6 000 kr per småhus for 2008, indexed by the inkomstbasbelopp (2008 48 000 kr;
2026 83 400 kr: +73,75 %), at most 0,75 % of the taxeringsvärde: ceiling 10 425 kr for 2026 (Skatteverket table, research se 12, A: 10 074 kr
for 2025, 10 425 kr for 2026). The taxeringsvärde at which the ceiling is reached is 1 390 000 kr. Houses on leased land (5 212 kr each for the
house and the lot) and rented apartments (1 784 kr per apartment, at most 0,3 %) are in the research row but not in the 2025 model either:
not computed, listed.
-/

namespace SeGlobal.Y2026.Property
open TaxKernel TaxKernel.Global

def cap26 : Int := 6000 + divR .down (6000 * 7375) 10000
def avgift26 (a : Asset) : Int :=
  if a.kind == .home then min cap26 (divR .down (75 * pos a.statutoryValue) 10000) else 0
def charges26 (as : List Asset) : List Charge :=
  (as.zipIdx.filter fun (a, _) => a.kind == .home).map fun (a, i) =>
    charge .propertyRecurrent "Kommunal fastighetsavgift (småhus)" a.statutoryValue (fun v => v) (fun _ => avgift26 a)
      (event := s!"asset {i + 1}") (level := .local) (statute := "Lag (2007:1398) om kommunal fastighetsavgift 3 § a) (6 000 kr per småhus for 2008, indexed by the inkomstbasbelopp 83 400 kr in 2026: ceiling 10 425 kr; at most 0,75 % of the taxeringsvärde; Skatteverket table, research se 12, A)")

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4100 Kommunal fastighetsavgift", covers := [.propertyRecurrent],
     run := fun args g prev => charges26 g.assets ++ SeGlobal.Property.statePropertyCharges g }]

def withPropertyNotes (m : GlobalModel) : GlobalModel :=
  { m with unsupported := fun a g =>
      m.unsupported a g ++ (if g.year == 2026 then SeGlobal.Property.recurrentPropertyNotes g else []) }

def datedPropertyNotes (d : DatedModel) : DatedModel :=
  { d with base := withPropertyNotes d.base, years := d.years.map withPropertyNotes }

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok x => x | .error _ => default
  | .error _ => default

def dues (g : CanonGlobal) : List Int := ((families.flatMap fun f => f.run [] g []).map (·.due))

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cap26 == 10425
#guard avgift26 { kind := .home, value := 1000000 } == 7500
#guard avgift26 { kind := .home, value := 3000000, assessed := 1390000 } == 10425
#guard avgift26 { kind := .home, value := 5000000 } == 10425
#guard avgift26 { kind := .realEstate, value := 5000000 } == 0
#guard dues (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"date\":\"2026-07-01\",\"assets\":[{\"kind\":\"home\",\"value\":5000000}]}") == [10425]
#guard dues (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"date\":\"2026-07-01\",\"assets\":[{\"kind\":\"home\",\"value\":1000000}]}") == [7500]
#guard dues (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"date\":\"2026-07-01\"}") == []
#guard dues (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"realEstate\",\"value\":332500,\"assessed\":250000,\"sePropertyCategory\":\"commercialPremises\"},{\"kind\":\"land\",\"value\":1330000,\"assessed\":1000000,\"sePropertyCategory\":\"undevelopedSmallHousePlot\"}]}") == [2500, 10000]

end SeGlobal.Y2026.Property
