import CfGlobal.Place
import R4Common

/-! # CF 2025: Property (P3-P7; generated from specs/pkgs/cf.json and owners/CF/generators/property_config.json)

Contribution foncière des propriétés bâties (15 % of rental value less 40 %, at least 30 000 F; main home exempt) (CGI 2017 (edition 2023) art. 169 12°, 170, 177): art. 170: base = rental value less 40 % for wear and upkeep; art. 177: 15 % for individuals and bodies not liable to IS (30 % for IS payers), at least 30 000 F; art. 169 12°: the first dwelling occupied as main residence by the owner or family is exempt (the household's home), other buildings taxed.

Contribution foncière des propriétés non bâties (27,5 % of 12 % of market value in urban centres) (CGI 2017 (edition 2023) art. 180 a), 184): art. 180 a): in urban centres the taxable income is 12 % of the market value; art. 184: rate 27,5 % — i.e. 3,3 % of the market value, applied in one step.

Droit d'enregistrement, mutations d'immeubles bâtis (7,5 %) (CGI 2017 (edition 2023) art. 77, 301): art. 77: sales of immovables are subject to the high rate (15 %, art. 301); art. 301 reduces it to 7,5 % for deeds and transfers of built immovables and to 6 % for urban unbuilt and rural built immovables.

Droit d'enregistrement, mutations d'immeubles urbains non bâtis (6 %) (CGI 2017 (edition 2023) art. 301): art. 301: 6 % for deeds and transfers of urban unbuilt immovables (land taken as urban). -/

namespace CfGlobal
open TaxKernel TaxKernel.Global

-- CF property-scope generator revision 2.

/-- Preserve original asset event numbers while not pricing a location or payer class not modelled. -/
def scopePropertyAssets (f : Family) (householdOnly : Bool) : Family :=
  { f with run := fun args g prev =>
    let events := (g.assets.zipIdx.filter (fun (a, _) => CfGlobal.CfPlace.ofText a.region == CfGlobal.CfPlace.urban &&
      (!householdOnly || g.entity == .household))).map (fun (_, i) => s!"asset {i + 1}")
    (f.run args g prev).filter (fun ch => events.contains ch.event) }

/-- The existing transfer rates are only scoped to identified urban purchases. -/
def scopePropertyPurchases (f : Family) : Family :=
  { f with run := fun args g prev =>
    let events := (g.purchases.zipIdx.filter (fun (p, _) => CfGlobal.CfPlace.ofText p.region == CfGlobal.CfPlace.urban)).map
      (fun (_, i) => s!"purchase {i + 1}")
    (f.run args g prev).filter (fun ch => events.contains ch.event) }

def cfpb : Family :=
  scopePropertyAssets (R4.propertyAnnualFamily "Contribution foncière des propriétés bâties (15 % of rental value less 40 %, at least 30 000 F; main home exempt)" 1500 [.realEstate] "CGI 2017 (edition 2023) art. 169 12°, 170, 177" (abateBp := 4000) (floor := 30000)) true

def cfpbT : CanonGlobal := { id := "h", household := { id := "h" }, assets := [{ kind := .realEstate, region := "urban", value := 0, annualValue := 1000000 }, { kind := .realEstate, region := "urban", value := 0, annualValue := 10000 }, { kind := .vehicle, value := 1000000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((cfpb.run [] cfpbT []).map (·.due)) == [90000, 30000]

def cfpnb : Family :=
  scopePropertyAssets (R4.propertyValueFamily "Contribution foncière des propriétés non bâties (27,5 % of 12 % of market value in urban centres)" 330 [.land] "CGI 2017 (edition 2023) art. 180 a), 184") false

def cfpnbT : CanonGlobal := { id := "h", household := { id := "h" }, assets := [{ kind := .land, region := "urban", value := 1000000 }, { kind := .vehicle, value := 1000000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((cfpnb.run [] cfpnbT []).map (·.due)) == [33000]

def mutBati : Family :=
  scopePropertyPurchases (R4.transferDutyFamily "Droit d'enregistrement, mutations d'immeubles bâtis (7,5 %)" 750 [.home, .realEstate] "CGI 2017 (edition 2023) art. 77, 301")

def mutBatiT : CanonGlobal := { id := "h", household := { id := "h" }, purchases := [{ kind := .home, region := "urban", price := 1000000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((mutBati.run [] mutBatiT []).map (·.due)) == [75000]

def mutNonBati : Family :=
  scopePropertyPurchases (R4.transferDutyFamily "Droit d'enregistrement, mutations d'immeubles urbains non bâtis (6 %)" 600 [.land] "CGI 2017 (edition 2023) art. 301")

def mutNonBatiT : CanonGlobal := { id := "h", household := { id := "h" }, purchases := [{ kind := .land, region := "urban", price := 1000000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((mutNonBati.run [] mutNonBatiT []).map (·.due)) == [60000]

def propertyNotes (g : CanonGlobal) : List String :=
  (if g.assets.any (fun a => a.kind == .home) then
    ["4100 home property: first ownership, occupancy and exemption conditions not computed (CGI art. 169)"] else []) ++
  (if g.assets.any (fun a => a.kind == .land && CfGlobal.CfPlace.ofText a.region != CfGlobal.CfPlace.urban) then
    ["4100 unbuilt property outside an identified urban centre: not computed (CGI art. 180)"] else []) ++
  (if g.assets.any (fun a => a.kind == .realEstate && (CfGlobal.CfPlace.ofText a.region != CfGlobal.CfPlace.urban || g.entity == .company || decide (a.annualValue < 0))) then
    ["4100 built property: location, company liability or rental value not computed (CGI arts. 169, 170, 177)"] else []) ++
  (if g.purchases.any (fun p => (p.kind == .land || p.kind == .realEstate || p.kind == .home) && CfGlobal.CfPlace.ofText p.region != CfGlobal.CfPlace.urban) then
    ["4400 property transfer outside an identified urban centre: not computed (CGI art. 301)"] else [])

end CfGlobal
