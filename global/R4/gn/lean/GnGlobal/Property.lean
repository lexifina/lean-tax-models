import R4Common
import TaxKernel.Global2.Assets

/-! # GN 2025: Property (P3-P7; generated from specs/pkgs/gn.json)

Contribution foncière unique, owner-occupied housing (5 % of annual rental value) (CGI 2021 art. 264-265 1° (LF 2025 checked; LF 2022-2024 not held)): art. 264: base = real annual rental value (for housing, the rent of a similar property; for commercial use 10 % of 70 % of cost); art. 265: 5 % for housing occupied by the owner or not let, 10 % for professional premises occupied by the owner, 15 % for let property.

Contribution foncière unique, let property (15 % of annual rental value) (CGI 2021 art. 264-265 3° (LF 2025 checked)): art. 265 3°: let property 15 % of the real annual rental value (other buildings of the household are taken as let).

Droit d'enregistrement, mutation à titre onéreux d'immeubles (5 %) (CGI 2021 art. 534 II, tariff I (LF 2025 checked; LF 2022-2024 not held)): art. 534 II tariff I: sale of immovables 5 % of the value stated in the deed; 2 % for buildings bought for demolition and rebuilding, land bought to build housing, and industrial premises. -/

namespace GnGlobal
open TaxKernel TaxKernel.Global

/-- Explicit lease facts that contradict the selected property-kind convention. -/
def propertyLeaseMismatch (g : CanonGlobal) (a : Asset) (i : Nat) : Bool :=
  match (assetJson g i).getObjVal? "let" with
  | .ok (.bool isLet) => (a.kind == .home && isLet) || (a.kind == .realEstate && !isLet)
  | _ => false

/-- Preserve other property charges and their original asset indices. -/
def supportedPropertyFamily (f : Family) : Family :=
  { f with run := fun args g prior =>
      let excluded := (g.assets.zipIdx.filter (fun (a, i) => propertyLeaseMismatch g a i)).map
        (fun (_, i) => s!"asset {i + 1}")
      (f.run args g prior).filter (fun ch => !excluded.contains ch.event) }

def cfuHome : Family :=
  supportedPropertyFamily (R4.propertyAnnualFamily "Contribution foncière unique, owner-occupied housing (5 % of annual rental value)" 500 [.home] "CGI 2021 art. 264-265 1° (LF 2025 checked; LF 2022-2024 not held)")

def cfuHomeT : CanonGlobal := { id := "h", household := { id := "h" }, assets := [{ kind := .home, value := 0, annualValue := 1000000 }, { kind := .home, value := 0, annualValue := 10000 }, { kind := .vehicle, value := 1000000 }] }
#guard ((cfuHome.run [] cfuHomeT []).map (·.due)) == [50000, 500]

def cfuLet : Family :=
  supportedPropertyFamily (R4.propertyAnnualFamily "Contribution foncière unique, let property (15 % of annual rental value)" 1500 [.realEstate] "CGI 2021 art. 264-265 3° (LF 2025 checked)")

def cfuLetT : CanonGlobal := { id := "h", household := { id := "h" }, assets := [{ kind := .realEstate, value := 0, annualValue := 1000000 }, { kind := .realEstate, value := 0, annualValue := 10000 }, { kind := .vehicle, value := 1000000 }] }
#guard ((cfuLet.run [] cfuLetT []).map (·.due)) == [150000, 1500]

def mutImm : Family :=
  R4.transferDutyFamily "Droit d'enregistrement, mutation à titre onéreux d'immeubles (5 %)" 500 [.home, .realEstate, .land] "CGI 2021 art. 534 II, tariff I (LF 2025 checked; LF 2022-2024 not held)"

def mutImmT : CanonGlobal := { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 1000000 }] }
#guard ((mutImm.run [] mutImmT []).map (·.due)) == [50000]

def propertyNotes (g : CanonGlobal) : List String :=
  (if g.assets.any (fun a => a.kind == .land) then ["4100 Contribution foncière unique: land not computed; use and exemptions require review"] else []) ++
  (if g.assets.any (fun a => (a.kind == .home || a.kind == .realEstate) && decide (a.annualValue < 0))
   then ["4100 Contribution foncière unique: property annual rental value missing or invalid; not computed"] else []) ++
  (if g.assets.zipIdx.any (fun (a, i) => propertyLeaseMismatch g a i)
   then ["4100 Contribution foncière unique: property kind conflicts with explicit lease status; not computed"] else [])

end GnGlobal
