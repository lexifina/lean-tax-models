import ChGlobal.Pit

/-!
# Switzerland 2025: private capital gains (1100) are exempt from the federal income tax

Source: DBG SR 642.11, fedlex consolidation 2025-01-01 (`ch/law/dbg_20250101.html`).
* **DBG Art. 16 (3)**: "Die Kapitalgewinne aus der Veräusserung von Privatvermögen sind steuerfrei."
Gains on private real estate are taxed by the cantons (Grundstückgewinnsteuer, StHG Art. 12): not modelled.
-/

namespace ChGlobal.Capital
open TaxKernel TaxKernel.Global

def charges (g : CanonGlobal) : List Charge :=
  if g.entity == .company || g.disposals.isEmpty then [] else
  -- DBG16(3): "Privatvermögen"; DBG18(2): "Kapitalgewinne ... Geschäftsvermögen".
  -- Operative texts read in all applicable 2025/2026 editions; explicit business
  -- classification cannot establish a private exemption or a final income assessment.
  let movable := g.disposals.filter fun d => !d.kind.isRealEstate && d.kind != .business
  if movable.isEmpty then [] else
  [charge .pit "Direkte Bundessteuer auf private Kapitalgewinne" (isum (movable.map (·.gain))) (fun _ => 0) (fun _ => 0)
     (event := "disposals (private wealth)") (onDisposal := true) (statute := "DBG Art. 16 (3): steuerfrei")]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1100 private Kapitalgewinne (steuerfrei)", covers := [],
     run := fun args g prev =>
       charges g }]

def absent : List Absent :=
  []

def notes : List String := ["CH 1100: private gains exempt federally (DBG Art. 16 (3))"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.disposals.any (fun d => d.kind.isRealEstate) then ["Grundstückgewinnsteuer (cantonal, StHG Art. 12; Zürich StG §§ 216 ff.) not modelled"] else [])
  ++ (if !g.disposals.isEmpty then ["professional securities trading (gains as self-employment income) not considered"] else [])
  ++ (if g.entity != .company && g.disposals.any (fun d => d.kind == .business) then
    ["Business-asset disposals: no income assessment computed; DBG Art.18(2), official2025/2026 texts. Private exemption Art.16(3) does not establish business-asset treatment; final gain, classification and applicable relief facts are required."] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges { id := "x", household := { id := "x" }, disposals := [{ kind := .listedShares, proceeds := 5000, cost := 1000 }] }).map (·.due) == [0]

end ChGlobal.Capital
