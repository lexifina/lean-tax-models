import ChGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Switzerland 2025: private capital gains (1100) are exempt from the federal income tax

Source: DBG SR 642.11, fedlex consolidation 2025-01-01 (`ch/law/dbg_20250101.html`).
* **DBG Art. 16 (3)**: "Die Kapitalgewinne aus der Veräusserung von Privatvermögen sind steuerfrei."
Gains on private real estate are taxed by the cantons (Grundstückgewinnsteuer, StHG Art. 12): modelled for canton AI only (below).
-/

namespace ChGlobal.Capital
open TaxKernel TaxKernel.Global

def movableCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company || g.disposals.isEmpty then [] else
  -- DBG16(3): "Privatvermögen"; DBG18(2): "Kapitalgewinne ... Geschäftsvermögen".
  -- Operative texts read in all applicable 2025/2026 editions; explicit business
  -- classification cannot establish a private exemption or a final income assessment.
  let movable := g.disposals.filter fun d => !d.kind.isRealEstate && d.kind != .business
  if movable.isEmpty then [] else
  [charge .pit "Direkte Bundessteuer auf private Kapitalgewinne" (isum (movable.map (·.gain))) (fun _ => 0) (fun _ => 0)
     (event := "disposals (private wealth)") (onDisposal := true) (statute := "DBG Art. 16 (3): steuerfrei")]

/-! ## Grundstückgewinnsteuer, Kanton Appenzell Innerrhoden (canton AI; cantonal tax, StG AI Art. 3: no commune multiplier)
Source: Steuergesetz AI (GS 640.000), version 2302 in force 1.1.2024, so for 2025 and 2026
(`ch/law/ch_ai_stg_640-000_v2302_2024-01-01_20261130.txt`, https://ai.clex.ch/api/de/texts_of_law/640.000, sha256
c86314e0c27355c2580b81f442a3f3c73309692d5857d77af8d978a68fc0e083).
* Art. 103 Abs. 1: «Der Grundstückgewinnsteuer unterliegen die Gewinne, die aus Veräusserung von Grundstücken des
  Privatvermögens ... erzielt werden» (modelled: non-company entity, disposal kind home / realEstate / land, canton = "AI").
* Art. 105 Abs. 1: «Grundstückgewinn ist der Betrag, um welchen der Erlös die Anlagekosten übersteigt» (gain = proceeds
  − cost − costs; Anlagekosten and Aufwendungen Art. 107-108 are the input's cost and costs: input).
* Art. 109 Abs. 1: «10 Prozent auf den ersten Fr. 4'000; 15 Prozent auf den weiteren Fr. 6'000; 20 ... 8'000; 25 ... 12'000;
  30 ... 20'000; 35 ... 50'000; 40 Prozent für Gewinnteile über Fr. 100'000» (modelled).
* Abs. 2: «vollen 5 Jahren um 5 Prozent», +3 per full year, «vollen 20 Jahren und mehr um 50 Prozent» (modelled, heldMonths input).
* Abs. 3: «weniger als drei Jahre ... für jeden fehlenden Monat um je ein Prozent» (modelled).
* Abs. 4: «Grundstückgewinne unter Fr. 4'000.-- werden nicht besteuert» (modelled).
* Art. 104 Aufschub, Art. 107 Abs. 5, Art. 109 Abs. 5-7 (combined/partial sales): not modelled (unsupported note). -/
def aiGgstTarif (x : Int) : Int :=
  let bands : List (Int × Int × Int) :=
    [(0, 4000, 10), (4000, 10000, 15), (10000, 18000, 20), (18000, 30000, 25), (30000, 50000, 30), (50000, 100000, 35)]
  let lower := bands.foldl (fun acc (b : Int × Int × Int) => acc + (max 0 (min x b.2.1 - b.1)) * b.2.2) 0
  (lower + (max 0 (x - 100000)) * 40) / 100

/-- percent of the Abs. 1 tax that is due: 100 − reduction (Abs. 2) + surcharge (Abs. 3). -/
def aiGgstFactor (m : Nat) : Int :=
  let y := m / 12
  let red : Int := if y ≥ 20 then 50 else if y ≥ 5 then 5 + 3 * ((y : Int) - 5) else 0
  let sur : Int := if m < 36 then 36 - (m : Int) else 0
  100 - red + sur

def aiGgstDue (gain : Int) (m : Nat) : Int :=
  if gain < 4000 then 0 else aiGgstTarif gain * aiGgstFactor m / 100

def aiGgst (g : CanonGlobal) : List Charge :=
  if g.entity == .company || TaxKernel.K.«canton».str g.raw != "AI" then [] else
  (g.disposals.filter (fun d => d.kind.isRealEstate)).map fun d =>
    charge .pit "Grundstückgewinnsteuer (Kanton Appenzell I.Rh.)" d.gain (fun x => max 0 x) (fun x => aiGgstDue x d.heldMonths)
      (event := "disposals (real estate)") (level := .state) (onDisposal := true)
      (statute := "StG AI (GS 640.000) Art. 103, 105, 109 Abs. 1-4")

def charges (g : CanonGlobal) : List Charge :=
  movableCharges g ++ aiGgst g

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
  (if g.disposals.any (fun d => d.kind.isRealEstate) && TaxKernel.K.«canton».str g.raw == "AI" then ["Grundstückgewinnsteuer AI: Steueraufschub (StG AI Art. 104), Art. 107 Abs. 5 and Art. 109 Abs. 5-7 not modelled; Anlagekosten and Aufwendungen are the input cost and costs; a gain is taxed per disposal"] else [])
  ++ (if g.disposals.any (fun d => d.kind.isRealEstate) && TaxKernel.K.«canton».str g.raw != "AI" then ["Grundstückgewinnsteuer (cantonal, StHG Art. 12; Zürich StG §§ 216 ff.) not modelled"] else [])
  ++ (if !g.disposals.isEmpty then ["professional securities trading (gains as self-employment income) not considered"] else [])
  ++ (if g.entity != .company && g.disposals.any (fun d => d.kind == .business) then
    ["Business-asset disposals: no income assessment computed; DBG Art.18(2), official2025/2026 texts. Private exemption Art.16(3) does not establish business-asset treatment; final gain, classification and applicable relief facts are required."] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges { id := "x", household := { id := "x" }, disposals := [{ kind := .listedShares, proceeds := 5000, cost := 1000 }] }).map (·.due) == [0]

-- provenance: official worked example: Steuerkalkulator für die Grundstückgewinnsteuer Kanton Appenzell I.Rh. (Version GGSt Februar 2026), https://taxcalc.ai.ch/ggst/EingabeGGSt.php (gain CHF 10000, 5 full years: 1235)
#guard aiGgstDue 10000 60 == 1235
-- provenance: statute (StG AI Art. 109 Abs. 1-4: under 4000 untaxed; 24 months +12 %; 20 years -50 %; 150000: 400+900+1600+3000+6000+17500+20000 = 49400)
#guard aiGgstDue 3999 60 == 0
#guard aiGgstDue 10000 24 == 1456
#guard aiGgstDue 10000 240 == 650
#guard aiGgstTarif 150000 == 49400
#guard aiGgstDue 4000 0 == 400 * 136 / 100

end ChGlobal.Capital
