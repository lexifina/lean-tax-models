import GrGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# GR 2025: Other family not reached (grade C)

* 5200 Taxes on use of goods (motor vehicle taxes) (the country's motor-vehicle tax act): tried not read in the P7 pass; would unlock: the vehicle tax act and the 2025 rates (no vehicle field in the canonical entity: an asset of kind vehicle with an annual value would carry it)
* 6000 Other taxes (none recorded by the registry): tried registry row: no other notable tax; no provision read; would unlock: a statement in the statute or the tax authority's list of taxes for 2025

* **5200 triage (pass 7)**: blocked: the canonical input has no vehicle attributes (CO2, engine kW / cm3, mass, fuel, first registration); kernel request filed (R1 Europe pass 7); national vs municipal frame to be recorded with the act

* **6000 triage (pass 7)**: minor: no other national tax recorded by the registry; to confirm against the country's list of taxes

* **6000 not levied (cited, gap pass, grade B)**: OECD Revenue Statistics detailed table (sdmx.oecd.org, OECD.CTP.TPS DSD_REV_OECD@DF_REVGRC v2.0, fetched 2026-11-22 with a plain research user-agent, copy `tools/in_gap2/oecd/GRC.csv`, SHA256SUMS; general government S13; 2025 not yet published): heading 6000 total 0 in 2021-2024; the stamp duties (χαρτόσημο) are booked by the OECD under other headings, not 6000: the OECD books no revenue under heading 6000 in any of 2021-2024 (guide § 85: taxes on bases other than those of 1000-5000); the stamp duties (χαρτόσημο) are booked by the OECD under other headings, not 6000 (OECD Revenue Statistics 2021-2024 (2025 not yet published); no 6000 tax known in the national law read)
-/

namespace GrGlobal.Other
open TaxKernel TaxKernel.Global

/-! Vehicle transfer fee (2 Dec 2026). Ν. 2873/2000 (ΦΕΚ 285 Α΄) άρθρο 27, as set out in the National Registry of
Administrative Procedures (mitos.gov.gr, «Μεταβίβαση άδειας κυκλοφορίας ενάριθμου επιβατηγού αυτοκινήτου ή
μοτοσικλέτας, ιδιωτικής χρήσης», last updated 10.11.2026): «για επιβατικά ΙΧ και μοτοσικλέτες κάθε κατηγορίας και
χρήσης: Κατηγορία Α (έως 400κε), €30, Β (401-800) €45, Γ (801-1300) €60, Δ (1301-1600) €90, Ε (1601-1900) €120,
ΣΤ (1901-2500) €145, Ζ (2501 και πάνω) €205». Booked for a `purchases` record of kind vehicle that gives
`engineCcm` (a car or a motorcycle; the buyer pays). The fee for the new licence (75 € for a car, 9 € for a
motorcycle), lorries, buses and the Cyclades levy are not booked; a vehicle with no engine capacity (electric) is
not charged here. -/
def transferFeeOfCcm (ccm : Int) : Int :=
  if ccm ≤ 400 then 30 else if ccm ≤ 800 then 45 else if ccm ≤ 1300 then 60 else if ccm ≤ 1600 then 90
  else if ccm ≤ 1900 then 120 else if ccm ≤ 2500 then 145 else 205

def vehicleTransferCharges (g : CanonGlobal) : List Charge :=
  let js := (TaxKernel.K.«purchases».arr g.raw).toList
  g.purchases.zipIdx.filterMap fun (p, i) =>
    let j := js.getD i Lean.Json.null
    let ccm := (j.getObjValAs? Int "engineCcm").toOption.getD ((j.getObjValAs? Int "engineCc").toOption.getD 0)
    let kind := (j.getObjValAs? String "vehicleKind").toOption.getD "car"
    if p.kind != .vehicle || ccm ≤ 0 || !(kind == "car" || kind == "motorcycle") then none else
    some (flatCharge .transactions "Τέλος μεταβίβασης οχήματος" (transferFeeOfCcm ccm) (event := s!"purchase {i + 1}")
      (base := p.price) (statute := "Ν. 2873/2000 άρθρο 27 (τέλος μεταβίβασης επιβατικών ΙΧ και μοτοσικλετών κατά κυβισμό)"))

def vehicleTransferF : Family :=
  { name := "4400 Τέλος μεταβίβασης οχήματος", covers := [.transactions], run := fun _ g _ => vehicleTransferCharges g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard transferFeeOfCcm 1400 == 90
#guard transferFeeOfCcm 2501 == 205

def families : List Family := [vehicleTransferF]

def absent : List Absent :=
  [{ oecd := .other, why := "the OECD books no revenue under heading 6000 in any of 2021-2024 (guide § 85: taxes on bases other than those of 1000-5000); the stamp duties (χαρτόσημο) are booked by the OECD under other headings, not 6000" }]

def notes : List String := ["GR 6000 gap pass: not levied (cited, B)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  []


end GrGlobal.Other
