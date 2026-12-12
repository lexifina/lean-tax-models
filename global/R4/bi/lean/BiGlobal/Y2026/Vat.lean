import BiGlobal.Consumption
import TaxKernel.WellFormed

/-!
# Burundi 2026: value added tax without communication services (5111; builder B15)

Research `y2026/research/bi.json` entry 0 (reviewer R17, A): both finance laws in force in 2026 read (official scans on
finances.gov.bi): the Loi de finances 2025/2026 modifiée (January-June 2026) and the Loi de finances 2026/2027 (from
1.7.2026). The rates of the TVA law art. 19 (18 %, 10 %) are not touched. Communication services left VAT on 1.7.2025
(LF 2025/2026 arts. 116-117, kept by the LF 2025/2026 modifiée arts. 125-126, 156 and the LF 2026/2027 arts. 132, 133, 166,
187: "la TVA ... est supprimée"): mobile calls bear a specific tax of BIF 52 a minute, SMS BIF 5 a message, mobile data
18 % of the fees and value-added services 20 %. Here: the communication line is outside VAT; the specific taxes need
minutes, messages and the data share of the line (not in the input): listed, not computed.
-/

namespace BiGlobal.Y2026
open TaxKernel TaxKernel.Global

def vatX26 : Vat :=
  { BiGlobal.vatX with
    classOf := fun gd => match gd with
      | .communication => .exempt
      | g => BiGlobal.vatX.classOf g }

-- provenance: property (well-formedness of the parameter record)
theorem vatX26_valid : TaxKernel.Global.Vat.wf vatX26 = true := by decide

def vat26 : Family := R4.vatFamily vatX26 "Loi n°1/10 du 16 novembre 2020 (TVA) art. 19 (18 %; 10 %), art. 10 (exonérations) as in 2025; communication services outside VAT since 1.7.2025 (LF 2025/2026 arts. 116-117; LF 2025/2026 modifiée arts. 125-126, 156; LF 2026/2027 arts. 132, 133, 166, 187)"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vatX26.embedded { good := .communication, amount := 11800 } == 0
#guard BiGlobal.vatX.embedded { good := .communication, amount := 11800 } == 1800
#guard vatX26.embedded { good := .other, amount := 11800 } == 1800
#guard vatX26.embedded { good := .hotels, amount := 11000 } == 1000

def vatNotes26 (g : CanonGlobal) : List String :=
  if g.consumption.any (fun s => s.good == .communication) then
    ["communication: outside VAT since 1.7.2025; the specific taxes (calls BIF 52 a minute, SMS BIF 5, mobile data 18 % of the fees, value-added services 20 %) need quantities and the data share of the line: not computed"]
  else []

end BiGlobal.Y2026
