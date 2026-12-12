import MwGlobal.Consumption
import TaxKernel.WellFormed

/-!
# Malawi 2026: value added tax at 17.5 % (5111; builder B15)

Research `y2026/research/mw.json` entry 2 (reviewer R17, A): Value Added Tax (Amendment) (No. 2) Act 2025, Act No. 37 of
2025 s. 2 (read, `R4/fetch/mw10`): VAT Act Cap. 42:02 s. 9 "16.5" -> "17.5" from 30.12.2025. Fuels stay exempt (column 11
of the Customs and Excise (Tariffs) Order). 2026-27 Budget Policy Statement (27.2.2026) paras 136-139, from 1.4.2026:
registration threshold K25 m -> K50 m (no threshold in the model, as in 2025), VAT on digital services of foreign
suppliers, a review of the exempt list in the VAT (Amendment) Act 2026 (No. 5 of 2026, not read: listed).
-/

namespace MwGlobal.Y2026
open TaxKernel TaxKernel.Global

def vatX26 : Vat := { MwGlobal.vatX with standard := 1750 }

-- provenance: property (well-formedness of the parameter record)
theorem vatX26_valid : TaxKernel.Global.Vat.wf vatX26 = true := by decide

def vat26 : Family := R4.vatFamily vatX26 "Value Added Tax Act Cap. 42:02 s. 9 as amended by the Value Added Tax (Amendment) (No. 2) Act 2025 (Act No. 37 of 2025 s. 2, from 30.12.2025): 17.5 %; fuels exempt (column 11 of the Customs and Excise (Tariffs) Order)"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vatX26.embedded { good := .other, amount := 11750 } == 1750
#guard MwGlobal.vatX.embedded { good := .other, amount := 11650 } == 1650
#guard vatX26.embedded { good := .petrol, amount := 10000 } == 0

def vatNotes26 (g : CanonGlobal) : List String :=
  if g.consumption.isEmpty && g.company.sales.isEmpty then [] else
  ["5111 VAT (Amendment) Act 2026 (No. 5 of 2026, from 1.4.2026): changes to the exempt list not read; registration threshold K50 m from 1.4.2026 (K25 m before) not modelled"]

end MwGlobal.Y2026
