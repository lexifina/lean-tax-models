import DoGlobal.RealProperty

/-! # DO 2026: the Impuesto al Patrimonio Inmobiliario with the 2026 exempt amount (builder B15)

Research `y2026/research/do.json` entry 9 (reviewer R16, B): the IPI exempt amount is indexed each year: DOP 10,695,494 for 2026
(Deloitte Dominican Republic Highlights 2026, January 2026: "real estate tax is imposed on real property valued at more
than DOP 10,695,494, with a 1% rate applied on the excess"; 2025: 10,190,833); rate 1 % unchanged; Ley 30-26 (June 2026)
reports no IPI change. The transfer tax (Ley 288-04, 3 %) is the 2025 levy, unchanged (K2b's 2026 evidence kept). -/

namespace DoGlobal.Y2026
open TaxKernel TaxKernel.Global DoGlobal.RealProperty

def ipi26 : PropertyLevy :=
  ipi 10695494 "Ley 18-88 (IPI) as amended by Ley 288-04 and Ley 253-12: 1 % of the DGII value of the individual's real property above DOP 10,695,494 (2026 indexed exempt amount; Deloitte DR Highlights 2026); the sum over several properties and the exemptions (agricultural land and others) not modelled"

def levies26 : List PropertyLevy := [ipi26]

def trEvidence26 : String :=
  "; 2026: PwC WWTS Dominican Republic (reviewed 25.8.2026, after Ley 30-26): transfer tax 3 % unchanged; dominican-republic-law: no 2025-26 commit on Ley 288-04 (reviewer R12, B) (kernel maintainer K2b)"

def realProperty26 : Family :=
  let f := propertyLevyFamily name levies26 transfers
  { f with run := fun a g p => (f.run a g p).map fun ch => if ch.tax == trTax then { ch with statute := ch.statute ++ trEvidence26 } else ch }

def dues26 (g : CanonGlobal) : List Int := (realProperty26.run [] g []).map (·.due)
-- the changed exempt amount: 20,000,000: 2026 1 % of 9,304,506 = 93,045; 2025 98,091
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues26 (hh 2026 "{\"assessedValue\":20000000}") == [93045]
#guard dues (hh 2025 "{\"assessedValue\":20000000}") == [98091]
-- both sides of the moved threshold: 10,500,000 is above the 2025 exempt amount, below the 2026 one
#guard dues26 (hh 2026 "{\"assessedValue\":10500000}") == [0]
#guard dues (hh 2025 "{\"assessedValue\":10500000}") == [3091]
-- the transfer tax unchanged
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues26 (hh 2026 "{\"assessedValue\":8000000,\"transfers\":[{\"price\":10000000}]}") == [0, 300000]
#guard (propertyLevyNotes levies26 transfers (hh 2026 "")).length == 2

end DoGlobal.Y2026
