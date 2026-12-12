import BwGlobal.Capital
import TaxKernel.Global2.MultiYear

/-! # Botswana 2026: withholding tax on dividends received by residents (1100)

Income Tax Act, 2026 Schedule 1 para. 7(a): resident dividend withholding 10% from 1 July 2026.
Cap. 52:01 Seventh Schedule para. 2(a), as amended by Act 6/2021 s. 4(b), SI 48/2021 para. 2,
sets 10% from 1 July 2021, including the period before 1 July 2026. -/

namespace BwGlobal.Y2026
open TaxKernel TaxKernel.Global

def divWht10 : Family :=
  R4.finalWhtFamily .dividend "Withholding tax on dividends received by residents (10 %, final)" 1000
    "Income Tax Act, 2026 Sched. 1 para 7 (a) (10 % from 2026-07-01)"

def divWht26 : Family :=
  { BwGlobal.divWht with
    run := fun a g p => if eventDate g < "2026-07-01" then BwGlobal.divWht.run a g p else divWht10.run a g p }

def capitalFamilies26 : List Family := [divWht26]

/- 1 000 000 of dividends: 100 000 in both 2026 periods. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((divWht26.run [] { BwGlobal.divWhtT with year := 2026 } []).map (·.due)) == [100000]
#guard ((divWht26.run [] { BwGlobal.divWhtT with year := 2026, raw := Lean.Json.mkObj [("date", "2026-03-01")] } []).map (·.due)) == [100000]

end BwGlobal.Y2026
