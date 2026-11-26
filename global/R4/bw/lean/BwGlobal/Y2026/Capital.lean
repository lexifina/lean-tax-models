import BwGlobal.Capital
import TaxKernel.Global2.MultiYear

/-! # Botswana 2026: withholding tax on dividends received by residents (1100)

Income Tax Act, 2026 Sched. 1 para 7 (a): resident withholding on dividends 10 % from
1 July 2026 (Cap. 52:01: 15 %). A dividend line dated before 2026-07-01 keeps 15 %; a line from that date, or
undated (the kernel's default event date is 1 July), is taxed at 10 %. -/

namespace BwGlobal.Y2026
open TaxKernel TaxKernel.Global

def divWht10 : Family :=
  R4.finalWhtFamily .dividend "Withholding tax on dividends received by residents (10 %, final)" 1000
    "Income Tax Act, 2026 Sched. 1 para 7 (a) (10 % from 2026-07-01)"

def divWht26 : Family :=
  { BwGlobal.divWht with
    run := fun a g p => if eventDate g < "2026-07-01" then BwGlobal.divWht.run a g p else divWht10.run a g p }

def capitalFamilies26 : List Family := [divWht26]

/- 1 000 000 of dividends: 100 000 from July (or undated), 150 000 before. -/
#guard ((divWht26.run [] { BwGlobal.divWhtT with year := 2026 } []).map (·.due)) == [100000]
#guard ((divWht26.run [] { BwGlobal.divWhtT with year := 2026, raw := Lean.Json.mkObj [("date", "2026-03-01")] } []).map (·.due)) == [150000]

end BwGlobal.Y2026
