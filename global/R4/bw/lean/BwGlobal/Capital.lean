import R4Common

/-! # BW 2025: Capital (P3-P7; generated from specs/pkgs/bw.json)

Income Tax (Amendment) Act 6/2021 s. 4(b), effective 1 July 2021 under SI 48/2021 para. 2,
replaces Cap. 52:01 Seventh Schedule para. 2(a): "10 per cent of each payment of dividend made to any person".
The 2025/26 resident dividend withholding rate is 10%; an older BURS page states the superseded 15%. -/

namespace BwGlobal
open TaxKernel TaxKernel.Global

def divWht : Family :=
  R4.finalWhtFamily .dividend "Withholding tax on dividends received by residents (10 %, final)" 1000 "Income Tax Act Cap. 52:01 Seventh Schedule para. 2(a), as amended by Act 6/2021 s. 4(b), SI 48/2021 para. 2: 10% from 1 July 2021"

def divWhtT : CanonGlobal := { id := "h", household := { id := "h" }, incomes := [{ kind := .dividend, amount := 1000000 }] }
#guard ((divWht.run [] divWhtT []).map (·.due)) == [100000]

def capitalNotes (g : CanonGlobal) : List String :=
  []

end BwGlobal
