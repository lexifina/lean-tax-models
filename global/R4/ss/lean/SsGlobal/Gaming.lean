import TaxKernel.Global2.Records
import TaxKernel.Global2.MultiYear

namespace SsGlobal.Gaming
open TaxKernel TaxKernel.Global

private def withholding : RecordLevy :=
  { list := .gambling, oecd := .incomeOther, bearer := .withheld,
    tax := "Withholding on lottery and gaming winnings",
    kinds := ["lottery", "betting", "casino", "gamingMachine"],
    conds := [.textOr TaxKernel.K.«role» ["operator"] "player"], base := .field "winnings",
    rate := { bands := [{ rateNum := 20 }], rateDen := 100 },
    validFrom := some (TaxKernel.Global.CalDay.ymd 2025 1 1), validTo := some (TaxKernel.Global.CalDay.ymd 2025 7 1),
    statute := "Financial Act 2024/25 Part IV B(vii)-(viii) and Sch. 1(C), Taxation Act ss. 92(h) and 94(7): payer withholds 20% of gross winnings when paid, regardless of beneficiary residence (January-June 2025)" }

private def later : RecordLevy :=
  { withholding with
    validFrom := some (TaxKernel.Global.CalDay.ymd 2025 7 1)
    validTo := none
    unpriced := some "no enacted successor read from 1 July 2025 (grade C)" }

private def otherKinds : RecordLevy :=
  { withholding with
    kinds := ["bingo", "raffle", "promotion", "online", "other"]
    validFrom := none
    validTo := none
    unpriced := some "game type outside modelled scope (grade C)" }

private def notes (canon : CanonGlobal) : List String :=
  match readRecs canon.raw .gambling with
  | .absent => []
  | _ => recordLevyNotes [withholding, later, otherKinds] canon

private def withWithholding (model : GlobalModel) : GlobalModel :=
  let family := recordLevyFamily "Gaming winnings withholding" [withholding]
  { model with
    families := model.families ++ [{ family with covers := [] }]
    unsupported := fun args canon => model.unsupported args canon ++ notes canon }

def dated (model : DatedModel) : DatedModel :=
  { model with base := withWithholding model.base, years := model.years.map withWithholding }

private def tjG (s : String) : TaxKernel.Global.CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default

/- Financial Act 2024/25 Part IV B: the payer "shall withhold tax at the rate of 20% of the payment" (law/fa2425_ocr1-45_20261213.txt).
   Winnings paid by the operator (role operator, the payer) 1,234,567: 20 % = 246,913.4 -> 246,913. -/
-- provenance: statute (Financial Act 2024/25 Part IV B, gaming winnings withholding)
#guard ((recordLevyFamily "x" [withholding]).run [] (tjG "{\"id\":\"g1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g1\",\"adults\":[{\"age\":40}]},\"gambling\":[{\"kind\":\"lottery\",\"role\":\"operator\",\"winnings\":1234567,\"date\":\"2025-03-15\"}]}") []).map (·.due) == [246913]


end SsGlobal.Gaming
