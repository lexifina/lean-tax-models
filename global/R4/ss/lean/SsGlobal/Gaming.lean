import TaxKernel.Global2.Records
import TaxKernel.Global2.MultiYear

namespace SsGlobal.Gaming
open TaxKernel TaxKernel.Global

private def withholding : RecordLevy :=
  { list := .gambling, oecd := .incomeOther, bearer := .withheld,
    tax := "Withholding on lottery and gaming winnings",
    kinds := ["lottery", "betting", "casino", "gamingMachine"],
    conds := [.textOr "role" ["operator"] "player"], base := .field "winnings",
    rate := { bands := [{ rateNum := 20 }], rateDen := 100 },
    validFrom := "2025-01-01", validTo := "2025-07-01",
    statute := "Financial Act 2024/25 Part IV B(vii)-(viii) and Sch. 1(C), Taxation Act ss. 92(h) and 94(7): payer withholds 20% of gross winnings when paid, regardless of beneficiary residence (January-June 2025)" }

private def later : RecordLevy :=
  { withholding with
    validFrom := "2025-07-01"
    validTo := ""
    unpriced := some "no enacted successor read from 1 July 2025 (incomplete)" }

private def otherKinds : RecordLevy :=
  { withholding with
    kinds := ["bingo", "raffle", "promotion", "online", "other"]
    validFrom := ""
    validTo := ""
    unpriced := some "game type outside modelled scope (incomplete)" }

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

end SsGlobal.Gaming
