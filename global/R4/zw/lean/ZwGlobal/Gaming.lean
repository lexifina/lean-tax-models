import TaxKernel.Global2.Records
import TaxKernel.Global2.MultiYear

namespace ZwGlobal.Gaming
open TaxKernel TaxKernel.Global

private def operatorRole : RecCond := .textOr TaxKernel.K.«role» ["operator"] "player"

private def operatorLevy (year : String) : RecordLevy :=
  let expanded := year == "2026"
  { list := .gambling, oecd := .goodsOther,
    tax := if expanded then "Gaming operators tax" else "Bookmakers tax",
    kinds := if expanded then ["betting", "casino", "lottery"] else ["betting"],
    conds := [operatorRole], base := .field "stakes", above := 0,
    rate := { bands := [{ rateNum := if expanded then 20 else 3 }], rateDen := 100 },
    statute := if expanded then
      "Finance Act 7/2025 ss. 9, 20, 32: Finance Act s. 22M(a); Income Tax Act s. 36L and Thirty-Sixth Schedule paras. 1 and 2 (20% of gross takings)"
    else
      "Finance (No. 2) Act 7/2024 ss. 6, 17, 25: Finance Act s. 22M(a); Income Tax Act s. 36L and Thirty-Sixth Schedule paras. 1 and 2 (3% of gross takings)" }

private def limitations (levy : RecordLevy) (g : CanonGlobal) : List String :=
  match readRecs g.raw .gambling with
  | .absent => []
  | .bad _ => levy.notes g
  | .list records =>
      let other := records.zipIdx.filterMap fun (record, index) =>
        let event := s!"gambling {index + 1}"
        if (RecCond.textOr TaxKernel.K.«role» ["player"] "player").eval .gambling record (index + 1) == .holds then
          some s!"{event}: player withholding not modelled (statutory gross winnings and payer not established)"
        else if levy.condsRes record (index + 1) == .fails then
          some s!"{event}: game or operator role outside modelled scope"
        else none
      let allocation := if g.year == 2026 && g.entity == .company && g.company.profit != 0 &&
          !(levy.charges g).isEmpty then
        ["Company income tax: final-tax gaming income is not separated from company.profit"] else []
      levy.notes g ++ other ++ allocation

private def withGaming (model : GlobalModel) : GlobalModel :=
  let levy := operatorLevy (toString model.year)
  { model with
    families := model.families ++ [recordLevyFamily "5120 Gaming operator charges" [levy]],
    unsupported := fun args g => model.unsupported args g ++ limitations levy g }

def dated (model : DatedModel) : DatedModel :=
  { model with base := withGaming model.base, years := model.years.map withGaming }

end ZwGlobal.Gaming
