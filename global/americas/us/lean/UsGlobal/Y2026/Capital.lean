import UsGlobal.Capital
import UsGlobal.Y2026.PitLine

/-!
# United States 2026: 1100 capital income and gains stacked on the 2026 PIT

The 2025 family stacks disposals and extra capital income on the 2025 1.x model (`pitOf`); for 2026 the same family is
stacked on the 2026 PIT (`Y2026.pitOf26`: § 1 (h) rates not amended; § 1 (j) (5) (B) maximum zero-rate and 15-percent
amounts 98,900 / 49,450 / 66,200 and 613,700 / 545,500 / 579,600, Rev. Proc. 2025-32 § 4.03). § 121 (b) ($250,000) and
§ 1222 (one year) not amended (united-states-law, Title 26 amendments 2025-01-01..2026-11-22).
-/

namespace UsGlobal.Y2026.Capital
open TaxKernel TaxKernel.Global AmerCommon UsGlobal UsGlobal.Capital

def capF : Family :=
  { name := "1100 capital income and gains (all disposals) stacked on the 1.x model", covers := [],
    run := fun args g _ =>
      if g.entity == .company then [] else
      if UsGlobal.CapitalX.isExtended g then UsGlobal.CapitalX.charges (Y2026.pitOf26 args) g (UsGlobal.CapitalX.xAdd 2026 g) "Income tax on additional capital income and gains (2026 PIT, stacked)" else
      let a := addAll g
      let tot := a.capitalGains + a.interest + a.dividends + a.rentalIncome
      if tot == 0 then [] else
      [charge .pit "Income tax on additional capital income and gains (2026 PIT, stacked)" tot id
        (fun _ => stackedTax (Y2026.pitOf26 args) g.household a) (event := "capital income")
        (statute := "26 U.S.C. §§ 1 (h) (long-term rates), 1 (j) (5) (B) (Rev. Proc. 2025-32 § 4.03), 1222 (1 year), 121 (b) ($250,000 home exclusion); 2026 PIT (stackedTax)")] }

def families : List Family := [capF]

end UsGlobal.Y2026.Capital
