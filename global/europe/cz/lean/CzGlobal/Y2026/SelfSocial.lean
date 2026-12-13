import CzGlobal.SelfSocial
import CzGlobal.Y2026.PitLine

/-! 2026 self-employed social-security classification. The operative rate/base words are
unchanged in the held e-Sbírka Act 589/1992, version 2026-01-01:
§ 5b(1) "od roku 2024 55 % daňového základu"; § 7(1)(e)(1) "29,2 %".
The held § 14(5) says "40 % průměrné mzdy od roku 2026". A later amendment
may change that minimum, so classification is restricted to profits whose 55% base
exceeds even this held minimum. It reclassifies the existing 2026 result; it writes
no new premium amount. Held exchange/law/CZ/adj20_cz_589_1992_20260101.json.gz,
https://www.e-sbirka.gov.cz/sb/1992/589/2026-01-01, SHA256 b1bb5863629912cfaf42820de552974fccf7046a43cc1469d98e2e611d3e181f.
The average wage in the existing 2026 calculation is 48 967 Kč, published by MPSV;
held exchange/law/CZ/adj39_cz_mpsv_socialni_2026.html.gz,
https://mpsv.gov.cz/socialni-pojisteni, SHA256 c9f878c93f9980034712fe46cc17aed940011d8ebb9df71a6e707e8a75f26d4b. -/

namespace CzGlobal.Y2026.SelfSocial
open TaxKernel TaxKernel.Global

/-- ZPSZ 589/1992 Sb. § 14 odst. 5 (version 2026-01-01): "40 % průměrné mzdy od roku 2026". -/
def minBaseMainPct2026 : Int := 40
/-- ZPSZ 589/1992 Sb. § 5b odst. 1: "od roku 2024 55 % daňového základu". -/
def taxBaseSharePct : Int := 55

private def eligible (g : CanonGlobal) : Bool :=
  if g.entity == .company then false else
  let base := CzTax26R.parseHousehold g.household.raw
  let h := { base with year := 2026 }
  match h.adults with
  | [a] =>
    let avg := (CzTax26.yearP 2026).avgWage
    let oldMinimum := 12 * ((avg * minBaseMainPct2026 + 99) / 100)
    a.regime == .standard && a.selfEmployment > 0 && a.selfReceipts == 0 && a.wages == 0 &&
      (a.selfEmployment * taxBaseSharePct + 99) / 100 >= oldMinimum
  | _ => false

private def amount (args : List String) (g : CanonGlobal) : Int :=
  let base := CzTax26R.parseHousehold g.household.raw
  let h := { base with year := 2026, oecd := args.contains "--oecd", june30 := args.contains "--june30", noSkolkovne := args.contains "--no-skolkovne" }
  (((CzTax26.compute h).persons.head?).map (·.social)).getD 0

private def charges (args : List String) (g : CanonGlobal) : List Charge :=
  if !eligible g || g.year != 2026 then [] else
  let due := amount args g
  if due <= 0 then [] else
  [flatCharge .sscEmployee "Převod pojistného OSVČ z 2100" (-due)
    (level := .social) (statute := "Act 589/1992 §§ 3, 5b, 7: classification transfer"),
   flatCharge .sscSelf "Pojistné na sociální zabezpečení OSVČ" due
    (level := .social) (statute := "Act 589/1992 §§ 3, 5b, 7; high-base 2026 classification")]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2300 self-employed social security premium", covers := [.sscSelf],
     run := fun args g prev => charges args g }]

def unsupported (g : CanonGlobal) : List String :=
  if g.entity == .company || eligible g then [] else
  let h := CzTax26R.parseHousehold g.household.raw
  if h.adults.any (fun a => a.selfEmployment > 0 || a.selfReceipts > 0) then
    ["2300 social security classification: minimum-base 2026 or mixed/special input not classified pending current text"]
  else []

end CzGlobal.Y2026.SelfSocial
