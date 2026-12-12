import CzGlobal.Pit
import TaxKernel.Global2

/-! Reclassification of a self-employed person's social security premium to OECD 2300.
The 1.x household result includes this premium in employeeSocial. The two charges below move
that amount between OECD heads and leave total tax unchanged.

2025 official e-Sbírka Act 589/1992 §§ 5b(1), 7(1)(e)(1), 7(3), 14(5), 15a(1),(6):
§ 5b(1) "od roku 2024 55 % daňového základu"; § 7(1)(e)(1) "29,2 %";
§ 7(3) "Pojistné se zaokrouhluje na celé koruny směrem nahoru";
§ 14(5) "35 % průměrné mzdy v roce 2025";
§ 15a(1) "čtyřicetiosminásobku průměrné mzdy".
Held: exchange/law/CZ/adj20_cz_589_1992_20250101.json.gz,
https://www.e-sbirka.gov.cz/sb/1992/589/2025-01-01, SHA256 a397cb1867622daee9ea655330ec1896879acf53d42505568efd24bdcc464724.
2025 indexed amount: Government Decree 282/2024 § 1(1)-(2) "43 682 Kč" and "1,0658";
held exchange/law/CZ/nv282_2025.json,
https://www.e-sbirka.cz/sb/2024/282/2025-01-01, SHA256 7607cbcc3aac1f6d7f18067ec93063e38036e5e31b288cadaacf38eee508e6bc.
Scope: one adult, standard regime, self-employment profit supplied directly, no wages.
Other arrangements stay in the 1.x total and are reported as unsupported for this classification. -/

namespace CzGlobal.SelfSocial
open TaxKernel TaxKernel.Global

private def eligible (g : CanonGlobal) : Bool :=
  if g.entity == .company then false else
  let h := _root_.parseHousehold g.household.raw
  match h.adults with
  | [a] => a.regime == .standard && a.selfEmployment > 0 && a.selfReceipts == 0 && a.wages == 0
  | _ => false

private def amount (args : List String) (g : CanonGlobal) : Int :=
  let base := _root_.parseHousehold g.household.raw
  let h := { base with year := 2025, oecd := args.contains "--oecd", june30 := args.contains "--june30", noSkolkovne := args.contains "--no-skolkovne" }
  (((CzTax.compute h).persons.head?).map (·.social)).getD 0

private def charges (args : List String) (g : CanonGlobal) : List Charge :=
  if !eligible g || g.year != 2025 then [] else
  let due := amount args g
  if due <= 0 then [] else
  [flatCharge .sscEmployee "Převod pojistného OSVČ z 2100" (-due)
    (level := .social) (statute := "Act 589/1992 §§ 3, 5b, 7: classification transfer"),
   flatCharge .sscSelf "Pojistné na sociální zabezpečení OSVČ" due
    (level := .social) (statute := "Act 589/1992 §§ 3, 5b, 7, 14, 15a; 2025")]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2300 self-employed social security premium", covers := [.sscSelf],
     run := fun args g prev => charges args g }]

def unsupported (g : CanonGlobal) : List String :=
  if g.entity == .company || eligible g then [] else
  let h := _root_.parseHousehold g.household.raw
  if h.adults.any (fun a => a.selfEmployment > 0 || a.selfReceipts > 0) then
    ["2300 social security classification: mixed employment, multiple adults, stated receipts or special regime not classified"]
  else []

end CzGlobal.SelfSocial
