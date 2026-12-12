import CzGlobal.SelfSocial

/-! Reclassification of the self-employed public-health premium to OECD 2300.
The 1.x household result includes this premium in employeeSocial. The two charges
below move that amount between OECD heads and leave total tax unchanged.

Official e-Sbírka Act 592/1992 § 3a(1) "Vyměřovacím základem osoby samostatně
výdělečně činné je 50 % daňového základu"; § 3a(2) "Minimálním vyměřovacím
základem se rozumí dvanáctinásobek 50 % průměrné mzdy"; § 3a(3)(b),(c)
exceptions for concurrent employment and state insurance; § 2(1) "13,5 % z
vyměřovacího základu", § 2(2) "Pojistné se zaokrouhluje na celé koruny směrem
nahoru". 2025 held exchange/law/CZ/adj20_cz_592_1992_20250101.json.gz,
https://www.e-sbirka.gov.cz/sb/1992/592/2025-01-01,
SHA256 c6cc3d742a5c4ebe7f566f8927dcdba59409e9b4874451e9c71cf67a1d6d4286.
2025 average wage: Government Decree 282/2024 § 1(1)-(2), "43 682 Kč" and
"1,0658"; exchange/law/CZ/nv282_2025.json, https://www.e-sbirka.cz/sb/2024/282/2025-01-01,
SHA256 7607cbcc3aac1f6d7f18067ec93063e38036e5e31b288cadaacf38eee508e6bc.
Scope: one adult, standard regime, self-employment profit supplied directly, no wages.
Other arrangements stay in the 1.x total and are reported as unsupported for this classification. -/

namespace CzGlobal.SelfHealth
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
  (((CzTax.compute h).persons.head?).map (·.health)).getD 0

private def charges (args : List String) (g : CanonGlobal) : List Charge :=
  if !eligible g || g.year != 2025 then [] else
  let due := amount args g
  if due <= 0 then [] else
  [flatCharge .sscEmployee "Převod zdravotního pojistného OSVČ z 2100" (-due)
    (level := .social) (statute := "Act 592/1992 §§ 2, 3a: classification transfer"),
   flatCharge .sscSelf "Pojistné na veřejné zdravotní pojištění OSVČ" due
    (level := .social) (statute := "Act 592/1992 §§ 2, 3a; 2025")]

/-- Act 592/1992 § 3b (premium of a person with no income from employment or self-employment and not insured by
the state: 13,5 % of the minimum wage each month, § 2(1)); the amount is the model's `personalHealth3b`. -/
private def nonEmployedDue (args : List String) (g : CanonGlobal) : Int :=
  if g.entity == .company || g.year != 2025 then 0 else
  let base := _root_.parseHousehold g.household.raw
  let h := { base with year := 2025, oecd := args.contains "--oecd", june30 := args.contains "--june30", noSkolkovne := args.contains "--no-skolkovne" }
  ((CzTax.compute h).persons.map (·.personalHealth3b)).foldl (· + ·) 0

private def nonEmployedCharges (args : List String) (g : CanonGlobal) : List Charge :=
  let due := nonEmployedDue args g
  if due <= 0 then [] else
  [flatCharge .sscSelf "Pojistné na veřejné zdravotní pojištění osoby bez příjmů (§ 3b)" due
    (level := .social) (statute := "Act 592/1992 §§ 2, 3b; 2025")]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2300 self-employed public health premium", covers := [.sscSelf],
     run := fun args g prev => charges args g ++ nonEmployedCharges args g }]

def unsupported (g : CanonGlobal) : List String :=
  if g.entity == .company || eligible g then [] else
  let h := _root_.parseHousehold g.household.raw
  if h.adults.any (fun a => a.selfEmployment > 0 || a.selfReceipts > 0) then
    ["2300 public health classification: mixed employment, multiple adults, stated receipts or special regime not classified"]
  else []

end CzGlobal.SelfHealth
