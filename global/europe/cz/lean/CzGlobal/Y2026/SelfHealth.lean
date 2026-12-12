import CzGlobal.SelfHealth
import CzGlobal.Y2026.PitLine

/-! 2026 public-health-premium classification. Official e-Sbírka Act 592/1992
§ 3a(1) "50 % daňového základu" and § 2(1) "13,5 %"; § 3a(2)
"dvanáctinásobek 50 % průměrné mzdy". A separately held current 2026
publication of the indexed wage is required for minimum-base examples; this
family classifies only above that crossing. It reclassifies the existing PIT
amount without writing a new rate or indexed value. Held
exchange/law/CZ/adj20_cz_592_1992_20260101.json.gz,
https://www.e-sbirka.gov.cz/sb/1992/592/2026-01-01,
SHA256 e93b3aca2dbf4e7e936bdb4177634d8b84c1d858905e90b49e13b495773046da. -/

namespace CzGlobal.Y2026.SelfHealth
open TaxKernel TaxKernel.Global

private def eligible (g : CanonGlobal) : Bool :=
  if g.entity == .company then false else
  let h := CzTax26R.parseHousehold g.household.raw
  match h.adults with
  | [a] =>
    let avg := (CzTax26.yearP 2026).avgWage
    a.regime == .standard && a.selfEmployment > 0 && a.selfReceipts == 0 && a.wages == 0 &&
      a.selfEmployment >= 12 * avg
  | _ => false

private def amount (args : List String) (g : CanonGlobal) : Int :=
  let base := CzTax26R.parseHousehold g.household.raw
  let h := { base with year := 2026, oecd := args.contains "--oecd", june30 := args.contains "--june30", noSkolkovne := args.contains "--no-skolkovne" }
  (((CzTax26.compute h).persons.head?).map (·.health)).getD 0

private def charges (args : List String) (g : CanonGlobal) : List Charge :=
  if !eligible g || g.year != 2026 then [] else
  let due := amount args g
  if due <= 0 then [] else
  [flatCharge .sscEmployee "Převod zdravotního pojistného OSVČ z 2100" (-due)
    (level := .social) (statute := "Act 592/1992 §§ 2, 3a: classification transfer"),
   flatCharge .sscSelf "Pojistné na veřejné zdravotní pojištění OSVČ" due
    (level := .social) (statute := "Act 592/1992 §§ 2, 3a; high-base 2026 classification")]

/-- Act 592/1992 § 3b (premium of a person with no income from employment or self-employment and not insured by
the state: 13,5 % of the minimum wage each month, § 2(1)); the amount is the model's `personalHealth3b`. -/
private def nonEmployedDue (args : List String) (g : CanonGlobal) : Int :=
  if g.entity == .company || g.year != 2026 then 0 else
  let base := CzTax26R.parseHousehold g.household.raw
  let h := { base with year := 2026, oecd := args.contains "--oecd", june30 := args.contains "--june30", noSkolkovne := args.contains "--no-skolkovne" }
  ((CzTax26.compute h).persons.map (·.personalHealth3b)).foldl (· + ·) 0

private def nonEmployedCharges (args : List String) (g : CanonGlobal) : List Charge :=
  let due := nonEmployedDue args g
  if due <= 0 then [] else
  [flatCharge .sscSelf "Pojistné na veřejné zdravotní pojištění osoby bez příjmů (§ 3b)" due
    (level := .social) (statute := "Act 592/1992 §§ 2, 3b; 2026")]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2300 self-employed public health premium", covers := [.sscSelf],
     run := fun args g prev => charges args g ++ nonEmployedCharges args g }]

def unsupported (g : CanonGlobal) : List String :=
  if g.entity == .company || eligible g then [] else
  let h := CzTax26R.parseHousehold g.household.raw
  if h.adults.any (fun a => a.selfEmployment > 0 || a.selfReceipts > 0) then
    ["2300 public health classification: minimum-base 2026 or mixed/special input not classified pending indexed wage source"]
  else []

end CzGlobal.Y2026.SelfHealth
