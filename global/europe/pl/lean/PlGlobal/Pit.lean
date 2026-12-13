import PlTax.Legacy
import TaxKernel.Global
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Poland: the 1.x `main` is custom (it prints its own line), so the PIT is `GlobalModel.ofLine` with the exe's own
per-line function (finding K2.0-1; DE pilot pattern). -/

namespace PlGlobal
open TaxKernel TaxKernel.Global Lean

/-- The 1.x exe's output line for one input line (its loop's body without the final `compress`). -/
def pitLine (args : List String) (j : Json) : Json :=
  let h := { _root_.parseHousehold j with fyStart := args.contains "--fy-start" }
  _root_.resultJson h (PlTax.compute h)

/-- Art. 30a ust. 7: "nie łączy się z dochodami opodatkowanymi na zasadach określonych w art. 27".
The 2025 PIT (Dz.U. 2025 poz. 163) and the separate 2026 PIT (Dz.U. 2026 poz. 592) already compute
this component in `detail.interestDividends_art30a`. Book that amount separately, taking it out of the
legacy aggregate charge so that the PIT JSON and the total income tax are preserved. -/
def pitCharges (j : Json) : List Charge :=
  let investment := TaxKernel.K.«interestDividends_art30a».int (j.getObjValD TaxKernel.K.«detail».name)
  if investment == 0 then legacyCharges j else
    (legacyCharges j).map (fun c =>
      if c.isId legacyIncomeTaxId then { c with base := c.base - investment, relieved := c.relieved - investment, gross := c.gross - investment, due := c.due - investment } else c)
    ++ [flatCharge .pit "PIT od odsetek i dywidend (art. 30a)" investment
          (event := "capital income") (statute := "ustawa o PIT art. 30a ust. 1 pkt 1-4, ust. 7")]

def base : GlobalModel :=
  { GlobalModel.ofLine "PL" "Poland" "PLN" 2025 pitLine with pitCharges := pitCharges }

/-- The 1.x income tax of a household (for stacking). -/
def pitOf (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (pitLine args c.raw)

end PlGlobal
