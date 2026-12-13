import DeGlobal.Basic
import DeGlobal.Y2026.PitLine

/-! # Germany 2026: 1100 Veräußerungsgewinne stacked on the 2026 PIT

EStG § 20 (2), § 23, § 32d (1) 25 % and § 20 (9) Sparer-Pauschbetrag 1 000 unchanged in the 2026 text (research
de.json entry 2, germany-law bund/gesetze/estg at HEAD, grade A); the family prices the gains as the 2025 one does but
on the 2026 PIT (`pitLine26`: tariff 2026, Grundfreibetrag 12 348, SolZ Freigrenze 20 350 / 40 700), as PATTERN.md § 2
requires for a stacked family. -/

namespace DeGlobal.Y2026
open TaxKernel TaxKernel.Global

/-- The 2026 income tax of a household (for stacking). -/
def pitOf26 (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (pitLine26 args c.raw)

def gainsCharges26 (args : List String) (g : CanonGlobal) : List Charge :=
  let ds := g.disposals
  let abg := isum ((ds.filter isAbgeltung).map (·.gain))
  let s23 := s23Gain ds
  let st := DeGlobal.GainPrecision.stacked (fun c => pitLine26 args c.raw) (DeGlobal.GainPrecision.assessmentHousehold g)
  let tAbg := st { capitalGains := abg }
  let tBoth := st { capitalGains := abg, rentalIncome := s23 }
  [charge .pit "Einkommensteuer + SolZ auf Veräußerungsgewinne (§ 20 (2))" abg id (fun _ => tAbg)
     (event := "shares and bonds")
     (statute := "EStG § 20 (2) S. 1 Nr. 1, Nr. 7, § 32d (1); stacked on the 2026 PIT (germany-law estg at HEAD, 2026 text)"),
   charge .pit "Einkommensteuer + SolZ auf private Veräußerungsgeschäfte (§ 23)"
     (isum ((ds.filter isPrivateSale).map (·.gain))) (fun _ => s23) (fun _ => tBoth - tAbg)
     (event := "land ≤ 10 years, other ≤ 1 year")
     (statute := "EStG § 23 (1) Nr. 1, 2, (3) S. 5 (< 1 000 € exempt); 2026 tariff, stacked (germany-law estg at HEAD)")]

def capitalGains : Family :=
  { DeGlobal.capitalGains with
    run := fun args g _ => if g.entity == .company || g.disposals.isEmpty then [] else gainsCharges26 args g }

end DeGlobal.Y2026
