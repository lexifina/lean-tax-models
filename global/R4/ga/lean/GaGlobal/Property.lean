import R4Common

/-! # GA 2025: Property (P3-P7; generated from specs/pkgs/ga.json)

Droit d'enregistrement (ventes d'immeubles) (CGI art. 603 (6 %; +2 % in Libreville, Port-Gentil, Owendo, Akanda)): art. 603: "Les adjudications, ventes, reventes, cessions, rétrocessions ... translatifs de propriété ou d'usufruit de biens immeubles à titre onéreux sont assujettis à un droit de 6 %. Ce taux est majoré de 2 % lorsque les biens sont situés dans les communes de Libreville ...".

Contribution foncière unique, owner's main residence (3 % of rental value less 5 %) (CGI 2025 art. 289, 292, 294 (LF 2022, LFR 2022, LF 2024, LF 2025)): art. 289: base = real rental value at 1 January; art. 292: less 5 % for wear and upkeep (not on bare land); art. 294: 3 % for built property that is the owner's main residence, 15 % in all other cases; base rounded down to the thousand.

Contribution foncière unique, other built property (15 % of rental value less 5 %) (CGI 2025 art. 289, 292, 294): art. 294: 15 % in all cases other than the owner's main residence. -/

namespace GaGlobal
open TaxKernel TaxKernel.Global

def regImm : Family :=
  R4.transferDutyFamily "Droit d'enregistrement (ventes d'immeubles)" 600 [.home, .realEstate, .land] "CGI art. 603 (6 %; +2 % in Libreville, Port-Gentil, Owendo, Akanda)"

def regImmT : CanonGlobal := { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 1000000 }] }
#guard ((regImm.run [] regImmT []).map (·.due)) == [60000]

/-- 2026: LF n°041/2025 art. 4 (CGI arts. 294 ter, 294 quater, 294 quinquies) assesses natural persons forfaitairement by property value and zone (1-4); the zone is not an input, so no 2026 figure is computed for a household (the 2025 rental-value formula is repealed for natural persons). -/
def cfuNatural2026 (f : Family) : Family :=
  { f with run := fun a g b => if g.year == 2026 && g.entity == .household then [] else f.run a g b }

def cfuHomeBase : Family :=
  R4.propertyAnnualFamily "Contribution foncière unique, owner's main residence (3 % of rental value less 5 %)" 300 [.home] "CGI 2025 art. 289, 292, 294 (LF 2022, LFR 2022, LF 2024, LF 2025)" (abateBp := 500) (floor := 0)

def cfuHome : Family := cfuNatural2026 cfuHomeBase

def cfuHomeT : CanonGlobal := { id := "h", household := { id := "h" }, assets := [{ kind := .home, value := 0, annualValue := 1000000 }, { kind := .home, value := 0, annualValue := 10000 }, { kind := .vehicle, value := 1000000 }] }
#guard ((cfuHome.run [] cfuHomeT []).map (·.due)) == [28500, 285]

def cfuOtherBase : Family :=
  R4.propertyAnnualFamily "Contribution foncière unique, other built property (15 % of rental value less 5 %)" 1500 [.realEstate] "CGI 2025 art. 289, 292, 294" (abateBp := 500) (floor := 0)

def cfuOther : Family := cfuNatural2026 cfuOtherBase

def cfuOtherT : CanonGlobal := { id := "h", household := { id := "h" }, assets := [{ kind := .realEstate, value := 0, annualValue := 1000000 }, { kind := .realEstate, value := 0, annualValue := 10000 }, { kind := .vehicle, value := 1000000 }] }
#guard ((cfuOther.run [] cfuOtherT []).map (·.due)) == [142500, 1425]

def propertyNotes (g : CanonGlobal) : List String :=
  (if g.year == 2026 && g.entity == .household && g.assets.any (fun a => a.kind == .home || a.kind == .realEstate) then ["CGI arts. 294 ter-294 quinquies (LF 2026 art. 4): 2026 contribution foncière unique of natural persons is a flat amount by value and zone; zone is not an input, so not computed"] else []) ++
  (if !(g.assets.isEmpty && g.purchases.isEmpty && g.disposals.isEmpty) then ["CGI art. 603: 6 % applied; the 2 % increase in Libreville, Port-Gentil, Owendo and Akanda not applied (purchase region not mapped)"] else [])

end GaGlobal
