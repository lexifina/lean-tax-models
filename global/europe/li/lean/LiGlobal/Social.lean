import LiGlobal.Pit

/-!
# LI 2025: Social family not reached (grade C)

* 2200 Employer social contributions and payroll taxes (AHVG/IVG/FAK (LI, Arbeitgeber)): tried not read in the P4 pass (no dated employer rates with quotes in the 1.x model or fetched texts); would unlock: the act's 2025 employer rates and ceilings (official consolidation or the 1.x model's payroll tables).
-/

namespace LiGlobal.Social
open TaxKernel TaxKernel.Global

/-- 2 Dec 2026 (updated 4 Dec 2026 for 2026 minimum contribution). Official consolidated texts on gesetze.li:
- AHVG (LR 831.10, https://www.gesetze.li/konso/html/1952029000, in force 1.1.2026, SHA-256 097e3069...):
  - Art. 36 Abs. 1-2 Bst. a: ages 18 to 64 (exempt until 31 Dec of year turning 17; ends month turning 65).
  - Art. 41 Abs. 1: "Vom Einkommen aus selbständiger Erwerbstätigkeit wird ein Beitrag von 8.25 % erhoben, wobei das
    Einkommen auf die nächsten 100 Franken abgerundet wird."
  - Art. 41 Abs. 2: "Beträgt das Einkommen aus selbständiger Erwerbstätigkeit weniger als 3 000 Franken im Jahr, so ist
    ein fester Beitrag in Höhe des Mindestbeitrags gemäss Art. 43 zu entrichten."
  - Art. 43 Abs. 1: "Der Beitrag der Nichterwerbstätigen beträgt mindestens 247.50 Franken (Mindestbeitrag)..."
  - Art. 49bis Abs. 2: Verwaltungskostenbeitrag up to 5 % of all insurance contributions.
- IVG (https://www.gesetze.li/konso/html/1960005000, SHA-256 5e1e6f34...) Art. 27 Abs. 4: "die Beiträge vom
  Einkommen aus selbständiger Erwerbstätigkeit betragen 1.35 % des massgebenden Einkommens." (minimum 40.50 CHF).
- FZEG (https://www.gesetze.li/konso/html/1986028000, in force 1.1.2026, LGBl. 2025 Nr. 7, SHA-256 2b413f5d...)
  Art. 46 Bst. a: 1.9 % for 2025; "2.1 % auf das bei der Alters- und Hinterlassenenversicherung beitragspflichtige
  Einkommen" from 1.1.2026 (minimum 63.00 CHF).
- AHVV (https://www.gesetze.li/konso/html/1982035000, SHA-256 0062d540...):
  - Art. 17 (Geringfügiger Nebenerwerb): "Vom Einkommen aus einer nebenberuflich ausgeübten selbständigen
    Erwerbstätigkeit, das 1 000 Franken im Kalenderjahr nicht erreicht, wird der Beitrag nur auf Verlangen des
    Versicherten erhoben."
  - Art. 66: "Der Verwaltungskostenbeitrag gemäss Art. 49bis des Gesetzes beträgt 5 % aller Versicherungsbeiträge."
- Official AHV-IV-FAK guidance (https://www.ahv.li/beitraege/selbstaendigerwerbende, 2026):
  "Beträgt das Einkommen aus selbständiger Erwerbstätigkeit weniger als 3'000 Franken im Jahr, so ist ein fester
  Beitrag von CHF 368.55 (Mindestbeitrag) im Jahr zu entrichten."
  Exact 2026 minimum: (247.50 + 40.50 + 63.00) * 1.05 = 351.00 * 1.05 = 368.55 CHF = 3000 * 11.70% * 1.05 (-> 369 CHF).
Conditions (2026):
- a.selfEmployment > 0: modelled (non-employed Art. 43 minimum contribution for selfEmployment = 0 not modelled).
- 18 <= a.age < 65: modelled (AHVG Art. 36 Abs. 1-2 Bst. a).
- Secondary self-employment (a.wages > 0) under CHF 1,000 exempt (AHVV Art. 17): modelled; insured-person election
  ("auf Verlangen") and hardship remission (AHVG Art. 44 Abs. 2) not modelled.
- Year guard g.year >= 2026: 2025 behaviour kept unchanged.
`selfEmployment` is the net Erwerb of the income tax (LiTax: Art. 16 Abs. 2 Bst. b), taken as the contribution income. -/
def seRateBp (y : Nat) : Int := 825 + 135 + (if y ≥ 2026 then 210 else 190)

def seMinDue (y : Nat) : Int :=
  divR .halfUp (3000 * seRateBp y * 105) (BP * 100)

def seFamily : Family :=
  { name := "2300 AHV / IV / FAK Selbständigerwerbende", covers := [.sscSelf],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.household.adults.zipIdx.filterMap fun (a, i) =>
        if a.age < 18 || a.age ≥ 65 then none
        else if g.year < 2026 then
          if a.selfEmployment < 3000 then none else
          some (charge .sscSelf "AHV / IV / FAK Beiträge Selbständigerwerbender (mit Verwaltungskostenbeitrag)" a.selfEmployment
            (fun x => x / 100 * 100) (fun b => divR .halfUp (b * seRateBp g.year * 105) (BP * 100))
            (event := s!"adult {i + 1}") (level := .social)
            (statute := "AHVG Art. 41 Abs. 1, 49bis; IVG Art. 27 Abs. 4; FZG/FZEG Art. 46 Bst. a; AHVV Art. 66"))
        else if a.selfEmployment ≤ 0 then none
        else if a.wages > 0 && a.selfEmployment < 1000 then none
        else if a.selfEmployment < 3000 then
          some (flatCharge .sscSelf "AHV / IV / FAK Beiträge Selbständigerwerbender (Mindestbeitrag, mit Verwaltungskostenbeitrag)"
            (seMinDue g.year)
            (event := s!"adult {i + 1}") (level := .social)
            (statute := "AHVG Art. 41 Abs. 2, 43 Abs. 1, 49bis; IVG Art. 27 Abs. 4; FZEG Art. 46 Bst. a; AHVV Art. 17, 66")
            (base := a.selfEmployment))
        else
          some (charge .sscSelf "AHV / IV / FAK Beiträge Selbständigerwerbender (mit Verwaltungskostenbeitrag)" a.selfEmployment
            (fun x => x / 100 * 100) (fun b => divR .halfUp (b * seRateBp g.year * 105) (BP * 100))
            (event := s!"adult {i + 1}") (level := .social)
            (statute := "AHVG Art. 41 Abs. 1, 49bis; IVG Art. 27 Abs. 4; FZG/FZEG Art. 46 Bst. a; AHVV Art. 66")) }

def families : List Family := [seFamily]

def absent : List Absent :=
  []

def notes : List String := []

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if (g.entity == .company && g.company.payroll > 0) || g.household.adults.any (fun a => 0 < a.wages) then ["2200 Employer social contributions and payroll taxes: not modelled (grade C: not read in the P4 pass (no dated employer rates with quotes in the 1.x model or fetched texts))"] else [])


end LiGlobal.Social
