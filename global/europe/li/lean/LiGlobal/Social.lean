import LiGlobal.Pit

/-!
# LI 2025: Social family not reached (incomplete)

* 2200 Employer social contributions and payroll taxes (AHVG/IVG/FAK (LI, Arbeitgeber)): tried not read (no dated employer rates with quotes in the 1.x model or fetched texts); would unlock: the act's 2025 employer rates and ceilings (official consolidation or the 1.x model's parameters with quotes)
-/

namespace LiGlobal.Social
open TaxKernel TaxKernel.Global

/-- Corrected 2 Dec 2026 (X-fed937df, X-67fe9445). Official consolidated texts on gesetze.li, read 2 Dec 2026:
AHVG Art. 41 Abs. 1 "Vom Einkommen aus selbständiger Erwerbstätigkeit wird ein Beitrag von 8.25 % erhoben, wobei das
Einkommen auf die nächsten 100 Franken abgerundet wird" (Abs. 2: under 3 000 Franken a fixed minimum contribution, not
modelled); IVG Art. 27 Abs. 4 "die Beiträge vom Einkommen aus selbständiger Erwerbstätigkeit betragen 1.35 %";
Familienzulagen Art. 46 Bst. a: 1.9 % for 2025, "2.1 % auf das bei der Alters- und Hinterlassenenversicherung
beitragspflichtige Einkommen" as amended by LGBl. 2025 Nr. 7 (2026 key); AHVG Art. 49bis and AHVV Art. 66 "Der
Verwaltungskostenbeitrag ... beträgt 5 % aller Versicherungsbeiträge". `selfEmployment` is the net Erwerb of the
income tax (LiTax: Art. 16 Abs. 2 Bst. b), taken as the contribution income; ages 18 to 64 as on the employer line. -/
def seRateBp (y : Nat) : Int := 825 + 135 + (if y ≥ 2026 then 210 else 190)

def seFamily : Family :=
  { name := "2300 AHV / IV / FAK Selbständigerwerbende", covers := [.sscSelf],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.household.adults.zipIdx.filterMap fun (a, i) =>
        if a.selfEmployment < 3000 || a.age < 18 || a.age ≥ 65 then none else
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
  (if (g.entity == .company && g.company.payroll > 0) || g.household.adults.any (fun a => 0 < a.wages) then ["2200 Employer social contributions and payroll taxes: not modelled (incomplete: not read (no dated employer rates with quotes in the 1.x model or fetched texts))"] else [])


end LiGlobal.Social
