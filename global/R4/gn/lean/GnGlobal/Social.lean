import R4Common

/-! # GN 2025: Social (P3-P7; generated from specs/pkgs/gn.json)

Versement forfaitaire sur les salaires (6 %) (CGI 2021 art. 201 (LF 2025 checked; LF 2022-2024 not held)): art. 201: individuals and companies employing staff in Guinea pay 6 % of the total wages, allowances and emoluments actually paid.

CNSS employer contributions (18 % up to 2 500 000 GNF a month) (CNSS Guinée, page 'Cotisations sociales employeurs' as captured on 8 May 2025 (copy of 2025-05-08; page last modified 18 August 2023): the same ceiling, floor and rates as the held 2026 copy [text version: 2023 page as served in May 2025]): CNSS: 'Le plafond est de 2 500 000 GNF Le plancher est de 550 000 GNF ... Il représente 23 % du salaire soumis à cotisation ... Employeur 18 % Salarié 5 %' (family 6 %, work accidents 4 %, health 6,5 %, pensions 6,5 %). -/

namespace GnGlobal
open TaxKernel TaxKernel.Global

def vfRaw : Family :=
  R4.payrollFamily .payroll "Versement forfaitaire sur les salaires (6 %)" 600 "CGI 2021 art. 201 (LF 2025 checked; LF 2022-2024 not held)" (level := .central)

/-- CGI art. 201: the 6 % is on the pay « après déduction, le cas échéant, des cotisations pour les prestations
familiales »: for a household's workers the employer's family-benefit contribution (6 % of the pay up to the CNSS
ceiling of 2 500 000 GNF a month, Code de la sécurité sociale art. 34 and the CNSS schedule) is taken off the base. -/
def vf : Family :=
  { vfRaw with run := fun a g p =>
      let base := vfRaw.run a g p
      if g.entity == .company then base else
      let fam := isum (g.household.adults.map fun x => divR .down (600 * min (pos x.wages) 30000000) BP)
      let cut := divR .down (600 * fam) BP
      match base with
      | [c] =>
        let st := c.statute ++ "; art. 201: base after the employer's family-benefit contributions (6 % up to 2 500 000 GNF a month)"
        [{ c with relieved := c.relieved - fam, gross := c.gross - cut, due := c.due - cut, statute := st }]
      | _ => base }

def vfT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1000000 } }
#guard ((vf.run [] vfT []).map (·.due)) == [60000]

def cnss : Family :=
  R4.payrollCapFamily .sscEmployer "CNSS employer contributions (18 % up to 2 500 000 GNF a month)" 1800 (30000000) "CNSS Guinée, page 'Cotisations sociales employeurs' as captured on 8 May 2025 (copy of 2025-05-08; page last modified 18 August 2023): the same ceiling, floor and rates as the held 2026 copy [text version: 2023 page as served in May 2025]" (level := .social)

def cnssT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 60000000, employees := 1 } }
#guard ((cnss.run [] cnssT []).map (·.due)) == [5400000]

def socialNotes (g : CanonGlobal) : List String :=
  if g.company.payroll > 0 then ["CNSS employer contributions: estimated from aggregate payroll; individual wages and months of service are not represented"] else []

end GnGlobal
