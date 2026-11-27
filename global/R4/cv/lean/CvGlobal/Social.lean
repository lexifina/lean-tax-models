import R4Common

/-! # CV 2025: Social (P3-P7; generated from specs/pkgs/cv.json)

INPS employer contribution (16 %) (Portaria Conjunta n.º 28/2024, de 16 de julho, arts. 1, 2(1)(b), 2(2), 4, 5; B.O. I Série n.º 66 pp. 1482-1483: "a contribuição a cargo da entidade empregadora igual à 16,0% da remuneração ilíquida paga aos trabalhadores a seu cargo"; ordinary employed-worker regime, effective 17 July 2024 without an annual expiry, applies in 2025 and 2026. Held official PDF SHA256 ba7d16a4eadcb79043dd470bec6849cee239c46d5102e1fcb1a14aaeaa8259cf; https://boe.incv.cv/ (I Série 66, 16 July 2024).): Art. 2(1)(b): "a contribuição a cargo da entidade empregadora igual à 16,0% da remuneração ilíquida paga aos trabalhadores a seu cargo". Art. 2(2): ordinary regime only; self-employed and special regimes without unemployment protection are excluded. Art. 5: "entra em vigor no dia seguinte ao da sua publicação" (17 July 2024); 2025 and 2026. -/

namespace CvGlobal
open TaxKernel TaxKernel.Global

def inps : Family :=
  R4.payrollCapFamily .sscEmployer "INPS employer contribution (16 %)" 1600 (-1) "Portaria Conjunta n.º 28/2024, de 16 de julho, arts. 1, 2(1)(b), 2(2), 4, 5; B.O. I Série n.º 66 pp. 1482-1483: \"a contribuição a cargo da entidade empregadora igual à 16,0% da remuneração ilíquida paga aos trabalhadores a seu cargo\"; ordinary employed-worker regime, effective 17 July 2024 without an annual expiry, applies in 2025 and 2026. Held official PDF SHA256 ba7d16a4eadcb79043dd470bec6849cee239c46d5102e1fcb1a14aaeaa8259cf; https://boe.incv.cv/ (I Série 66, 16 July 2024)." (level := .social)

def inpsT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1000000, employees := 1 } }
#guard ((inps.run [] inpsT []).map (·.due)) == [160000]

def socialNotes (g : CanonGlobal) : List String :=
  (if (g.entity == .company || g.household.adults.any (·.wages > 0)) then ["INPS: payroll and wages represent gross contributory remuneration in the ordinary employed-worker regime; article 2(2) excludes self-employed workers and special regimes without unemployment protection, whose contribution rates are not computed here."] else [])

end CvGlobal
