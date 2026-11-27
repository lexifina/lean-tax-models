import R4Common

/-! # ST 2025: Social (P3-P7; generated from specs/pkgs/st.json)

INSS employer contribution (6 %) (REPSO (DL 19/2022, amended by DL 25/2022 and DL 7/2023), arts. 101(3), 102(1),(3)(g)-(h): employer 6% on contributory gross including qualifying holiday and other supplements; arts. 99(6)-(7), 104 monthly eligibility and minimum not applied): Art. 101(3): 'a taxa de contribuição das entidades empregadoras é de 6%'; art. 102(3)(g)-(h): 'remuneração correspondente ao período de férias', 'subsídios de Natal, de férias, de Páscoa, do 13.º mês e outros de natureza análoga'. Count qualifying pay once in annual wages or payroll. Art. 102(4)(a) excludes 'valores compensatórios pela não concessão de férias ou de dias de folga'. -/

namespace StGlobal
open TaxKernel TaxKernel.Global

def inss : Family :=
  R4.payrollCapFamily .sscEmployer "INSS employer contribution (6 %)" 600 (-1) "REPSO (DL 19/2022, amended by DL 25/2022 and DL 7/2023), arts. 101(3), 102(1),(3)(g)-(h): employer 6% on contributory gross including qualifying holiday and other supplements; arts. 99(6)-(7), 104 monthly eligibility and minimum not applied" (level := .social)

def inssT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1000000, employees := 1 } }
#guard ((inss.run [] inssT []).map (·.due)) == [60000]

def socialNotes (g : CanonGlobal) : List String :=
  []

end StGlobal
