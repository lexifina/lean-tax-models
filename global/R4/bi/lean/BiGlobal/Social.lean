import R4Common

/-! # BI: INSS employer contributions, ordinary civilian employment

Loi n° 1/011 du 29 novembre 2002, arts. 7-9 (national, Burundi).
Held official copy: owners/BI/sources/inss_regimes2002.pdf,
https://inss.gov.bi/wp-content/uploads/2026/04/LOI-n°-1011-du-29112002-portant-reorganisation-des-regimes-des-pensions-et-des-risques-professionnels-en-faveur-des-travailleurs-regis-par-le-code-du-travail-et-assimiles_.pdf
SHA256 d994188d88952b15678929cac329d5de7fca32f636d0ba4e49207be3d4c1ca04.
Art. 7: « Les cotisations dues à l’organisme sont, dans la limite d’un plafond,
assises sur l’ensemble des rémunérations »; art. 8 delegates rates;
art. 9 assigns pension shares and occupational risks to the employer.

Amounts published by INSS: https://inss.gov.bi/calcul-des-cotisations/,
page modified 2026-04-13; held owners/BI/sources/inss_calcul_metadata.json,
SHA256 629c98cd99dab6b10fba8ff72f8654fa95699938b78c4d37e462a69c30824e1c.
« son employeur (6 %) »; « plafond de 450.000 FBU dans le régime des pensions ».
« risques professionnels de 3% est entièrement à charge de l’employeur »;
« de 80.000 FB dans le régime des risques professionnels (par mois et par travailleur) ».
Annual ceilings below assume twelve equally paid months; annualisation is modelled.
The 2026 page supports these unchanged figures on the 2026 key.
The held declaration dated 20-07-2025 publishes total pension 10% and risks 3%,
but does not independently establish the 2025 employer share or ceilings;
those historical figures remain carried forward and unread for that year.
Conditions: covered civilian employment and contributory remuneration are input
scope; caps are modelled. Reimbursements must already be excluded from payroll.
Unequal monthly earnings, SMIG floor, military/police rates and deemed pay,
and allocation between multiple employers are not modelled here.
-/

namespace BiGlobal
open TaxKernel TaxKernel.Global

-- Arts. 7-9; INSS: « son employeur (6 %) », monthly pension ceiling 450.000 FBU.
def inssPension : Family :=
  R4.payrollCapFamily .sscEmployer "INSS pensions, employer contribution (6 % up to 450 000 BIF a month)" 600 (5400000) "Loi n° 1/011 du 29 novembre 2002, arts. 7-9; INSS, Calcul des Cotisations, version 2026-04-13, https://inss.gov.bi/calcul-des-cotisations/; held owners/BI/sources/inss_calcul_metadata.json, sha256 629c98cd99dab6b10fba8ff72f8654fa95699938b78c4d37e462a69c30824e1c; « son employeur (6 %) »; « plafond de 450.000 FBU dans le régime des pensions »; ordinary civilian employment; 2025 historical share and ceiling unverified" (level := .social)

def inssPensionT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 10800000, employees := 1 } }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((inssPension.run [] inssPensionT []).map (·.due)) == [324000]

-- Arts. 7-9; INSS: « risques professionnels de 3% », monthly ceiling 80.000 FB.
def inssRisks : Family :=
  R4.payrollCapFamily .sscEmployer "INSS occupational risks, employer contribution (3 % up to 80 000 BIF a month)" 300 (960000) "Loi n° 1/011 du 29 novembre 2002, arts. 7-9; INSS, Calcul des Cotisations, version 2026-04-13, https://inss.gov.bi/calcul-des-cotisations/; held owners/BI/sources/inss_calcul_metadata.json, sha256 629c98cd99dab6b10fba8ff72f8654fa95699938b78c4d37e462a69c30824e1c; « risques professionnels de 3% est entièrement à charge de l’employeur »; « de 80.000 FB ... (par mois et par travailleur) »; 2025 historical ceiling unverified" (level := .social)

def inssRisksT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1920000, employees := 1 } }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((inssRisks.run [] inssRisksT []).map (·.due)) == [28800]

def socialNotes (g : CanonGlobal) : List String :=
  []

end BiGlobal

-- B2 payroll tests: begin (expected values: arithmetic on the rate and ceiling quoted in this module, checked by the build tools; not the model's output)
-- provenance: statute (Loi n° 1/011 du 29 novembre 2002, arts. 7-9; INSS, Calcul des Cotisations, version 2026-04-13, https://inss.gov.bi/calcul-des-cotisations/; held owners/BI/sourc; rate 6 %, ceiling monthly 450 000 a month x 12 = 5,400,000 a year, quoted): 10,000 employees paid the ceiling - 1, the ceiling, the ceiling + 1 each; due = rate x min(wage, ceiling) x 10,000
#guard ((BiGlobal.inssPension.run [] ({ id := "c", entity := .company, household := { id := "c" }, company := { payroll := 53999990000, employees := 10000 } } : TaxKernel.Global.CanonGlobal) []).map (·.due)) == [3239999400]
#guard ((BiGlobal.inssPension.run [] ({ id := "c", entity := .company, household := { id := "c" }, company := { payroll := 54000000000, employees := 10000 } } : TaxKernel.Global.CanonGlobal) []).map (·.due)) == [3240000000]
#guard ((BiGlobal.inssPension.run [] ({ id := "c", entity := .company, household := { id := "c" }, company := { payroll := 54000010000, employees := 10000 } } : TaxKernel.Global.CanonGlobal) []).map (·.due)) == [3240000000]
-- provenance: statute (Loi n° 1/011 du 29 novembre 2002, arts. 7-9; INSS, Calcul des Cotisations, version 2026-04-13, https://inss.gov.bi/calcul-des-cotisations/; held owners/BI/sourc; rate 3 %, ceiling monthly 80.000 a month x 12 = 960,000 a year, quoted): 10,000 employees paid the ceiling - 1, the ceiling, the ceiling + 1 each; due = rate x min(wage, ceiling) x 10,000
#guard ((BiGlobal.inssRisks.run [] ({ id := "c", entity := .company, household := { id := "c" }, company := { payroll := 9599990000, employees := 10000 } } : TaxKernel.Global.CanonGlobal) []).map (·.due)) == [287999700]
#guard ((BiGlobal.inssRisks.run [] ({ id := "c", entity := .company, household := { id := "c" }, company := { payroll := 9600000000, employees := 10000 } } : TaxKernel.Global.CanonGlobal) []).map (·.due)) == [288000000]
#guard ((BiGlobal.inssRisks.run [] ({ id := "c", entity := .company, household := { id := "c" }, company := { payroll := 9600010000, employees := 10000 } } : TaxKernel.Global.CanonGlobal) []).map (·.due)) == [288000000]
-- B2 payroll tests: end
