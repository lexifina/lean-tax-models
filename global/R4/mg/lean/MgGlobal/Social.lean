import R4Common

/-! # MG 2025: Social (P3-P7; generated from specs/pkgs/mg.json)

CNaPS employer contributions (pensions, work accidents, family benefits: 13 %) (CNaPS Code de prévoyance sociale art. 37; CNaPS public SME table, régime général, 262 680 MGA from 1 March 2024 to 28 February 2026. The 2025 full-year ceiling is 8 × 262 680 × 12 = 25 217 280 MGA per worker. Existing employer rate 13%: CNaPS Droit de la sécurité sociale (2015), p. 89; a 2025 rate decree was not read.): Art. 37: « Les rémunérations dépassant huit fois la valeur du Salaire Minimum d’Embauche de la Catégorie M1 du Code du Travail ne sont retenues que pour ce montant. En cas d’embauche ou de débauche au cours d’un trimestre, le calcul des cotisations patronales et salariales se fera au prorata de la durée d’emploi. » This family applies the annual upper bound to each worker in a household and to the company total when headcount is known. Actual pay periods, statutory floors and remuneration components are not calculated here.

Inter-company medical service (OSTIE / SMIE), employer contribution (5 %) (Décret 2003-1162 art. 25, Code du travail (Loi 2024-014) arts. 179, 183, 391, and CPS art. 37; OSTIE Infos utiles adhérents (Antananarivo): general scheme 5% employer, remuneration limited to eight times M1 SME. CNaPS general SME 262 680 MGA throughout 2025; annual upper bound 25 217 280 MGA per worker.): Décret 2003-1162 art. 25: « le taux minimum est fixé par l’Etat à six pour cent (6%) dont un pour cent (l %) à la charge des Travailleurs et cinq pour cent (5%) à la charge des Employeurs »; « Les cotisations sont assises sur l'ensemble des salaires et accessoires de salaire, tels que ceux-ci sont déterminés par le Code de Prévoyance Sociale. » OSTIE, general scheme: « un plafond équivalant à huit fois le salaire minimum d’embauche en vigueur de la catégorie M1 identique à celles de la CNaPS. »

Fonds malgache de formation professionnelle (1 %) (Loi n°2017-025 (contribution financière des entreprises au développement de la formation professionnelle continue), Décret n°2018-1509 du 13 novembre 2018 and Arrêté n°911/2019 (collection from 1 January 2019), as stated on the FMFP page 'Règlement des cotisations sociales par les entreprises' (29 March 2019; copy of 2022-12-30): 1 % of the capped gross payroll, collected with the CNaPS return; the CLEISS 1 January 2026 edition gives the same 1 % (corroboration only; no amending text located: flag)): FMFP page (facts restated): under Loi n°2017-025, its Décret n°2018-1509 and Arrêté n°911/2019, firms pay 1 % of their capped gross payroll to the FMFP, quarterly from 2019, declared on the single CNaPS/FMFP return and paid to the FMFP's own accounts. -/

namespace MgGlobal
open TaxKernel TaxKernel.Global

def cnaps : Family :=
  R4.payrollCapFamily .sscEmployer "CNaPS employer contributions (pensions, work accidents, family benefits: 13 %)" 1300 (25217280) "CNaPS Code de prévoyance sociale art. 37; CNaPS public SME table, régime général, 262 680 MGA from 1 March 2024 to 28 February 2026. The 2025 full-year ceiling is 8 × 262 680 × 12 = 25 217 280 MGA per worker. Existing employer rate 13%: CNaPS Droit de la sécurité sociale (2015), p. 89; a 2025 rate decree was not read." (level := .social)

def cnapsT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 50434560, employees := 1 } }
#guard ((cnaps.run [] cnapsT []).map (·.due)) == [3278246]

def smie : Family :=
  R4.payrollCapFamily .sscEmployer "Inter-company medical service (OSTIE / SMIE), employer contribution (5 %)" 500 (25217280) "Décret 2003-1162 art. 25, Code du travail (Loi 2024-014) arts. 179, 183, 391, and CPS art. 37; OSTIE Infos utiles adhérents (Antananarivo): general scheme 5% employer, remuneration limited to eight times M1 SME. CNaPS general SME 262 680 MGA throughout 2025; annual upper bound 25 217 280 MGA per worker." (level := .social)

def smieT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 50434560, employees := 1 } }
#guard ((smie.run [] smieT []).map (·.due)) == [1260864]

def fmfp : Family :=
  R4.payrollFamily .payroll "Fonds malgache de formation professionnelle (1 %)" 100 "Loi n°2017-025 (contribution financière des entreprises au développement de la formation professionnelle continue), Décret n°2018-1509 du 13 novembre 2018 and Arrêté n°911/2019 (collection from 1 January 2019), as stated on the FMFP page 'Règlement des cotisations sociales par les entreprises' (29 March 2019; copy of 2022-12-30): 1 % of the capped gross payroll, collected with the CNaPS return; the CLEISS 1 January 2026 edition gives the same 1 % (corroboration only; no amending text located: flag)" (level := .central)

def fmfpT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1000000 } }
#guard ((fmfp.run [] fmfpT []).map (·.due)) == [10000]

def socialNotes (g : CanonGlobal) : List String :=
  []

end MgGlobal
