import R4Common

/-! # CI 2025: Social (P3-P7; generated from specs/pkgs/ci.json)

Contributions à la charge des employeurs, local staff (contribution nationale 1,2 %, taxe d'apprentissage 0,4 %, FPC 1,2 %) (CGI (DGI online edition cgici.com, V2025) art. 134 4°, 143, 146 as amended by loi n° 2024-1109 du 18 déc. 2024 (annexe fiscale 2025) art. 16-2, 16-3): art. 146: local staff: contribution employeur proprement dite '-', contribution nationale pour le développement économique, culturel et social 1,2 %, taxe d'apprentissage 0,4 %, taxe additionnelle pour la formation professionnelle continue 1,2 %, total 2,8 % (expatriate staff 12 %); art. 134 4°: local staff exempt from the contribution proprement dite.

CNPS old-age insurance, employer share (7,7 % up to the retirement ceiling) (Code de prévoyance sociale art. 23 (loi n° 99-477 du 2 août 1999); CNPS communiqué du 11 janvier 2023, citant décret n° 2022-986 du 21 décembre 2022, https://www.cnps.ci/wp-content/uploads/2023/01/NOUVEAU-PLAFOND-DES-COTISATIONS-SOCIALES-DE-LA-CNPS.pdf; plafond en vigueur à compter du 1er janvier 2023, SMIG encore 75 000 en 2025 et 2026): Art. 23: “les rémunérations dépassant un certain montant déterminé dans des conditions fixées par décret ... ne sont comptées que pour ce montant”; CNPS communiqué: “Le nouveau salaire mensuel plafond de la branche retraite s’établit à 3 375 000 FCFA”, soit 40 500 000 FCFA par an, en vigueur dès le 1er janvier 2023. Part patronale 7,7 % selon la page CNPS Employeur; le plancher individuel n’est pas calculé ici.

CNPS family benefits 5 %, maternity 0,75 % and work accidents 2 % (employer only, up to 75 000 F a month) (Code de prévoyance sociale art. 23 (loi n° 99-477 du 2 août 1999); CNPS communiqué du 11 janvier 2023, citant décret n° 2022-986 du 21 décembre 2022, https://www.cnps.ci/wp-content/uploads/2023/01/NOUVEAU-PLAFOND-DES-COTISATIONS-SOCIALES-DE-LA-CNPS.pdf; plafond des autres branches en vigueur dès le 1er janvier 2023, SMIG encore 75 000 en 2025 et 2026): Art. 23: “les rémunérations dépassant un certain montant déterminé dans des conditions fixées par décret ... ne sont comptées que pour ce montant”; CNPS communiqué: “Le nouveau salaire mensuel plafond des autres branches (Assurance Maternité, Prestations Familiales et Accidents du Travail et Maladies Professionnelles), est fixé à 75 000 FCFA”, soit 900 000 FCFA par an, en vigueur dès le 1er janvier 2023. Taux patronaux 5 %, 0,75 % et 2–5 % selon la page CNPS Employeur; le modèle prend 2 % pour les accidents, et le plancher individuel n’est pas calculé ici. -/

namespace CiGlobal
open TaxKernel TaxKernel.Global

def contribEmployeur : Family :=
  R4.payrollFamily .payroll "Contributions à la charge des employeurs, local staff (contribution nationale 1,2 %, taxe d'apprentissage 0,4 %, FPC 1,2 %)" 280 "CGI (DGI online edition cgici.com, V2025) art. 134 4°, 143, 146 as amended by loi n° 2024-1109 du 18 déc. 2024 (annexe fiscale 2025) art. 16-2, 16-3" (level := .central)

def contribEmployeurT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1000000 } }
#guard ((contribEmployeur.run [] contribEmployeurT []).map (·.due)) == [28000]

def cnpsRetraite : Family :=
  R4.payrollCapFamily .sscEmployer "CNPS old-age insurance, employer share (7,7 % up to the retirement ceiling)" 770 (40500000) "Code de prévoyance sociale art. 23 (loi n° 99-477 du 2 août 1999); CNPS communiqué du 11 janvier 2023, citant décret n° 2022-986 du 21 décembre 2022, https://www.cnps.ci/wp-content/uploads/2023/01/NOUVEAU-PLAFOND-DES-COTISATIONS-SOCIALES-DE-LA-CNPS.pdf; plafond en vigueur à compter du 1er janvier 2023, SMIG encore 75 000 en 2025 et 2026" (level := .social)

def cnpsRetraiteT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 81000000, employees := 1 } }
#guard ((cnpsRetraite.run [] cnpsRetraiteT []).map (·.due)) == [3118500]

def cnpsPfAt : Family :=
  R4.payrollCapFamily .sscEmployer "CNPS family benefits 5 %, maternity 0,75 % and work accidents 2 % (employer only, up to 75 000 F a month)" 775 (900000) "Code de prévoyance sociale art. 23 (loi n° 99-477 du 2 août 1999); CNPS communiqué du 11 janvier 2023, citant décret n° 2022-986 du 21 décembre 2022, https://www.cnps.ci/wp-content/uploads/2023/01/NOUVEAU-PLAFOND-DES-COTISATIONS-SOCIALES-DE-LA-CNPS.pdf; plafond des autres branches en vigueur dès le 1er janvier 2023, SMIG encore 75 000 en 2025 et 2026" (level := .social)

def cnpsPfAtT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1800000, employees := 1 } }
#guard ((cnpsPfAt.run [] cnpsPfAtT []).map (·.due)) == [69750]

/-- Arrêté n° 2020-065/MEPS/CAB du 16 juillet 2020, art. 4:
« Artisans 45 000 5 400 » and « Commerçants 30 000 3 600 » (monthly declared floors and corresponding contributions);
art. 5: « cent quatre-vingt mille (180.000) francs CFA » monthly ceiling;
arts. 6-7: « Le travailleur indépendant affilié déclare ... un revenu d’activité qui ne peut être
inférieur au revenu plancher de sa catégorie socioprofessionnelle. »
Décret n° 2020-308 du 4 mars 2020, art. 6:
« fixé à 12% du revenu forfaitaire mensuel déclaré par l’affilié »;
complementary retirement « fixé à 9% de l’assiette constituée par l’écart entre le revenu
du travailleur et le revenu plafond ». These provisions apply to the 2025 and 2026 keys.
The occupational category and affiliation months must be explicit. Without the declaration only the statutory minimum is booked; annual business income is distinct. -/
private def rstiAdultFacts (g : CanonGlobal) : List Lean.Json :=
  match g.household.raw.getObjVal? "adults" with
  | .ok (.arr xs) => xs.toList
  | _ => []

private def rstiCategoryFloor (a : Lean.Json) : Int :=
  let category : String :=
    match a.getObjVal? "rstiCategory" with
    | .ok (.str s) => s
    | _ => ""
  if category == "merchant" then 30000 else if category == "artisan" then 45000 else 0

private def rstiDeclarationAbsent (a : Lean.Json) : Bool :=
  match a.getObjVal? "rstiDeclaredMonthlyIncome" with
  | .error _ => true
  | _ => false

private def rstiMonthlyBase (a : Lean.Json) : Int :=
  let floor := rstiCategoryFloor a
  let declared := jInt a "rstiDeclaredMonthlyIncome"
  if floor <= 0 then 0
  else if rstiDeclarationAbsent a then floor
  else if declared >= floor then declared
  else 0

private def rstiDeclaredDue (a : Lean.Json) : Int :=
  let monthly := rstiMonthlyBase a
  let months := jInt a "rstiAffiliationMonths"
  if monthly > 0 && months >= 1 && months <= 12 then
    let capped := min monthly 180000
    let excess := pos (monthly - 180000)
    months * (divR .down (capped * 1200) BP + divR .down (excess * 900) BP)
  else 0

def rstiNeedsFacts (g : CanonGlobal) : Bool :=
  let paired := g.household.adults.zip (rstiAdultFacts g)
  paired.any (fun (adult, facts) =>
    (rstiDeclarationAbsent facts && rstiDeclaredDue facts > 0) ||
      (adult.selfEmployment != 0 && rstiDeclaredDue facts <= 0)) ||
    (g.household.adults.filter (·.selfEmployment != 0)).length > paired.length

def rstiDeclared : Family :=
  { name := "2300 Independent worker social contributions (declared category base)"
    covers := [.sscSelf]
    run := fun _ g _ =>
      if g.entity == .company then [] else
      (rstiAdultFacts g).filterMap fun a =>
        let due := rstiDeclaredDue a
        if due <= 0 then none else
          some (flatCharge .sscSelf
            (if rstiDeclarationAbsent a then "Independent worker social contributions, statutory minimum"
             else "Independent worker social contributions")
            due (event := "affiliation months") (level := .social)
            (base := rstiMonthlyBase a * jInt a "rstiAffiliationMonths")
            (statute := "Ordonnance 2019-636 art. 16; décret 2020-308 art. 6; arrêté 2020-065 arts. 4-7; merchant or artisan monthly category floor, 2025/2026")) }

def socialNotes (g : CanonGlobal) : List String :=
  []

end CiGlobal
