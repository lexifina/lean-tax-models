namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Belgium (CIR 92 / WIB 92; loi du 29 juin 1981) -/

def rules25 : List Rule := [
  { key := "marriedThisYear", who := .household, name := "Imposition distincte l'année du mariage ou de la cohabitation légale",
    statute := "CIR 92 art. 126 § 2 al. 1er 1° (pour l'année du mariage ou de la déclaration de cohabitation légale, il est établi une imposition distincte au nom de chacun des conjoints; no quotient conjugal, art. 87-88); the children are attached to the first adult",
    taxable := fun h _ => if flag h "married" && flag h "marriedThisYear" then 1 else 0,
    acts := [.separate] },
  { key := "companyCarListPrice", who := .adult, name := "Avantage de toute nature: voiture de société",
    statute := "CIR 92 art. 36 § 2 (6/7 de la valeur catalogue fois le coefficient CO2: 5,5 % à l'émission de référence, 71 g/km essence, LPG ou gaz naturel et 59 g/km diesel en 2025, plus ou moins 0,1 % par gramme, minimum 4 %, maximum 18 %; jamais inférieur à 1.650 EUR, exercice d'imposition 2026); SPF Finances, FAQ voitures de société (version 6.03.2025); a car registered within 12 months assumed (age coefficients 94 % to 70 % not applied); the 2026 key uses the 2025 figures",
    taxable := fun a _ =>
      let p := num a "companyCarListPrice"
      let ref := if str a "carFuelType" == "diesel" then 59 else 71
      let pct := max 400 (min 1800 (550 + 10 * (num a "carCo2" - ref)))
      max 1650 (p * 6 / 7 * pct / 10000),
    acts := [.add "wages" .pit] },
  { key := "terminationPayment", who := .adult, name := "Indemnité de rupture (imposition distincte au taux moyen)",
    statute := "CIR 92 art. 31 al. 2 3° (indemnités de rupture), art. 171 5° a (imposées distinctement au taux moyen de la dernière année d'activité normale); loi du 29 juin 1981 art. 23, 38 (cotisations ONSS dues)",
    taxable := fun a _ => num a "terminationPayment", acts := [.average "Impôt sur l'indemnité de rupture", .add "wages" .ssc] },
  { key := "employerPensionContribution", who := .adult, name := "Cotisation spéciale sur les versements patronaux de pension complémentaire",
    statute := "CIR 92 art. 38 § 1 al. 1 18° (non imposables); loi du 29 juin 1981 art. 38 § 3ter (cotisation spéciale de 8,86 %)",
    taxable := fun a _ => num a "employerPensionContribution", acts := [.levy .sscEmployer .employer .social "Cotisation spéciale 8,86 %" 886] },
  { key := "childEarnings", who := .child, name := "Impôt et cotisations de l'enfant sur sa rémunération",
    statute := "CIR 92 art. 3 (habitants du Royaume), art. 31 (rémunérations des travailleurs)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__
