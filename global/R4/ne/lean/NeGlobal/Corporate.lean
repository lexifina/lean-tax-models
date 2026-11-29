import R4Common

/-!
# Niger 2025: impôt sur les bénéfices (1200) and IRCM

Sources: CGI 2013 updated to the LF 2022 and the LF 2025 (ordonnance n° 2024-59).

* **ISB** art. 27: "Le taux de l'impôt sur les bénéfices est fixé à 30%, sans abattement, du bénéfice net imposable
  et arrondi au millier de francs inférieur."
* **IMF** art. 37 (LF 2025) 3.: "0,75% pour les entreprises industrielles; 2,5 % pour les autres activités; 5% pour
  les entreprises pour lesquelles l'IMF est calculé sur la marge brute …" (base: the turnover, art. 37 2.; no floor
  or cap read in the LF 2025 text).
* **IRCM** art. 74 (LF 2025): "10% pour les dividendes" (7 % for CREPMF-listed companies); "6% pour les revenus des
  obligations".
-/

namespace NeGlobal
open TaxKernel TaxKernel.Global

def isb : CorpRegime := { name := "Impôt sur les bénéfices", sched := Schedule.flat 3000 }

def imfOf (co : Company) : R4.MinTax := { bp := if co.flags.contains "industrial" then 75 else 250 }

def ircm : Wht :=
  { name := "IRCM (retenue)", rules := [{ kind := .dividend, rateBp := 1000, statute := "CGI art. 74 (LF 2025) (10 %)" },
      { kind := .interest, rateBp := 2000, statute := "CGI 2013 (MAJ LF 2022) art. 79-81 (impôt sur le revenu des créances 20 %; 10 % only on bank deposit and current accounts)" }] }

/-- CGI 2013 (MAJ LF 2022) art. 47: retenue à la source on "commissions, courtages, ristournes, honoraires, vacations,
redevances, droits d'auteur ou d'inventeur ou toutes autres prestations de service" paid by a debtor established in Niger
to persons without a fixed professional installation there; art. 48: "Le taux de la retenue est de 16 % du montant hors
TVA". LF 2025 (Ord. 2024-59) adds art. 49 ter-septies (retenue de conformité) and leaves art. 48. -/
def nonRes : Wht :=
  { name := "Retenue à la source (non-résidents)",
    rules := [{ kind := .royalty, rateBp := 1600, statute := "CGI art. 47-48 (16 %)" },
              { kind := .services, rateBp := 1600, statute := "CGI art. 47-48 (16 %)" }] }

def corporate : Family :=
  { name := "1200 impôt sur les bénéfices", covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      [R4.citCharge isb (imfOf g.company) g.company "CGI art. 27 (30 %, rounded down to 1 000 F), art. 37 (LF 2025) (IMF 2,5 %; 0,75 % industry)" (step := 1000)]
      ++ ircm.charges g.company ++ nonRes.charges g.company }

/-- OWN4 2026-11-29 (LR8 REVIEW 0a3cdc72b164). ISB on an individual's business profit. CGI 2025 (DGI Niger, consolidated
with LF 2025; impots.gouv.ne, sha256 0b095d1f81970215...):
art. 1 «Il est établi au profit du budget de l'Etat un Impôt Sur les Bénéfices (ISB) des professions commerciales, non
commerciales et autres activités lucratives»; art. 27 «Le taux de l'impôt sur les bénéfices est fixé à 30%, sans
abattement, du bénéfice net imposable et arrondi au millier de francs inférieur»; art. 197 «Est passible de l'impôt
synthétique, toute personne physique qui exerce une activité entrant dans le champ d'application de l'impôt sur les
bénéfices et qui réalise un chiffre d'affaires annuel, toutes taxes comprises, inférieur à 50 millions de francs CFA»;
art. 328: réel normal for individual businesses above 100 m of turnover and for liberal professions, réel simplifié from
50 to 100 m, impôt synthétique below 50 m (TTC). A profit of at least 50 m means a turnover of at least 50 m, so the
real regime and the ISB apply; below it the regime turns on the turnover, which the line does not give (note).
Conditions: an activity, taken from a positive selfEmployment; turnover at least 50 m, modelled through the profit
(turnover is at least the profit); the IMF minimum on turnover (art. 37), the précompte credit and liberal professions
below 50 m (réel normal), not modelled (note). 2026: the 2025 text carried (not read for 2026). -/
def isbIndividualThreshold : Int := 50000000

def isbIndividual : Family :=
  { name := "1100 impôt sur les bénéfices (entreprises individuelles)", covers := [.pit],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.household.adults.zipIdx.filterMap fun (a, i) =>
        if a.selfEmployment ≥ isbIndividualThreshold then
          some (flatCharge .pit "Impôt sur les bénéfices (entreprise individuelle, régime réel)"
            (a.selfEmployment / 1000 * 1000 * 3000 / 10000) (event := s!"business adult {i + 1}")
            (base := a.selfEmployment / 1000 * 1000)
            (statute := "CGI 2025 art. 1, 2, 27 (30 %, base rounded down to 1 000 F), 197, 328"))
        else none }

def isbIndividualNotes (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  g.household.adults.zipIdx.filterMap fun (a, i) =>
    if 0 < a.selfEmployment && a.selfEmployment < isbIndividualThreshold then
      some s!"Business profit of adult {i + 1}: the ISB (CGI art. 27, 30 %) or the impôt synthétique (art. 197, turnover below 50 m TTC) applies depending on the turnover, which is not given; not computed (the ISB would be {a.selfEmployment / 1000 * 1000 * 3000 / 10000} F)"
    else if a.selfEmployment ≥ isbIndividualThreshold then
      some s!"ISB of adult {i + 1}: 30 % of the profit; the minimum tax on turnover (CGI art. 37) and the précompte credit are not computed"
    else none

def corporateNotes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["withholding: LF 2023-2024 not held (art. 48, 80 as in the 2022 update and LF 2025)",
   "IMF on gross margin (5 % / 15 %) for traders and hydrocarbon marketers: not modelled"]

#guard R4.corpTax isb (imfOf {}) { profit := 10000999, turnover := 100000000 } 1000 == 3000000
#guard R4.corpTax isb (imfOf {}) { profit := 0, turnover := 100000000 } 1000 == 2500000

end NeGlobal
