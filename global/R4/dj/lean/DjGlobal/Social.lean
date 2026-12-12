import R4Common

/-! # DJ 2025 & 2026: Social — CNSS employer contributions (Régime Général)

Official sources (Journal officiel de la République de Djibouti, journalofficiel.dj):
* Arrêté n° 2015-605/PR/MTRA art. 1 (JO n° 19 du 15/10/2015; held copy `exchange/law/DJ/dj_cnss605_adj16.html`,
  SHA-256 `4d961efcb586f1d8`): "Les rémunérations mensuelles entrant en compte pour la détermination de l'assiette des
  cotisations dues à la Caisse Nationale de Sécurité Sociale, sont déplafonnées en ce qui concerne les régimes de
  retraites. Elles sont plafonnées à 400.000 FDJ pour les autres régimes." (400,000 FDJ/month = 4,800,000 FDJ/year.)
* Décret n° 2020-208/PR/MTRA art. 4 (JO n° 15 du 13/08/2020; held copy `exchange/law/DJ/dj_cnss208_adj16.html`,
  SHA-256 `2697294c5e7c38dc`): Régime Général employer rates = retraite 4 % (400 bp, uncapped) + prestations familiales
  5,5 % (550 bp) + accident de travail 1,2 % (120 bp) + assurance maladie obligatoire soins 5 % (500 bp) = 11,7 %
  (1,170 bp) capped at 400,000 FDJ/month (4,800,000 FDJ/year). Unchanged in 2025 (LFR 2025, Loi 189/AN/25) and 2026
  (LF 2026, Loi 203/AN/25).
-/

namespace DjGlobal
open TaxKernel TaxKernel.Global

def cnssName : String :=
  "CNSS employer contributions (family 5,5 %, health and work accidents 6,2 %, pensions 4 %)"

def cnssCapAnnual : Int := 4800000

def cnssStatute : String :=
  "Arrêté n° 2015-605/PR/MTRA art. 1 (JO n° 19 du 15/10/2015: retraites déplafonnées, autres régimes plafonnés à 400.000 FDJ/mois = 4.800.000 FDJ/an); Décret n° 2020-208/PR/MTRA art. 4 (JO n° 15 du 13/08/2020, Régime Général employeur: retraite 4 % déplafonnée + prestations familiales 5,5 % + accident de travail 1,2 % + assurance maladie obligatoire soins 5 % = 11,7 % plafonnés à 400.000 FDJ/mois)"

def cnssEmpDue (cap : Int) (w : Int) : Int :=
  let pw := pos w
  let capped := if cap < 0 then pw else min pw (pos cap)
  divR .down (400 * pw + 1170 * capped) BP

def cnss : Family :=
  { name := s!"{Oecd.sscEmployer.code} {cnssName}", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company then
        (if g.company.payroll ≤ 0 then [] else
          let cap := if g.company.employees ≤ 0 then -1 else cnssCapAnnual * g.company.employees
          [charge .sscEmployer cnssName g.company.payroll id (cnssEmpDue cap) (event := "payroll")
            (level := .social) (statute := cnssStatute)])
      else
        (g.household.adults.zipIdx.filter (fun (a, _) => a.wages > 0)).map fun (a, i) =>
          charge .sscEmployer cnssName a.wages id (cnssEmpDue cnssCapAnnual) (event := s!"adult {i + 1}")
            (level := .social) (bearer := .employer) (statute := cnssStatute) }

def cnssT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1000000, employees := 1 } }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((cnss.run [] cnssT []).map (·.due)) == [157000]

def socialNotes (g : CanonGlobal) : List String :=
  []

end DjGlobal
