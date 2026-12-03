import McGlobal.Model
import McGlobal.Y2026.PitLine
import TaxKernel.Global2

/-!
# MC: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| TVA | unchanged (alignment with France) | same |
| ISB, others | unknown | |
-/

namespace McGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Taxe sur la valeur ajoutée (Monaco) (13)" =>
    .same "TVA 20 % / 10 % / 5,5 % / 2,1 % unchanged for 2026 by alignment with France (1963 Franco-Monegasque convention); French item-level changes (waste collection 10 -> 5,5 % from 1.3.2026) are not items of this family Code des taxes sur le chiffre d’affaires, art. 87 I, III, 88–91 : mêmes plafonds ordinaires pour les activités continues ; OS 12.056 arts. 5 et 6 : démarrage en cours d’année non liquidé. Énergie : Code des taxes sur le chiffre d’affaires, arts. 51 et 52-0 B ; OS 11.430 du 8 août 2025, art. 2 II, « périodes débutant à compter du 1er août 2025 ». Avant cette date, 5,5 % pour les abonnements de gaz naturel combustible en réseau et d’électricité en réseau à 36 kVA au plus par abonné et site ; 20 % sur la consommation et sur les abonnements ordinaires postérieurs. Même critère de période en 2026. Code des taxes sur le chiffre d’affaires, art. 59 : « soit remboursables aux assurés sociaux soit agréés à l'usage des établissements de soins » et « médicaments soumis à l'autorisation temporaire d'utilisation », 2,10 % ; art. 53 : « destinés à l'usage de la médecine humaine et faisant l'objet d'une autorisation de mise sur le marché […] qui ne sont pas visés par l'article 59 », 10 %. Spécialités ordinaires pour les années 2025 et 2026."
  | "1200 Impôt sur les bénéfices (9)" =>
    .same "LegiMonaco consolidated ISB ordinance as captured on 8.5.2026: art. 21 (replaced by Ord. 7.174 of 24.10.2018) \"À compter du 1er janvier 2022, le taux normal est fixé à 25 %\"; no modifying ordonnance dated 2023-2026 in the text notes."
  | "4400 Droits d'enregistrement (mutations immobilières) (F2)" => .same "Loi 580, arts. 2, 12(1), 13 bis(1); lois 1.381 art. 17 et 1.548 arts. 1, 9, 18 et 30: valeur vénale, 4,75 %, minimum 50 euros; loi 1.211 art. 4. Même régime en 2025 et 2026."
  | "4300 Inheritance and gift tax (F2)" => .same "Inheritance and gift duties on property situated in Monaco, whatever the domicile of the deceased or donor (Government of Monaco Mon Service Public inheritance page captured 15.10.2025, last updated 07/03/2023, and as served 23.11.2026, last updated 30/07/2026; same table): rate by the heir's relationship, on the share received, no allowance stated: 0 % direct line and spouses, 8 % brothers and sisters, 10 % uncles, aunts, nephews and nieces, 13 % other relatives, 16 % unrelated persons. Gifts follow the same tariff (Tax in Monaco page: tax on inheritance and gifts). Loi 276 art. 1 (loi 1.481 art. 56), loi 580 art. 16; France–Monaco succession convention arts. 1–2. Classes domestiques ordinaires, précisions communes aux deux années."
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) pitEvidence26,
    families := familyYear,
    absent := [] ++ [{ oecd := .pit, why := "1100: not levied in 2025 and 2026: Monaco levies no personal income tax, so neither gains nor other income of individuals bear an 1100 tax (the 1.x model books income tax 0): Not levied in 2025 and 2026: Government of Monaco, Mon Service Public \"Tax in Monaco\" page as captured on 18.5.2025 (last updated 13/03/2023) and as served on 23.11.2026 (last updated 27/08/2026), same wording: residents other than French nationals (taxed by France under the 1963 convention) pay no income tax, and the only direct tax is the business profit tax, so gains of individuals are not taxed in Monaco." }] ++ [{ oecd := .propertyRecurrent, why := "4100: not levied in 2025 and 2026: Not levied in 2025 and 2026: Government of Monaco, Mon Service Public \"Tax in Monaco\" page as captured on 18.5.2025 (last updated 13/03/2023) and as served on 23.11.2026 (last updated 27/08/2026), same wording." }] ++ [{ oecd := .wealth, why := "4200: not levied in 2025 and 2026: Not levied in 2025 and 2026: Government of Monaco, Mon Service Public \"Tax in Monaco\" page as captured on 18.5.2025 (last updated 13/03/2023) and as served on 23.11.2026 (last updated 27/08/2026), same wording." }],
    notes := ["MC 2026: kernel 2.10.0 dated model; family statuses in McGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => McGlobal.F2Gifts10.notes26 g ++ McGlobal.Consumption.franchiseNotes g ++ McGlobal.F2Property7.notes26 g ++ McGlobal.Corporate.mcIsbNotes g ++ McGlobal.Consumption.alcoholExciseNotes g ++ McGlobal.Other.registrationNotes g ++ McGlobal.Consumption.classifiedBasketNotes g ++ McGlobal.Social.unsupported args g }

/- Contributions of a travailleur indépendant to the CAMTI and the CARTI (2 Dec 2026). Caisses Sociales de Monaco,
«Lettre d'information aux Travailleurs indépendants, CAMTI - CARTI, oct. 2026»: CAMTI «cotisation trimestrielle
... 1 128 €»; CARTI «montant de la cotisation trimestrielle» classe 1 564,84 €, classe 2 1 129,68 €, classe 3
1 694,52 €, classe 4 2 259,36 € (1 to 4 points a month); the class is chosen each 1 October; classe 1 is a «régime
dérogatoire» open at resources of a «moyenne mensuelle inférieure à 3 000 €» (Arrêté Ministériel 2026-366). Both are
fixed amounts, not a share of income. The year is taken as four quarters at the amounts called from October 2026
(the amounts of the exercice ending September 2026 are not held). Class: `adults[].mcCartiClass` (1-4); absent,
classe 1 when `selfEmployment` / 12 is under 3 000 €, otherwise classe 2 (the lowest class then open). -/
/-- The calendar year 2026 spans two social-fund years (each from 1 October): nine months at the rates of 2025-26 and
three at those of 2026-27 (3 Dec 2026, from the ministerial orders held with the model's sources). CAMTI: Arrêté
Ministériel n° 2025-580, «3,7449 % du plafond» (9 800 €: 367 € a month) and n° 2026-633, «3,76 % du plafond»
(10 000 €: 376 € a month). CARTI, lowest class: 12 % of the basic salary of the Arrêtés Ministériels n° 2025-584
(1 528 €: 183,36 € a month) and n° 2026-638 (1 569 €: 188,28 € a month); Loi n° 644 art. 10. -/
def camtiYear : Int := 9 * 367 + 3 * 376
def cartiClass (annual selected : Int) : Int :=
  if selected ≥ 1 && selected ≤ 4 then selected else if pos annual < 12 * 3000 then 1 else 2
def cartiYear (cls : Int) : Int := divR .halfUp ((3 * 55008 + 56484) * cls) 100

#guard camtiYear == 4431 ∧ cartiYear 1 == 2215 ∧ cartiYear 2 == 4430 ∧ cartiYear 4 == 8860 ∧ cartiClass 100000 0 == 2 ∧ cartiClass 20000 0 == 1 ∧ cartiClass 20000 3 == 3

def selfEmployedFamily26 : Family :=
  { name := "2300 CAMTI and CARTI contributions (travailleur indépendant)", covers := [.sscSelf],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let records := ((g.household.raw.getObjVal? "adults").bind Lean.Json.getArr?).toOption.getD #[]
      (g.household.adults.zipIdx.filterMap fun (a, i) =>
        if a.selfEmployment ≤ 0 then none else
        let sel := ((records[i]?.getD Lean.Json.null).getObjValAs? Int "mcCartiClass").toOption.getD 0
        some [charge .sscSelf "CAMTI (assurance maladie, accident et maternité des travailleurs indépendants)" a.selfEmployment pos (fun _ => camtiYear)
            (event := s!"adult {i + 1}") (level := .social)
            (statute := "CAMTI: 3,7449 % of the 9 800 € ceiling to September 2026 (A.M. 2025-580), 3,76 % of 10 000 € from October (A.M. 2026-633): 9 x 367 € + 3 x 376 €"),
          charge .sscSelf "CARTI (retraite des travailleurs indépendants)" a.selfEmployment pos (fun x => cartiYear (cartiClass x sel))
            (event := s!"adult {i + 1}") (level := .social)
            (statute := "CARTI: 12 % of the basic salary per class point (Loi 644 art. 10): 550,08 € a quarter to September 2026 (A.M. 2025-584), 564,84 € from October (A.M. 2026-638); classe 1 at resources under 3 000 € a month (A.M. 2026-366)")]).flatten }

def model : GlobalModel :=
  { McGlobal.model.forYear plan with
    families := (McGlobal.model.forYear plan).families ++ [selfEmployedFamily26],
    unsupported := fun args g => ((McGlobal.model.forYear plan).unsupported args g).filter (fun s => !s.startsWith "2300 Independent-worker contributions not computed") }

#guard (McGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end McGlobal.Y2026

namespace McGlobal
open TaxKernel TaxKernel.Global

/-- MC with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end McGlobal
