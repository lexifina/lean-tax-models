import R4Common
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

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

-- provenance: property (well-formedness of the parameter record)
theorem isb_valid : TaxKernel.Global.CorpRegime.wf isb = true := by decide

def imfOf (co : Company) : R4.MinTax := { bp := if co.flags.contains "industrial" then 75 else 250 }

def ircm : Wht :=
  { name := "IRCM (retenue)", rules := [{ kind := .dividend, rateBp := 1000, statute := "CGI art. 74 (LF 2025) (10 %)" },
      { kind := .interest, rateBp := 2000, statute := "CGI 2013 (MAJ LF 2022) art. 79-81 (impôt sur le revenu des créances 20 %; 10 % only on bank deposit and current accounts)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem ircm_valid : TaxKernel.Global.Wht.wf ircm = true := by decide

/-- CGI 2013 (MAJ LF 2022) art. 47: retenue à la source on "commissions, courtages, ristournes, honoraires, vacations,
redevances, droits d'auteur ou d'inventeur ou toutes autres prestations de service" paid by a debtor established in Niger
to persons without a fixed professional installation there. O6b 2026-12-13 LAW_FIX: CGI 2025 (DGI Niger, consolidated
with LF 2025; law/ne_dgi_cgi2025_lf2025.pdf) art. 48: «Le taux de la retenue est de 20% du montant hors TVA de la
rémunération, sans abattement pour frais professionnels» (was 16 % in the 2022 update). LF 2026 (ord. 2025-44) art. 11
does not amend art. 47-48, so 20 % holds on the 2025 and 2026 keys. Conditions: payment by a Niger debtor to a person
without fixed installation: modelled via paymentsAbroad; treaty relief and the pilgrimage/transport exclusions: not
modelled. -/
def nonRes : Wht :=
  { name := "Retenue à la source (non-résidents)",
    rules := [{ kind := .royalty, rateBp := 2000, statute := "CGI 2025 art. 47-48 (20 %)" },
              { kind := .services, rateBp := 2000, statute := "CGI 2025 art. 47-48 (20 %)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem nonRes_valid : TaxKernel.Global.Wht.wf nonRes = true := by decide

/-- OWN5 2026-11-29 (LR8 REVIEW 0a3cdc72b164, the dividend part). CGI 2025 (DGI Niger, consolidated with LF 2025; held
exchange/law/NE/ne-dgi-cgi-initial-lf2025-march.pdf, impots.gouv.ne) art. 21: «Le bénéfice imposable des
personnes morales est obtenu en déduisant du bénéfice net total déterminé, comme il est dit aux articles précédents :
1) Les produits bruts des participations d'une société mère dans le capital d'une société filiale, déduction faite d'une
quote-part de 5% représentative des frais et charges», when four conditions are met, among them «les actions ou parts
d'intérêts possédées par la première société représentent au moins10% du capital de la seconde société. Ce pourcentage
s'apprécie à la date de mise en paiement des produits de participations»; otherwise «la société participante n'est
soumise à l'impôt sur les bénéfices sur lesdits produits que sur une part représentative d'au moins 40% du produit des
participations». Conditions: a stake of at least 10 % (company.participationBp), modelled; both companies SA or SARL,
seated in UEMOA and liable to the ISB, and the shares subscribed or allotted at issue and registered in the parent's
name or kept two years in registered form, not modelled (taken as met at a stake of 10 % or more; note). Dividends
received at a smaller or unknown stake: 40 % taxed, 60 % deducted. 2025 text; the 2026 key carries the 2025 rule (.same). -/
def art21Deduction (co : Company) : Int :=
  divR .down ((if 1000 ≤ co.participationBp then 9500 else 6000) * pos co.dividendsReceived) BP

def corporate : Family :=
  { name := "1200 impôt sur les bénéfices", covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      [R4.citCharge isb (imfOf g.company) { g.company with exemptIncome := g.company.exemptIncome + art21Deduction g.company }
        "CGI art. 21 1) (dividends received: 95 % deducted at a stake of 10 % or more, else 60 %), art. 27 (30 %, rounded down to 1 000 F), art. 37 (LF 2025) (IMF 2,5 %; 0,75 % industry)" (step := 1000)]
      ++ ircm.charges g.company ++ nonRes.charges g.company }

/-- OWN4 2026-11-29 (LR8 REVIEW 0a3cdc72b164). ISB on an individual's business profit. CGI 2025 (DGI Niger, consolidated
with LF 2025; held exchange/law/NE/ne-dgi-cgi-initial-lf2025-march.pdf, impots.gouv.ne, sha256 0b095d1f81970215...):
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
        let j := (TaxKernel.K.«adults».arr g.household.raw).toList.getD i Lean.Json.null
        let act := TaxKernel.K.«businessActivity».str j
        let rev := TaxKernel.K.«businessRevenue».int j
        let t := if rev > 0 then max rev a.selfEmployment else a.selfEmployment
        let liberal := ["liberal", "profession", "professional"].contains act
        if a.selfEmployment ≤ 0 && rev ≤ 0 then none
        else if t ≥ isbIndividualThreshold || liberal then
          if a.selfEmployment ≤ 0 then none else
          some (flatCharge .pit "Impôt sur les bénéfices (entreprise individuelle, régime réel)"
            (a.selfEmployment / 1000 * 1000 * 3000 / 10000) (event := s!"business adult {i + 1}")
            (base := a.selfEmployment / 1000 * 1000)
            (statute := "CGI 2025 art. 1, 2, 27 (30 %, base rounded down to 1 000 F), 197, 328"))
        else
          -- CGI 2025 arts. 197, 197 bis, 199 (tableaux M1, M2), 199 bis: impôt synthétique of an individual with a
          -- turnover below 50 000 000 F: micro enterprises (up to 30 000 000) by the table, small ones 3 % (trade) or
          -- 5 % (other) of the turnover, not below 400 000 / 450 000
          let trade := ["goods", "trade", "negoce", "négoce"].contains act
          let tab : List (Int × Int) :=
            if trade then [(1000000, 30000), (2500000, 45000), (5000000, 65000), (7500000, 90000), (10000000, 150000), (15000000, 200000), (20000000, 275000), (25000000, 325000), (30000000, 400000)]
            else [(1000000, 40000), (2500000, 60000), (5000000, 85000), (10000000, 125000), (15000000, 175000), (20000000, 250000), (25000000, 350000), (30000000, 450000)]
          let due : Int := match tab.find? (fun (hi, _) => t ≤ hi) with
            | some (_, x) => x
            | none => max (if trade then 400000 else 450000) (t * (if trade then 3 else 5) / 100)
          some (flatCharge .pit "Impôt synthétique (micro et petites entreprises)" due (event := s!"business adult {i + 1}") (base := t)
            (statute := "CGI 2025 arts. 197 (chiffre d'affaires inférieur à 50 millions), 197 bis, 199 tableaux M1 (négoce) et M2 (autres activités), 199 bis (3 % / 5 %, minimum 400 000 / 450 000); turnover = businessRevenue, else the profit; businessActivity goods = négoce, liberal = régime réel (ISB)")) }

def isbIndividualNotes (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  g.household.adults.zipIdx.filterMap fun (a, i) =>
    if 0 < a.selfEmployment && a.selfEmployment < isbIndividualThreshold then
      some s!"Business profit of adult {i + 1}: turnover below 50 m TTC: impôt synthétique (arts. 197-199 bis) on businessRevenue, else on the profit taken as turnover, table M2 unless businessActivity is goods (M1); businessActivity liberal: ISB 30 % of the profit (art. 27); transport, drinks and restaurant tariffs (art. 199 ter) not read (the ISB would be {a.selfEmployment / 1000 * 1000 * 3000 / 10000} F)"
    else if a.selfEmployment ≥ isbIndividualThreshold then
      some s!"ISB of adult {i + 1}: 30 % of the profit; the minimum tax on turnover (CGI art. 37) and the précompte credit are not computed"
    else none

def corporateNotes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["withholding: LF 2023-2024 not held (art. 48, 80 as in the 2022 update and LF 2025)",
   "IMF on gross margin (5 % / 15 %) for traders and hydrocarbon marketers: not modelled"] ++
  (if g.company.dividendsReceived > 0 then
    ["CGI art. 21 1): dividends received deducted at 95 % for a stake of at least 10 %; the other conditions (both companies SA or SARL, seated in UEMOA and liable to the ISB, shares registered or kept two years) are taken as met; below 10 % or without the stake, 60 % deducted (40 % taxed)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard R4.corpTax isb (imfOf {}) { profit := 10000999, turnover := 100000000 } 1000 == 3000000
#guard R4.corpTax isb (imfOf {}) { profit := 0, turnover := 100000000 } 1000 == 2500000

end NeGlobal
