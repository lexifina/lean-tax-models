import R4Common

/-! # DJ 2025: Property (P3-P7; generated from specs/pkgs/dj.json)

Contribution foncière sur les propriétés bâties (10 / 18 / 25 % of rent or rental value less 20 %) (CGI (refonte, Loi n° 42/AN/08/6ème L, journalofficiel.dj text) art. 137-144; later finance laws not read (flag) [text version: the 2008 refonte (Loi n° 42/AN/08/6ème L) as published on journalofficiel.dj, without later finance laws (flag)]): art. 142: base = annual rents for let property, rental value otherwise, 'Il est appliqué un abattement de 20 % sur cette base imposable'; art. 144: 'de 0 à 1.120.000 FD : 10 % de 1.120.001 à 3.840.000 FD : 18 % au delà de 3.840.000 FD : 25 %' (read as marginal bands, flag); art. 140: no exemption for an owner-occupied home.

Droit d’enregistrement on sales of immovables (3 %) (CGI art.499 as amended by Loi2018-005/AN/18/8ème L arts.2-3: droits de3%; art.500 repealed by art.4; official eJO12April2018; LF2025/2026 read, no new ordinary rate): Article2: «Les Droits d’enregistrement de10% sont réduits aux taux proportionnels de3%.» Article3: «Sont soumises au droit de3%, les ventes d’immeubles et de droits immobiliers de toute nature». Article4: «Les dispositions de l’article500 sont abrogées.» Ordinary sale only; public-housing instruments (LF2025 arts.13-14) and repeat-auction exceptions need vendor/instrument facts. -/

namespace DjGlobal
open TaxKernel TaxKernel.Global

def cfpbTitles : Family :=
  R4.propertyBandFamily "Contribution foncière sur les propriétés bâties (10 / 18 / 25 % of rent or rental value less 20 %)" [.home, .realEstate] [(1120000, 1000), (3840000, 1800)] 2500 true true "CGI (refonte, Loi n° 42/AN/08/6ème L, journalofficiel.dj text) art. 137-144; later finance laws not read (flag) [text version: the 2008 refonte (Loi n° 42/AN/08/6ème L) as published on journalofficiel.dj, without later finance laws (flag)]" (abateBp := 2000) (nilUpTo := 0)

/-- CGI art. 142, last paragraph, as replaced by Loi de finances n° 120/AN/15/7ème L (budget 2016, journalofficiel.dj)
art. 21: «Il est appliqué un abattement de 20 % sur le cumul des loyers et valeurs locatives annuelles de l'ensemble
des titres fonciers du contribuable en considération des frais de gestion». The base is therefore the total of all
the titles of one taxpayer, and the scale of art. 144 (10 % to 1,120,000 FD, 18 % to 3,840,000 FD, 25 % above) is
applied once to it. Each title keeps its own line; a further line carries the difference between the tax on the
total and the sum of the lines. The taxpayer of a title is the asset's `person` (absent: the first adult); titles of
different persons are not pooled (art. 139: the tax is the owner's). (2 Dec 2026) -/
def cfpbCumul (g : CanonGlobal) : List Charge :=
  let raw := arrField g.raw "assets"
  let sel := g.assets.zipIdx.filter (fun (a, _) => (a.kind == .home || a.kind == .realEstate) && decide (a.annualValue ≥ 0))
  let ts := sel.map (fun (a, i) => (intField (raw.getD i Lean.Json.null) "person", R4.propertyBandBase true 2000 a))
  let duty := fun (y : Int) => R4.bandDuty [(1120000, 1000), (3840000, 1800)] 2500 true 0 y
  let owners := (ts.map (·.1)).eraseDups
  owners.filterMap fun o =>
    let mine := (ts.filter (·.1 == o)).map (·.2)
    let adj := duty (isum mine) - isum (mine.map duty)
    if mine.length < 2 || adj == 0 then none else
    some (flatCharge .propertyRecurrent "Contribution foncière sur les propriétés bâties: cumul des titres fonciers du contribuable" adj
      (event := s!"owner {o + 1}") (level := .local) (base := isum mine)
      (statute := "CGI art. 142 dernier paragraphe (Loi de finances n° 120/AN/15 art. 21: abattement de 20 % sur le cumul de l'ensemble des titres fonciers du contribuable), art. 144: the scale applied once to the total of the owner's titles"))

def cfpb : Family :=
  { cfpbTitles with run := fun args g prev => cfpbTitles.run args g prev ++ cfpbCumul g }

def cfpbT : CanonGlobal := { id := "h", household := { id := "h" }, assets := [{ kind := .home, value := 0, annualValue := 1000000 }, { kind := .home, value := 0, annualValue := 5000000 }] }
-- two titles of one owner, 1,000,000 + 5,000,000: base 4,800,000 -> 112,000 + 489,600 + 240,000 = 841,600 in all (art. 142 as amended in 2016)
#guard ((cfpb.run [] cfpbT []).map (·.due)) == [80000, 641600, 120000]

def mutImm : Family :=
  R4.transferDutyFamily "Droit d’enregistrement on sales of immovables (3 %)" 300 [.home, .realEstate, .land] "CGI art.499 as amended by Loi2018-005/AN/18/8ème L arts.2-3: droits de3%; art.500 repealed by art.4; official eJO12April2018; LF2025/2026 read, no new ordinary rate"

def mutImmT : CanonGlobal := { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 1000000 }] }
#guard ((mutImm.run [] mutImmT []).map (·.due)) == [30000]


/-- model review, 2 Dec 2026. CGI (refonte, Loi n° 42/AN/08/6ème L, journalofficiel.dj) art. 18: "Il est établi un impôt
annuel sur l'ensemble des bénéfices réalisés par les personnes physiques ou morales qui exercent à titre habituel une
activité professionnelle non salariée"; art. 19: professional profits of natural persons; art. 56: "1) ... toute
fraction de bénéfice inférieur à 1.000 FD est négligée. 2) Le taux de l'impôt sur les bénéfices professionnels est fixé
à 25 % du bénéfice net imposable." `selfEmployment` is read as the net taxable profit. The impôt minimum forfaitaire
(arts. 57-61: 1 % of turnover, at least 120,000 FD, due when above this tax) needs the turnover and is not computed. -/
def djHas (j : Lean.Json) (k : String) : Bool := match j.getObjVal? k with | .ok _ => true | _ => false

/-- model review, 2 Dec 2026 (key request DJ adults[].turnover + patente; X-daaf693e, X-388e6546). CGI art. 59 (1) 1°: the
base is «le chiffre d'affaire hors TVA de l'exercice précédent»; art. 60: «1 % du chiffre d'affaire ... En aucun cas le
montant de l'impôt ne peut être inférieur à 120.000 FD»; art. 61 (1): «dû s'il est supérieur au montant de l'impôt sur
les bénéfices ou dans l'hypothèse d'un résultat déficitaire»; art. 62 (2): for a taxpayer whose contribution des
patentes is below 120.000 FD the minimum equals the patente. Adult keys `turnover` (prior-year turnover without VAT)
and `patente` (the contribution des patentes due); neither given: no minimum is computed (as before). -/
def imfOf (ra : Lean.Json) : Option Int :=
  if !(djHas ra "turnover" || djHas ra "patente") then none else
  let pat := intField ra "patente"
  some (if djHas ra "patente" && pat < 120000 then pos pat else max 120000 (pos (intField ra "turnover") / 100))

/-- model review, 2 Dec 2026 (key request DJ adults[].patenteClass; X-099c62d3, X-104ffc71). Décret n° 2013-055/PR/MTRA
(journalofficiel.dj) art. 7: «le taux de cotisation applicable au travailleur indépendant est fixé à 7%»; art. 9, table
for workers with a NIF, by patente class: 1 to 4: base 300 000 a month, 252 000 a year; 5 to 6: 250 000, 210 000;
7: 80 000, 67 200; 8: 60 000, 50 400; 9: 50 000, 42 000; 10: 25 000, 21 000. The contribution is on the theoretical base
of the class, not on the profit. Adult key `patenteClass` (1 to 10); none: no contribution (as before). -/
def patenteClassContribution (c : Int) : Int :=
  if 1 ≤ c && c ≤ 4 then 252000 else if c == 5 || c == 6 then 210000 else if c == 7 then 67200
  else if c == 8 then 50400 else if c == 9 then 42000 else if c == 10 then 21000 else 0

def ibpPersons : Family :=
  { name := "1100 Impôt sur les bénéfices professionnels (personnes physiques)", covers := [.pit, .sscSelf],
    run := fun _ g _ => if g.entity == .company then [] else
      g.household.adults.zipIdx.flatMap fun (a, k) =>
        let ra := (arrField g.household.raw "adults")[k]?.getD Lean.Json.null
        let ibp := if a.selfEmployment > 0 then divR .down (2500 * (pos a.selfEmployment / 1000 * 1000)) BP else 0
        let ibpCh := if a.selfEmployment > 0 then
          [charge .pit "Impôt sur les bénéfices professionnels (personnes physiques, 25 %)" a.selfEmployment
            (fun b => pos b / 1000 * 1000) (fun b => divR .down (2500 * b) BP) (event := s!"adult {k + 1}")
            (statute := "CGI art. 18, 19, 56 (1) (fraction below 1,000 FD dropped), 56 (2) (25 % of the net taxable profit); impôt minimum forfaitaire (arts. 57-62) compared when the adult states turnover or patente")]
          else []
        let taxCh := match imfOf ra with
          | some m => if m > ibp then
              [flatCharge .pit "Impôt minimum forfaitaire (1 % du chiffre d'affaires hors TVA de l'exercice précédent)" m
                (event := s!"adult {k + 1}") (base := pos (intField ra "turnover"))
                (statute := "CGI art. 59 (1) 1°, 60 (1 %, at least 120.000 FD), 61 (1) (due when above the impôt sur les bénéfices or on a loss), 62 (2) (the patente when it is below 120.000 FD)")]
            else ibpCh
          | none => ibpCh
        let cot := patenteClassContribution (intField ra "patenteClass")
        taxCh ++ (if cot > 0 then
          [flatCharge .sscSelf "Cotisation CNSS du travailleur indépendant (7 % de l'assiette théorique de la classe de patente)" cot
            (event := s!"adult {k + 1}") (level := .social) (base := cot * 100 / 7)
            (statute := "Décret n° 2013-055/PR/MTRA art. 7 (7 %), art. 9 (assiette par catégorie de patente)")]
          else []) }

#guard (ibpPersons.run [] { id := "t", household := { id := "t", adults := [{ selfEmployment := -720000 }] } } []).map (·.due) == []
#guard patenteClassContribution 7 == 67200 ∧ patenteClassContribution 10 == 21000 ∧ patenteClassContribution 0 == 0

#guard (ibpPersons.run [] { id := "t", household := { id := "t", adults := [{ selfEmployment := 8831250 }, { selfEmployment := 900000 }] } } []).map (·.due) == [2207750, 225000]

/-- model review, 2 Dec 2026. CGI art. 142: "La base imposable ... est constituée : pour les biens loués, par le montant des
loyers annuels ... Il est appliqué un abattement de 20 %"; art. 144: 10 % to 1,120,000 FD, 18 % to 3,840,000 FD, 25 %
above; art. 139: charged to the owner. Rents stated as the household's `rentalIncome` with no building among the assets
are the annual rents of let buildings (before: nothing was charged on them; with an asset record the family above
charges it and this one stays silent). -/
def cfpbRent : Family :=
  { name := "4100 Contribution foncière sur les propriétés bâties (rents stated as rentalIncome)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      if g.entity == .company || g.household.rentalIncome ≤ 0 ||
          g.assets.any (fun a => (a.kind == .home || a.kind == .realEstate) && decide (a.annualValue ≥ 0)) then [] else
      [charge .propertyRecurrent "Contribution foncière sur les propriétés bâties (10 / 18 / 25 % of rent less 20 %)"
        (divR .down ((BP - 2000) * g.household.rentalIncome) BP) id
        (fun y => R4.bandDuty [(1120000, 1000), (3840000, 1800)] 2500 true 0 y) (level := .local)
        (statute := "CGI art. 139, 142 (annual rents less 20 %), 144 (10 % to 1,120,000 FD, 18 % to 3,840,000 FD, 25 % above)")] }

#guard (cfpbRent.run [] { id := "t", household := { id := "t", rentalIncome := 5000000 } } []).map (·.due) == [641600]

/-- model review, 2 Dec 2026. Impôt sur les revenus des valeurs mobilières on the shareholder's side. CGI art. 90F-90L (Loi de
finances 2024, Loi n° 64/AN/23/9ème L arts. 11-17): withheld at source on distributed dividends, shareholders being
"toutes personnes physiques ou morales domiciliées ou non" (90H); "la fraction de revenus inférieurs à 1000 FDJ est
négligée" (90K); "Le taux d'imposition applicable est fixé à 5%" (90L). Art. 90G as restored by Loi n° 189/AN/25/9ème L
(27 Nov 2025) art. 7, without the former exemption below 10 million FDJ, and kept for 2026 by Loi n° 203/AN/25/9ème L
Title II ("L'ensemble des mesures de la Loi de finances rectificative 2025 demeurent de stricte application").
The household's `dividends` and its dividend records not marked foreign are read as dividends distributed by
companies in Djibouti; event years from 2026 (2025: the scope was repealed until 27 November 2025, not dated here). -/
def irvmBase (g : CanonGlobal) : Int :=
  pos g.household.dividends + pos (isum ((g.incomes.filter (fun x => x.kind == .dividend && !x.foreign)).map (·.amount)))

def irvmHousehold : Family :=
  { name := "1100 Impôt sur les revenus des valeurs mobilières (dividends received)", covers := [.pit],
    run := fun _ g _ =>
      if g.entity == .company || irvmBase g ≤ 0 || g.year < 2026 then [] else
      [charge .pit "Impôt sur les revenus des valeurs mobilières (5 %, withheld on dividends)" (irvmBase g)
        (fun b => pos b / 1000 * 1000) (fun b => divR .down (500 * b) BP) (bearer := .withheld)
        (statute := "CGI art. 90F-90L (LF 2024 arts. 11-17): 5 % of distributed dividends, fraction below 1,000 FDJ dropped; art. 90G as restored by Loi 189/AN/25 art. 7, kept by Loi 203/AN/25 Title II")] }

/-- model review, 3 Dec 2026. Impôt sur les plus-values on securities. CGI art. 63 as amended by the Loi de finances 2016
(Loi n° 120/AN/15) art. 10: the tax "s'applique à la plus-value immobilière ainsi qu'à la plus-value des valeurs
mobilières"; art. 64 (same law, art. 11): "La plus-value nette réalisée à l'occasion de la cession de titres sociaux";
art. 66 5°: exempt "les personnes dont la plus-value nette imposable ne dépasse pas 100.000 FD par an"; art. 67 a):
"toute fraction de la plus-value inférieure à 1.000 FD est négligée"; art. 67 b) as rewritten by the Loi de finances
2022 (Loi n° 142/AN/21) art. 16: "Le taux de l'impôt est fixé à 10% de la plus-value nette pour la première cession";
art. 68: the gain is the sale price less selling costs less the acquisition price. Kept for 2026 by Loi n° 203/AN/25
Title II. The household's `capitalGains` is read as the year's net gain on company shares, first transfer. -/
def plusValueTitres : Family :=
  { name := "1100 Impôt sur les plus-values (titres sociaux)", covers := [.pit],
    run := fun _ g _ =>
      -- the year's net gain: the household figure plus the gains less losses of the share disposals on the line
      let net := pos g.household.capitalGains + pos ((g.disposals.filter (·.kind.isShares)).foldl (fun s d => s + d.gain) 0)
      if g.entity == .company || net ≤ 100000 then [] else
      [charge .pit "Impôt sur les plus-values (10 %, première cession)" net
        (fun b => pos b / 1000 * 1000) (fun b => divR .down (1000 * b) BP)
        (statute := "CGI arts. 63-64 (LF 2016 arts. 10-11: cession de titres sociaux), 66 5° (net gain of 100,000 FD a year or less exempt), 67 a) (fraction below 1,000 FD dropped), 67 b) (LF 2022 art. 16: 10 % of the net gain, first transfer), 68")] }

#guard (plusValueTitres.run [] { id := "t", household := { id := "t", capitalGains := 3473438 } } []).map (·.due) == [347300]

/-- model review, 2 Dec 2026. CGI (Loi n° 42/AN/08/6ème L) art. 491: "Sont enregistrés au taux de 2 %, les donations entre
vifs de biens meubles et immeubles et les droits de mutation par décès des mêmes biens." No allowance and no scale by
relationship (art. 492 exempts only estates of 1,000 FD or less and certain military deaths: not modelled). -/
def donSucc : Family :=
  R4.estateBandFamily "Droits d'enregistrement on gifts inter vivos and transfers on death (2 %)" [] ([], 200) [] 0 false
    "CGI art. 491: donations entre vifs de biens meubles et immeubles et droits de mutation par décès, 2 %"

#guard ((donSucc.run [] { id := "h", household := { id := "h" }, transfers := [{ kind := .gift, value := 18000000, relation := .unrelated }, { kind := .inheritance, value := 1800000, relation := .child }] } []).map (·.due)) == [360000, 36000]

def propertyNotes (g : CanonGlobal) : List String :=
  (if g.assets.any (fun a => a.kind == .land) then ["4100: recurrent property tax on land not modelled"] else []) ++
  (if g.assets.any (fun a => (a.kind == .home || a.kind == .realEstate) && decide (a.annualValue < 0)) then ["4100: recurrent property tax requires annual value"] else []) ++
  (if !(g.assets.isEmpty && g.transfers.isEmpty) then ["4200: net wealth tax status not established"] else [])

end DjGlobal
