import R4Common

/-! # DJ 2025: Property (P3-P7; generated from specs/pkgs/dj.json)

Contribution foncière sur les propriétés bâties (10 / 18 / 25 % of rent or rental value less 20 %) (CGI (refonte, Loi n° 42/AN/08/6ème L, journalofficiel.dj text) art. 137-144; later finance laws not read (flag) [text version: the 2008 refonte (Loi n° 42/AN/08/6ème L) as published on journalofficiel.dj, without later finance laws (flag)]): art. 142: base = annual rents for let property, rental value otherwise, 'Il est appliqué un abattement de 20 % sur cette base imposable'; art. 144: 'de 0 à 1.120.000 FD : 10 % de 1.120.001 à 3.840.000 FD : 18 % au delà de 3.840.000 FD : 25 %' (read as marginal bands, flag); art. 140: no exemption for an owner-occupied home.

Droit d’enregistrement on sales of immovables (3 %) (CGI art.499 as amended by Loi2018-005/AN/18/8ème L arts.2-3: droits de3%; art.500 repealed by art.4; official eJO12April2018; LF2025/2026 read, no new ordinary rate): Article2: «Les Droits d’enregistrement de10% sont réduits aux taux proportionnels de3%.» Article3: «Sont soumises au droit de3%, les ventes d’immeubles et de droits immobiliers de toute nature». Article4: «Les dispositions de l’article500 sont abrogées.» Ordinary sale only; public-housing instruments (LF2025 arts.13-14) and repeat-auction exceptions need vendor/instrument facts. -/

namespace DjGlobal
open TaxKernel TaxKernel.Global

def cfpb : Family :=
  R4.propertyBandFamily "Contribution foncière sur les propriétés bâties (10 / 18 / 25 % of rent or rental value less 20 %)" [.home, .realEstate] [(1120000, 1000), (3840000, 1800)] 2500 true true "CGI (refonte, Loi n° 42/AN/08/6ème L, journalofficiel.dj text) art. 137-144; later finance laws not read (flag) [text version: the 2008 refonte (Loi n° 42/AN/08/6ème L) as published on journalofficiel.dj, without later finance laws (flag)]" (abateBp := 2000) (nilUpTo := 0)

def cfpbT : CanonGlobal := { id := "h", household := { id := "h" }, assets := [{ kind := .home, value := 0, annualValue := 1000000 }, { kind := .home, value := 0, annualValue := 5000000 }] }
#guard ((cfpb.run [] cfpbT []).map (·.due)) == [80000, 641600]

def mutImm : Family :=
  R4.transferDutyFamily "Droit d’enregistrement on sales of immovables (3 %)" 300 [.home, .realEstate, .land] "CGI art.499 as amended by Loi2018-005/AN/18/8ème L arts.2-3: droits de3%; art.500 repealed by art.4; official eJO12April2018; LF2025/2026 read, no new ordinary rate"

def mutImmT : CanonGlobal := { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 1000000 }] }
#guard ((mutImm.run [] mutImmT []).map (·.due)) == [30000]


/-- fable1, 2 Dec 2026. CGI (refonte, Loi n° 42/AN/08/6ème L, journalofficiel.dj) art. 18: "Il est établi un impôt
annuel sur l'ensemble des bénéfices réalisés par les personnes physiques ou morales qui exercent à titre habituel une
activité professionnelle non salariée"; art. 19: professional profits of natural persons; art. 56: "1) ... toute
fraction de bénéfice inférieur à 1.000 FD est négligée. 2) Le taux de l'impôt sur les bénéfices professionnels est fixé
à 25 % du bénéfice net imposable." `selfEmployment` is read as the net taxable profit. The impôt minimum forfaitaire
(arts. 57-61: 1 % of turnover, at least 120,000 FD, due when above this tax) needs the turnover and is not computed. -/
def ibpPersons : Family :=
  { name := "1100 Impôt sur les bénéfices professionnels (personnes physiques)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      (g.household.adults.zipIdx.filter fun (a, _) => a.selfEmployment > 0).map fun (a, k) =>
        charge .pit "Impôt sur les bénéfices professionnels (personnes physiques, 25 %)" a.selfEmployment
          (fun b => pos b / 1000 * 1000) (fun b => divR .down (2500 * b) BP) (event := s!"adult {k + 1}")
          (statute := "CGI art. 18, 19, 56 (1) (fraction below 1,000 FD dropped), 56 (2) (25 % of the net taxable profit); impôt minimum forfaitaire (arts. 57-61) not computed") }

#guard (ibpPersons.run [] { id := "t", household := { id := "t", adults := [{ selfEmployment := 8831250 }, { selfEmployment := 900000 }] } } []).map (·.due) == [2207750, 225000]

/-- fable1, 2 Dec 2026. CGI art. 142: "La base imposable ... est constituée : pour les biens loués, par le montant des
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

/-- fable1, 2 Dec 2026. Impôt sur les revenus des valeurs mobilières on the shareholder's side. CGI art. 90F-90L (Loi de
finances 2024, Loi n° 64/AN/23/9ème L arts. 11-17): withheld at source on distributed dividends, shareholders being
"toutes personnes physiques ou morales domiciliées ou non" (90H); "la fraction de revenus inférieurs à 1000 FDJ est
négligée" (90K); "Le taux d'imposition applicable est fixé à 5%" (90L). Art. 90G as restored by Loi n° 189/AN/25/9ème L
(27 Nov 2025) art. 7, without the former exemption below 10 million FDJ, and kept for 2026 by Loi n° 203/AN/25/9ème L
Title II ("L'ensemble des mesures de la Loi de finances rectificative 2025 demeurent de stricte application").
The household's `dividends` are read as dividends distributed by companies in Djibouti; event years from 2026 (2025:
the scope was repealed until 27 November 2025, not dated here). -/
def irvmHousehold : Family :=
  { name := "1100 Impôt sur les revenus des valeurs mobilières (dividends received)", covers := [.pit],
    run := fun _ g _ =>
      if g.entity == .company || g.household.dividends ≤ 0 || g.year < 2026 then [] else
      [charge .pit "Impôt sur les revenus des valeurs mobilières (5 %, withheld on dividends)" g.household.dividends
        (fun b => pos b / 1000 * 1000) (fun b => divR .down (500 * b) BP) (bearer := .withheld)
        (statute := "CGI art. 90F-90L (LF 2024 arts. 11-17): 5 % of distributed dividends, fraction below 1,000 FDJ dropped; art. 90G as restored by Loi 189/AN/25 art. 7, kept by Loi 203/AN/25 Title II")] }

/-- fable1, 2 Dec 2026. CGI (Loi n° 42/AN/08/6ème L) art. 491: "Sont enregistrés au taux de 2 %, les donations entre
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
