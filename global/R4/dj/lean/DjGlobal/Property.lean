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


def propertyNotes (g : CanonGlobal) : List String :=
  (if g.assets.any (fun a => a.kind == .land) then ["4100: recurrent property tax on land not modelled"] else []) ++
  (if g.assets.any (fun a => (a.kind == .home || a.kind == .realEstate) && decide (a.annualValue < 0)) then ["4100: recurrent property tax requires annual value"] else []) ++
  (if !(g.assets.isEmpty && g.transfers.isEmpty) then ["4200: net wealth tax status not established"] else [])

end DjGlobal
