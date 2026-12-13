import CiGlobal.Sub
import CiGlobal.Consumption
import TaxKernel.Global2

/-!
# Côte d'Ivoire 2026: domestic beer and cigarettes with a declared statutory excise base

The DGI-linked 2026 CGI at https://cgici.com/V2026/page-124.html (art. 418 III,
art. 419(1)), page-250.html (art. 1085), and page-284.html (art. 1133)
prints the cigarette excise rates as « Cigares, cigarillos, cigarettes ... 57 % »,
« Le taux de la taxe est fixé comme suit ... cigarettes ... 7 % », and
« Le taux de la taxe est fixé à 6 % ». Their combined rate is 70 %, represented
as 7000 basis points below. Article 419(1) says for locally made tobacco
« ce prix de vente ne peut être inférieur à 20 000 francs les 1 000 cigarettes ».
Article 418 I 4 prints « Bières et cidres : 17 % ». Article 419(1) includes
« bières, cidres » in the goods taxed « d'après le prix de vente sortie-usine,
à l'exclusion de la taxe sur la valeur ajoutée ». The separately held enacted
2026 fiscal annex, loi n° 2025-987 art. 26, changes the imported cigarette
floor according to customs-union linkage. This module computes the domestic
beer or cigarette case with a declared statutory base and explicitly local
origin. Cigarettes additionally require a positive count and their floor.
Missing origin and imported cases remain unsupported pending origin
classification and the distinct customs-value base.
-/

namespace CiGlobal.Y2026
open TaxKernel TaxKernel.Global

/-- CGI art. 419 3 (third paragraph) and art. 1085 3° (fifth paragraph), as rewritten by loi n° 2025-987
(annexe fiscale 2026) art. 26, in force 1 January 2026: « Cette valeur ne peut être inférieure à : - 20 000 francs
les 1000 cigarettes pour les produits fabriqués dans un Etat lié à la Côte d'Ivoire par un accord d'union
douanière ». Francs per 1 000 cigarettes; spend quantity is in thousandths of a cigarette, hence the factor
1 000 000 (= 1 000 cigarettes × 1 000) in `domesticCigaretteReady26`. -/
def cigaretteFloorPer1000Linked26 : Int := 20000

def domesticCigaretteReady26 (g : CanonGlobal) (s : Spend) (x : SpendX) (j : Lean.Json) : Bool :=
  s.good == .cigarettes && CiGlobal.CiSub.ofText x.sub == CiGlobal.CiSub.«statutoryExciseValue» &&
    readOrigin g j s == .flag false &&
    s.quantity > 0 && s.amount >= 0 &&
    s.amount * 1000000 >= s.quantity * cigaretteFloorPer1000Linked26

def domesticCigaretteCharges26 (g : CanonGlobal) : List Charge :=
  (originLines g).flatMap fun ((s, x), j, _) =>
    if domesticCigaretteReady26 g s x j then
      [charge .excise "Taxes sur les tabacs (base légale déclarée)" s.amount id
        (fun b => divR .down (b * 7000) 10000) (bearer := .consumer)
        (statute := "CGI 2026 arts. 418 III, 419(1), 1085(2)-(3), 1133(2)-(3); DGI-linked V2026 pages 124, 250, 284; enacted fiscal annex 2026 art. 26")] 
    else []

def domesticBeerReady26 (g : CanonGlobal) (s : Spend) (x : SpendX) (j : Lean.Json) : Bool :=
  s.good == .beer && CiGlobal.CiSub.ofText x.sub == CiGlobal.CiSub.«statutoryExciseValue» &&
    readOrigin g j s == .flag false && s.amount >= 0

def domesticBeerCharges26 (g : CanonGlobal) : List Charge :=
  (originLines g).flatMap fun ((s, x), j, _) =>
    if domesticBeerReady26 g s x j then
      [charge .excise "Taxe spécifique bières (base légale déclarée)" s.amount id
        (fun b => divR .down (b * 1700) 10000) (bearer := .consumer)
        (statute := "CGI 2026 arts. 418 I 4 (Bières et cidres: 17 %) and 419(1) (ex-factory price excluding VAT); DGI-linked V2026 page 124")]
    else []

def exciseFamilies26 : List Family :=
  [{ CiGlobal.excise with
      run := fun args g prior =>
        CiGlobal.excise.run args g prior ++ domesticCigaretteCharges26 g ++ domesticBeerCharges26 g }]

def exciseNotes26 (g : CanonGlobal) : List String :=
  let ls := originLines g
  (if ls.any (fun ((s, x), j, _) =>
      s.good == .cigarettes && CiGlobal.CiSub.ofText x.sub == CiGlobal.CiSub.«statutoryExciseValue» &&
      !domesticCigaretteReady26 g s x j) then
    ["5121 declared statutory cigarette base not computed: domestic cigarettes require explicit local origin, a positive stick count and a legal base meeting CGI art. 419(1); imported cigarettes require the distinct customs base and manufacturing-state customs-union class under arts. 419(3), 1085"]
  else []) ++
  (if ls.any (fun ((s, x), j, _) =>
      s.good == .beer && CiGlobal.CiSub.ofText x.sub == CiGlobal.CiSub.«statutoryExciseValue» &&
      !domesticBeerReady26 g s x j) then
    ["5121 declared statutory beer base not computed: the domestic branch requires explicit local origin and a nonnegative ex-factory base excluding VAT under CGI art. 419(1); imported beer requires its customs base under art. 419(3)"]
  else []) ++
  if ls.any (fun ((s, x), _, _) =>
      s.good != .cigarettes && s.good != .beer && CiGlobal.CiSub.ofText x.sub == CiGlobal.CiSub.«statutoryExciseValue») then
    ["5121 declared statutory excise base for this other good is not computed in 2026"]
  else []

end CiGlobal.Y2026
