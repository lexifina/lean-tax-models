import R4Common

/-! # KM 2025: Property (P3-P7; generated from specs/pkgs/km.json)

Droit d'enregistrement (ventes d'immeubles) (CGI 2022 art. 273 (9 %)): art. 273: "Sous réserve des dispositions de l'article 264, les ventes, reventes, cessions, rétrocessions, adjudications de bien immeubles à titre onéreux ... ainsi que les actes translatifs du droit de superficie sur un immeuble, sont assujettis à un droit de 9 %." CGI 2022 edition without the 2023-2025 finance laws. -/

namespace KmGlobal
open TaxKernel TaxKernel.Global

def regImm : Family :=
  R4.transferDutyFamily "Droit d'enregistrement (ventes d'immeubles)" 900 [.home, .realEstate, .land] "CGI 2022 art. 273 (9 %)"

/-- Code général des impôts, édition 2023 (Ministère de la Justice, justice.gouv.km) art. 185: « L'impôt sur la propriété
foncière est un impôt annuel, perçu au profit des communes et établi à raison des faits existant au 1er janvier de l'année
d'imposition »; art. 186: due by the owner; art. 192: « 1° en ce qui concerne les maisons d'habitation disposant de
dépendances : 5.000 KMF pour une construction d'une superficie égale ou supérieure à 2.000 m² ; 3.000 KMF pour les autres
maisons ; 2° ... les immeubles d'habitation sans dépendances : 1.000 KMF par immeuble ». A home asset is read as an
"autre maison" (3 000 KMF); the 5 000 and 1 000 KMF classes and the two-year exemption of new dwellings (art. 190) need
facts the asset record does not carry. -/
def ipfHome : Family :=
  { name := "4100 Impôt sur la propriété foncière (maison d'habitation, 3 000 F)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      (g.assets.zipIdx.filter (fun (a, _) => a.kind == .home)).map fun (a, i) =>
        charge .propertyRecurrent "Impôt sur la propriété foncière (maison d'habitation, 3 000 F)" a.statutoryValue id (fun _ => 3000)
          (event := s!"asset {i + 1}") (level := .local) (statute := "CGI 2023 arts. 185, 186, 192 1° (3 000 KMF, maisons d'habitation autres que celles de 2 000 m² et plus)") }

def ipfHomeT : CanonGlobal := { id := "h", household := { id := "h" }, assets := [{ kind := .home, value := 50000000 }, { kind := .vehicle, value := 1000000 }] }
#guard ((ipfHome.run [] ipfHomeT []).map (·.due)) == [3000]

def regImmT : CanonGlobal := { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 1000000 }] }
#guard ((regImm.run [] regImmT []).map (·.due)) == [90000]

def propertyNotes (g : CanonGlobal) : List String :=
  (if !(g.assets.isEmpty && g.purchases.isEmpty && g.disposals.isEmpty) then ["CGI 2022 art. 273: 9 % (the art. 264 reservations not read; 2023-2025 finance laws not held)"] else []) ++ (if !(g.assets.isEmpty && g.purchases.isEmpty && g.disposals.isEmpty) then ["4100 Impôt sur la propriété foncière (IPF): not modelled (art. 192: fixed amounts per building by type — houses with outbuildings 5 000 FC (2 000 m² or more) / 3 000 FC, dwellings without outbuildings 1 000 FC, professional buildings and land by their own scales: the input carries neither the outbuildings nor the surface)"] else [])

end KmGlobal
