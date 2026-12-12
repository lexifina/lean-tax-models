import DeGlobal.Pit

/-!
# DE 2025: Grundsteuer (4100), Berlin


## Grundsteuer, Berlin 2025 (pass 3)
Sources (sha256 in `law/SHA256SUMS`, provenance in `law/ARCHIVE_INDEX.tsv`):
* **GrStG** (gesetze-im-internet.de, fetched 2026-11-21: `grstg___13`, `___25`, `___37`): § 37 (1) "Diese Fassung des
  Gesetzes gilt erstmals für die Grundsteuer des Kalenderjahres 2025"; § 13 Steuermessbetrag = "Anwendung eines
  Promillesatzes (Steuermesszahl) auf den Grundsteuerwert"; § 25 (1) the Gemeinde sets the "Hundertsatz des
  Steuermeßbetrags ... (Hebesatz)". No Berlin deviation from §§ 13, 25 in the Fußnoten.
* **BlnGrStMG** vom 27. Juni 2024 (GVBl. 2024, 422; `blngrstmg.pdf`), § 1 (1), "abweichend von § 15 Absatz 1" GrStG:
  "1. ... unbebaute Grundstücke im Sinne des § 246 des Bewertungsgesetzes ... 0,45 Promille, 2. ... bebaute
  Grundstücke im Sinne des § 249 Absatz 1 Nummer 1 bis 4 ... 0,31 Promille, 3. ... § 249 Absatz 1 Nummer 5 bis 8 ...
  0,45 Promille".
* **Haushaltsgesetz 2024/2025 § 4 (2)**, inserted by the Zweites Nachtragshaushaltsgesetz 2024/2025 vom 27.6.2024
  Art. 1 Nr. 3 (GVBl. 2024 S. 433; `gvbl_berlin_2024_nr26.pdf`): "Die Hebesätze für die Grundsteuer werden für das
  Jahr 2025 1. für Betriebe der Land- und Forstwirtschaft auf 0 Prozent 2. für Grundstücke auf 470 Prozent des
  Steuermessbetrages festgesetzt."
* Worked example of the Senatsverwaltung für Finanzen (FAQ Grundsteuer, `faq_grundsteuer_berlin.html`):
  "150.000 € (= Grundsteuerwert) x 0,31/1000 (Messzahl für Wohnen) = 46,50 € (Messbetrag) ... x 470 % = 218,55 €".
Base: the asset's `assessed` value is the Grundsteuerwert (BewG §§ 243 ff., Hauptfeststellung 1.1.2022); without it the
market value stands in. Kinds: `home` and `realEstate` are taken as Wohngrundstücke (§ 249 (1) Nr. 1-4), `land` as
unbebaut (§ 246). 2025 retains the full statutory rate product until final whole-euro truncation; other years retain the previous intermediate-cent arithmetic.
-/

namespace DeGlobal.Property
open TaxKernel TaxKernel.Global

/-- HG 2024/2025 § 4 (2) Nr. 2 (2. NHG 24/25): Hebesatz für Grundstücke 2025, percent. -/
def hebesatzBerlin2025 : Int := 470
/-- BlnGrStMG § 1 (1): Steuermesszahl in hundredths of a per mille (31 = 0,31 ‰). -/
def messzahlBerlin : AssetKind → Int
  | .land => 45
  | _ => 31
/-- GrStG § 13: Steuermessbetrag in cents = Grundsteuerwert x Steuermesszahl (rounded down to the cent). -/
def messbetragCent (k : AssetKind) (w : Int) : Int := divR .down (pos w * messzahlBerlin k) 1000
/-- GrStG § 25 (1): Grundsteuer = Steuermessbetrag x Hebesatz (whole euros, rounded down). -/
def grundsteuerBerlin (k : AssetKind) (w : Int) : Int := divR .down (messbetragCent k w * hebesatzBerlin2025) 10000
/-- 2025 GrStG §§13,25 statutory product, with no intermediate cent truncation:
Grundsteuerwert × Messzahl × Hebesatz, converted to the model's whole EUR only at the end.
https://www.gesetze-im-internet.de/grstg/__13.html
https://www.gesetze-im-internet.de/grstg/__25.html
The Senate's decimal worked example is the reference; an extra intermediate truncation can
move the whole-unit result more than EUR1 below that formula. BewG230 requires the supplied
final Grundsteuerwert to be rounded down to EUR100; this is a valuation fact, not a market value.
Other-year function retains its previous arithmetic. -/
def grundsteuerBerlin25 (k : AssetKind) (w : Int) : Int :=
  divR .down (pos w * messzahlBerlin k * hebesatzBerlin2025) 10000000

def grundsteuerCharges (as : List Asset) (year : Nat := 2025) : List Charge :=
  (as.zipIdx.filter fun (a, _) => a.kind.isRealEstate).map fun (a, i) =>
    charge .propertyRecurrent "Grundsteuer B (Berlin)" a.statutoryValue (fun w => w) (fun w => if year == 2025 || year == 2026 then grundsteuerBerlin25 a.kind w else grundsteuerBerlin a.kind w)
      (event := s!"asset {i + 1}") (level := .local)
      (statute := "GrStG §§13,25,37(1); BlnGrStMG §1(1):0,31promille Wohnen,0,45promille unbebaute Grundstücke; " ++ (if year == 2026 then "HG26/27 §4(1)Nr2:470% for2026/2027, GVBl30Dec2025p671, official heldcopy read26Nov2026; final wholeEUR conversion after full product" else "HG2024/2025 §4(2)Nr2:470%"))

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4100 Grundsteuer (Berlin)", covers := [.propertyRecurrent],
     run := fun args g prev =>
       grundsteuerCharges g.assets g.year }]

def absent : List Absent :=
  []

def notes : List String := ["DE 4100: Berlin Grundsteuer 2025 (BlnGrStMG § 1; HG 2024/2025 § 4 (2), GVBl. 2024 S. 433)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.assets.any (fun a => a.kind.isRealEstate && a.assessed < 0) then ["4100 Grundsteuer: no Grundsteuerwert given (BewG §§ 243 ff. not modelled): the market value stands in"] else [])
  ++ (if g.assets.any (fun a => a.kind == .realEstate) then ["4100 Grundsteuer: realEstate taken as Wohngrundstück (0,31 ‰); Geschäftsgrundstücke (§ 249 (1) Nr. 5-8) bear 0,45 ‰; § 15 (2)-(5) GrStG reductions (Förderzusage, Denkmal) not applied"] else [])

-- the Senatsverwaltung's example: 150 000 x 0,31 per mille = 46,50 EUR Messbetrag; x 470 % = 218,55 EUR
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard messbetragCent .home 150000 == 4650
#guard grundsteuerBerlin .home 150000 == 218
#guard grundsteuerBerlin .land 100000 == 211
#guard grundsteuerBerlin .home 0 == 0

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard grundsteuerBerlin25 .home 150000 == 218
#guard grundsteuerBerlin25 .home 100000 == 145
#guard grundsteuerBerlin25 .land 100000 == 211

end DeGlobal.Property
