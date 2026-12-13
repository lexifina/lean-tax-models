import FrGlobal.Place
import FrGlobal.Pit
import FrGlobal.Insurance
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# FR 2025: taxe foncière (4100), Paris

* 4400 Real-estate transfer and stamp duties (CGI art. 683, 1594 D (DMTO; 1594 D not among the local copies)): tried not read in the P5 pass; would unlock: the act's 2025 rate articles (and the reference region's rate where regional)

## Taxe foncière sur les propriétés bâties, Paris 2025 (pass 3)
Sources (sha256 in `law/SHA256SUMS`, provenance in `law/ARCHIVE_INDEX.tsv`):
* **CGI art. 1380** (Légifrance via the Internet Archive, capture 2025-01-13, `fr/law/cgi_art1380_wb.html`; "Version en
  vigueur depuis le 01 juillet 1979"): "La taxe foncière est établie annuellement sur les propriétés bâties sises en
  France à l'exception de celles qui en sont expressément exonérées".
* **CGI art. 1388** (capture 2024-11-05, `fr/law/cgi_art1388_wb.html`; "Version en vigueur depuis le 11 janvier
  1980"): "La taxe foncière sur les propriétés bâties est établie d'après la valeur locative cadastrale de ces
  propriétés ... et sous déduction de 50 % de son montant".
* **Paris 2025 rates**: DGFiP open data "Fiscalité locale des particuliers" (data.economie.gouv.fr, exercice 2025,
  insee_com 75056 VILLE DE PARIS; `fr/law/dgfip_fiscalite_locale_particuliers_paris.json`, field labels in
  `..._meta.json`): "FB - COMMUNE / TAUX VOTE" 20.5; "FB - TSE / TAUX NET" 0.221; "FB - TSE AUTRES" 0.156;
  "FB - TASA" 0.189; "FB - GEMAPI" 0.143; "FB - TAUX GLOBAL (commune, syndicat de commune, intercommunalité, taxes
  spéciales, GEMAPI)" 21.21; TEOM taux plein 6.21. The Conseil de Paris rate deliberation was not read: grade B.
Base: the valeur locative cadastrale is an annual value (`annualValue`, or `assessed` where only that is given);
without either no charge is made (flagged). Applied to `home` and `realEstate` (bâti); 2025 and2026 net cadastral base and cotisation round nearest EUR under CGI1657; other years retain previous truncation. The2026 total Paris rate is retained from2025 and unverified.


## 4400 Droits de mutation à titre onéreux (immeubles) (pass 6)
Source: PwC Worldwide Tax Summaries, France, Corporate - Other taxes, accessed 2025-06-17 (an archived copy; `law/pwc_corpother_wb2025.txt`).
* DMTO 5,80 % on sales of land and buildings (buyer); up to 6,3 % for acts from 1.4.2025 by départemental decision
-/

namespace FrGlobal.Property
open TaxKernel TaxKernel.Global

/-- DGFiP 2025, Paris: taux global TFPB 21,21 % (hundredths of a percent). -/
def tauxGlobalTfbParis2025 : Int := 2121
/-- CGI art. 1388: base = valeur locative cadastrale less 50 %. -/
def baseTfb (vlc : Int) : Int := divR .down (pos vlc) 2
/-- CGI1657(1): both the net cadastral base and direct-tax cotisation round to nearest EUR,
with a half EUR counted as one. BOI-IF-TFB-30§1,10 confirms this base and the50% allowance:
https://bofip.impots.gouv.fr/bofip/4286-PGP.html/identifiant=BOI-IF-TFB-30-20121210
The held official CGI1657 text also states the general cotisation rule. Each supplied asset
represents a separate assessed property article; the published global Paris rate is a partial
TFPB approximation, excluding management fees and TEOM.
2026 rounding correction, read from BOI-IF-TFB-30 section1/10 on26Nov2026;
publication10Dec2012, official page explicitly current "du10/12/2012 a aujourd'hui".
"revenu net cadastral, arrondi a l'euro le plus proche (la fraction d'euro
egale a0,50 est comptee pour1)". CGI1657(1), tax rounding also documented by
BOI-IR-LIQ-20-20-40 section50. The2026 aggregate Paris rate remains unverified;
the retained2025 rate is an approximation, with an explicit2026 diagnostic.
https://bofip.impots.gouv.fr/bofip/4286-PGP.html/identifiant=BOI-IF-TFB-30-20121210
Source sha25688f85224d5e80f1835f4283ca455f018e0386056d58d5c58d46a10aa82a35839. -/
def baseTfb25 (vlc : Int) : Int := divR .halfUp (pos vlc) 2
def tfbParis (vlc : Int) : Int := divR .halfUp (baseTfb25 vlc * tauxGlobalTfbParis2025) 10000
def vlcOf (a : Asset) : Int := if 0 ≤ a.annualValue then a.annualValue else a.assessed
def tfbCharges (as : List Asset) (year : Nat := 2025) : List Charge :=
  (as.zipIdx.filter fun (a, _) => (a.kind == .home || a.kind == .realEstate) && 0 ≤ vlcOf a).map fun (a, i) =>
    charge .propertyRecurrent "Taxe foncière sur les propriétés bâties (Paris)" (vlcOf a) (fun v => if year == 2025 || year == 2026 then baseTfb25 v else baseTfb v)
      (fun b => divR (if year == 2025 || year == 2026 then .halfUp else .down) (b * tauxGlobalTfbParis2025) 10000)
      (event := s!"asset {i + 1}") (level := .local)
      (statute := "CGI art. 1380, 1388, 1657(1); Paris 2025 taux global TFPB 21,21 % (DGFiP)")

/-- CGI art. 683, 1594 D, 1584, 1595 bis (5,80 % in all) -/
def p6dmto : TransferDuty := { name := "Droits de mutation à titre onéreux (immeubles)", sched := Schedule.flat 580, kinds := [.home, .realEstate, .land] }

-- provenance: property (well-formedness of the parameter record)
theorem p6dmto_valid : TaxKernel.Global.TransferDuty.wf p6dmto = true := by decide

/- Paris2025existingdwelling registration duties, explicit complete acquisition facts.
CGI683 price plus capital charges; 1584(1) commune1.20%; 1647(V)(a) State2.37%
of departmental duty; 1724 each tax rounded nearestEUR, half counted as1.
Law2025-127 Art116(II)/(III): temporary5% departmental rate; qualified first-property
mainhome excluded from increase. CCHL31-10-3 includes personal exceptions; caller must
state the complete legal qualification rather than infer it from a generic firstHome flag.
Paris2025DFA13 Art1/2 fixes5% from2025-04-01; adoptedunamended, Cityminutesp8:
https://cdn.paris.fr/paris/2025/02/26/sommaire-fevrier-2025-hXYS.pdf
Textofadoptedproposal:
https://a06-v7.apps.paris.fr/a06/jsp/site/plugins/odjcp/DoDownload.jsp?id_entite=63644&id_type_entite=6
Held official CGI/Art116/CCH texts and provenance under othertax/ot3/sources/fr_resume.
Only onehome/realEstate purchase at2025-07-01 policydate, knownexistingdwelling,
complete taxable price/no furniture and no other personal/entity exemptions.
Explicit first-property/mainhome qualification uses4.50%; a stated prior-mainhome owner
with no qualification uses5%. Other dates/regions/newVATproperty retain limited route.
ANIL independently returns6.32% estimates on the admitted ordinaryParisgrid; this
statute calculation retains the exact levies and statutory per-tax rounding. -/
def regBool (j : Lean.Json) (key : String) (value : Bool) : Bool :=
  (j.getObjValAs? Bool key).toOption == some value

def regStr (j : Lean.Json) (key value : String) : Bool :=
  (j.getObjValAs? String key).toOption == some value

def firstPropertyQualified25 (g : CanonGlobal) : Bool :=
  regBool g.raw "frTransferFirstPropertyQualified" true &&
    regBool g.raw "frTransferMainResidence" true

def statedParisRegistration25 (g : CanonGlobal) : Bool :=
  g.year == 2025 && g.purchases.length == 1 &&
    g.purchases.all (fun p => p.kind == .home || p.kind == .realEstate) &&
    regBool g.raw "frTransferCompleteFacts" true &&
    regStr g.raw "frTransferRegion" "75" &&
    regBool g.raw "frTransferExistingDwelling" true &&
    (g.raw.getObjValAs? Int "frTransferMovableValue").toOption == some 0 &&
    ((g.raw.getObjValAs? String "frTransferDate").toOption.isNone ||
      regStr g.raw "frTransferDate" "2025-07-01") &&
    (regBool g.raw "frTransferNoMainHomeOwnershipLastTwoYears" false ||
      firstPropertyQualified25 g)

def parisRegistration25 (price : Int) (firstProperty : Bool := false) : Int :=
  let b := pos price
  let department := divR .halfUp (b * (if firstProperty then 450 else 500)) 10000
  let commune := divR .halfUp (b * 120) 10000
  let state := divR .halfUp (department * 237) 10000
  department + commune + state

def parisRegistrationCharges25 (g : CanonGlobal) : List Charge :=
  g.purchases.zipIdx.map fun (p, i) =>
    charge .transactions "Droits de mutation immobilière (Paris, faits complets)" p.price id
      (fun b => parisRegistration25 b (firstPropertyQualified25 g))
      (event := s!"purchase {i + 1}")
      (statute := "CGI683,1584,1647(V)(a),1724; loi2025-127 art116(II/III); Paris2025DFA13 art1/2; CCHL31-10-3, 2025-07-01")

/- DGFiP, droits de mutation table applicable 1 June 2026, department 36 (Indre):
3.80% under CGI 1594 D, plus communal 1.20% (CGI 1584/1595 bis), plus
State collection 2.37% of departmental duty (CGI 1647 V a). CGI 1724
rounds each separate tax to whole euros. Only a single stated 2026 Indre
home purchase is selected; all other inputs retain the prior route.
https://www.impots.gouv.fr/sites/default/files/media/1_metier/3_partenaire/notaires/dmto/dmto_2026-06.pdf -/
def indreRegistration26 (price : Int) : Int :=
  let b := pos price
  let department := divR .halfUp (b * 380) 10000
  let commune := divR .halfUp (b * 120) 10000
  let state := divR .halfUp (department * 237) 10000
  department + commune + state

def statedIndreRegistration26 (g : CanonGlobal) : Bool :=
  g.year == 2026 && g.purchases.length == 1 &&
    g.purchases.all (fun p => p.kind == .home && FrGlobal.FrPlace.ofText p.region == FrGlobal.FrPlace.dept36)

def indreRegistrationCharges26 (g : CanonGlobal) : List Charge :=
  g.purchases.zipIdx.map fun (p, i) =>
    charge .transactions "Droits de mutation immobilière (Indre, 2026)" p.price id
      indreRegistration26 (event := s!"purchase {i + 1}")
      (statute := "CGI 683, 1594 D, 1584, 1595 bis, 1647 V a, 1724; DGFiP DMTO departmental rates 2026-06, Indre")

/- CGI1594Fquinquies A (2024-07-01 to2027-01-01): "taux de0,70%",
"immeubles neufs ... lorsqu'elles sont soumises ... TVA", excluding CGI268 margin.
CGI257 I2(2): "pas achevés depuis plus de cinq années", construction nouvelle.
This route reads an actual taxable seller and non-taxable household buyer, the
full-price VAT regime, positive VAT due and sufficient VAT already paid for the
same supply (CGI annexeII251; BOI-ENR-DMTOI-10-40§90), and the existing assessed
CGI683 registration base. No VAT base or liability is inferred from newBuild.
CGI1647 Vb: "2,14% en sus du montant ... au taux de0,70%"; all2025/2026 versions read.
CGI1584(1)/1595bis(1): "taxe additionnelle n'est pas perçue ...0,70%".
CGI674: "Il ne peut être perçu moins de25€" for proportional/progressive duty.
CGI1724: each tax nearestEUR, half upward. Assessed supplies the complete statutory
registration base; the ordinary price, VAT and notary/security charges are separate.
Both years; one completed original new building in France, one purchase,
ordinary non-taxable household buyer. Construction/renovation undertakings,
VEFA/uncompleted works, land, special-party reliefs and VAT merely taken into
charge require other facts/routes and are not assessed here.
Source versions/URLs/hashes and condition matrix: owners/FR/PROPERTY_VAT_SOURCES.md. -/
def propertyCalendarYmd? (s : String) : Option (Nat × Nat × Nat) :=
  match s.splitOn "-" with
  | [y, m, d] => if y.length == 4 && m.length == 2 && d.length == 2 then isoYmd? s else none
  | _ => none

def fullPriceVatFacts (g : CanonGlobal) : Bool :=
  if g.year != 2025 && g.year != 2026 then false else
  if TaxKernel.K.«entity».str g.raw != "household" || g.purchases.length != 1 then false else
  let p := g.purchases.head!
  let j := (TaxKernel.K.«purchases».arr g.raw).getD 0 Lean.Json.null
  if !(p.kind == .home || p.kind == .realEstate) || p.price <= 0 || p.assessed <= 0 then false else
  if !regStr j "assetCountry" "FR" || !regStr j "constructionOrigin" "new" ||
      !regStr j "vatRegime" "fullPrice" || !regStr j "sellerVatStatus" "taxable" ||
      !regStr j "buyerVatStatus" "nonTaxable" then false else
  let vatDue := TaxKernel.K.«vatDue».int j (-1)
  if vatDue <= 0 || TaxKernel.K.«vatPaid».int j (-1) < vatDue then false else
  match propertyCalendarYmd? (TaxKernel.K.«date».str j), propertyCalendarYmd? (TaxKernel.K.«completionDate».str j) with
  | some (y, m, d), some (cy, cm, cd) =>
    y == g.year && dayOrd cy cm cd <= dayOrd y m d &&
      dayOrd (y - 5) m d <= dayOrd cy cm cd
  | _, _ => false

def fullPriceVatPrincipal (base : Int) : Int :=
  max 25 (divR .halfUp (pos base * 70) 10000)

def fullPriceVatCharges (g : CanonGlobal) : List Charge :=
  g.purchases.zipIdx.flatMap fun (p, i) =>
    let principal := fullPriceVatPrincipal p.assessed
    [charge .transactions "Taxe de publicité foncière / enregistrement (TVA sur prix total)" p.assessed id
      fullPriceVatPrincipal (event := s!"purchase {i + 1}") (level := .state)
      (statute := "CGI1594FquinquiesA,257I2(2),683,674,1584(1),1595bis(1),1724; CGIannII251 and BOI-ENR-DMTOI-10-40§90: actual full-price VAT payment;2025/2026; departmental principal"),
     charge .transactions "Frais d'assiette et de recouvrement (mutation à 0,70 %)" principal id
      (fun b => divR .halfUp (b * 214) 10000) (event := s!"purchase {i + 1}") (level := .central)
      (statute := "CGI1647Vb:2.14% in addition to the departmental principal; CGI1724 separate EUR rounding; all2025/2026 versions read")]

def fullPriceVatNotes (g : CanonGlobal) : List String :=
  if !(g.year == 2025 || g.year == 2026) then [] else
  if !(TaxKernel.K.«purchases».arr g.raw).any (fun p => (p.getObjVal? TaxKernel.K.«vatRegime».name).toOption.isSome) then [] else
  if fullPriceVatFacts g then
    ["4400 full-price VAT: stated completed original building within five years, actual paid full-price VAT and assessed CGI683 base;0.70% principal with CGI674 minimum,2.14% State addition, no communal addition. Other acquisition reliefs, VAT itself, CSI and notary charges are not assessed by this line"]
  else ["4400 full-price VAT reduced duty unassessed: missing, inconsistent or out-of-scope acquisition/VAT/base facts; ordinary limited registration route retained"]

/-- CGI art. 1594 F quinquies A (2024-07-01..2027-01-01): 0,70 % on sales of new buildings
(CGI art. 257 I 2 2°) in the VAT field, excluding CGI art. 268 margin VAT and CGI art. 1594-0 G A I
taxable-buyer construction undertakings; CGI art. 683 base (assessed where supplied, else price);
CGI art. 674 minimum 25 € on positive base; CGI art. 1584 1 and 1595 bis: no communal addition;
CGI art. 1647 V b: 2,14 % State levy on the 0,70 % departmental duty; CGI art. 1724: nearest-euro
rounding per tax (0,50 up). Both 2025 and 2026 read in held official DILA LEGI XMLs
(owners/FR/PROPERTY_VAT_SOURCES.md). -/
def isNewBuildVatPurchase (year : Nat) (p : Purchase) (j : Lean.Json) : Bool :=
  (year == 2025 || year == 2026) &&
  (p.kind == .home || p.kind == .realEstate) &&
  regBool j "newBuild" true &&
  !regStr j "vatRegime" "margin" &&
  !regStr j "vatRegime" "exempt" &&
  !regStr j "sellerVatStatus" "nonTaxable" &&
  !regStr j "buyerVatStatus" "taxable"

def newBuildBase (p : Purchase) : Int :=
  if 0 ≤ p.assessed then p.assessed else p.price

def newBuildVatPurchaseCharges (p : Purchase) (i : Nat) : List Charge :=
  let base := newBuildBase p
  let principal := if base <= 0 then 0 else fullPriceVatPrincipal base
  [charge .transactions "Taxe de publicité foncière / enregistrement (immeuble neuf, 0,70 %)" base id
    (fun b => if b <= 0 then 0 else fullPriceVatPrincipal b) (event := s!"purchase {i + 1}") (level := .state)
    (statute := "CGI art. 1594 F quinquies A, 257 I 2 2°, 683, 674, 1584 1, 1595 bis, 1724 (0,70 %, min. 25 €)"),
   charge .transactions "Frais d'assiette et de recouvrement (mutation à 0,70 %)" principal id
    (fun b => divR .halfUp (b * 214) 10000) (event := s!"purchase {i + 1}") (level := .central)
    (statute := "CGI art. 1647 V b, 1724 (2,14 % en sus de la taxe départementale à 0,70 %)")]

def hasNewBuildVatPurchase (g : CanonGlobal) : Bool :=
  let ra := TaxKernel.K.«purchases».arr g.raw
  g.purchases.zipIdx.any fun (p, i) => isNewBuildVatPurchase g.year p (ra.getD i Lean.Json.null)

def mixedOrNewBuildCharges (g : CanonGlobal) : List Charge :=
  let ra := TaxKernel.K.«purchases».arr g.raw
  g.purchases.zipIdx.flatMap fun (p, i) =>
    if isNewBuildVatPurchase g.year p (ra.getD i Lean.Json.null) then
      newBuildVatPurchaseCharges p i
    else if g.year == 2026 && g.purchases.length == 1 && p.kind == .home && FrGlobal.FrPlace.ofText p.region == FrGlobal.FrPlace.dept36 then
      [charge .transactions "Droits de mutation immobilière (Indre, 2026)" p.price id
        indreRegistration26 (event := s!"purchase {i + 1}")
        (statute := "CGI 683, 1594 D, 1584, 1595 bis, 1647 V a, 1724; DGFiP DMTO departmental rates 2026-06, Indre")]
    else if p6dmto.kinds.contains p.kind then
      [charge .transactions p6dmto.name p.price (fun _ => p6dmto.base p) (fun _ => p6dmto.amount p)
        (event := s!"purchase {i + 1}") (level := .central)
        (statute := "CGI art. 683, 1594 D, 1584, 1595 bis (5,80 % in all)")]
    else []

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4100 taxe foncière (Paris)", covers := [.propertyRecurrent],
     run := fun args g prev =>
       tfbCharges g.assets g.year },
   { name := "4400 Droits de mutation à titre onéreux (immeubles)", covers := [.transactions],
     run := fun args g prev =>
       if fullPriceVatFacts g then fullPriceVatCharges g else
       if statedParisRegistration25 g then parisRegistrationCharges25 g else
       if hasNewBuildVatPurchase g then mixedOrNewBuildCharges g else
       if statedIndreRegistration26 g then indreRegistrationCharges26 g else
       p6dmto.charges g.purchases "CGI art. 683, 1594 D, 1584, 1595 bis (5,80 % in all)" }] ++ [Insurance.family]

def absent : List Absent :=
  []

def notes : List String := ["FR 4100: CGI art. 1380, 1388 (Légifrance via an archived copy); Paris 2025 taux global TFPB 21,21 % (DGFiP open data)", "FR 4400 Droits de mutation à titre onéreux (immeubles): PwC WWTS Corporate - Other taxes, 2025-06-17 (an archived copy) (grade B)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.assets.any (fun a => (a.kind == .home || a.kind == .realEstate) && a.annualValue < 0 && a.assessed < 0) then ["4100 taxe foncière: no valeur locative cadastrale (annualValue) given: no charge made"] else [])
  ++ (if g.assets.any (fun a => a.kind == .land) then ["4100 taxe foncière sur les propriétés non bâties not modelled"] else [])
  ++ (if g.assets.any (·.kind.isRealEstate) then ["4100 taxe foncière: TEOM (6,21 %), frais de gestion (CGI art. 1641), exonérations and dégrèvements not applied"] else [])
  ++ (if g.year == 2026 && g.assets.any (fun a => a.kind == .home || a.kind == .realEstate) then
    ["4100 Paris2026: statutory EUR rounding applied; aggregate rate retained from2025 and unverified for2026. Commune2026 published separately; TSE/TASA/GEMAPI components require the2026 individual rates"] else [])
  ++ (if !g.purchases.isEmpty then
    if fullPriceVatFacts g then [] else
    if statedParisRegistration25 g then
      ["4400 Paris2025: complete existing-dwelling price and personal qualification; departmental5% (4.5% for explicitly qualified first-property mainhome), commune1.2%, State2.37% of departmental duty, per-tax EUR rounding; CSI/notaryfees/VAT excluded. Other region/date/VATproperty/exemptions need further facts; general country note describes the fallback route"]
    else if g.purchases.zipIdx.all (fun (p, i) => isNewBuildVatPurchase g.year p ((TaxKernel.K.«purchases».arr g.raw).getD i Lean.Json.null)) then
      ["4400 immeuble neuf (CGI art. 1594 F quinquies A, 1647 V b): 0,70 % + 2,14 % frais d'assiette; TVA sur marge (art. 268), engagements de construire (art. 1594-0 G), CSI and notary fees not separated"]
    else ["4400 Paris: the département's rate rose for acts from 1 April 2025 (up to 6,3 % in all, not modelled); new buildings under TVA (0,715 %) and first-time-buyer exemptions not separated; notary fees not taxes"] else [])
  ++ fullPriceVatNotes g
  ++ Insurance.unsupported g

-- VLC 4 000: base 2 000 (art. 1388, 50 %); x 21,21 % = 424,20
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard baseTfb 4000 == 2000
#guard tfbParis 4000 == 424
#guard tfbParis 0 == 0
#guard p6dmto.amount { kind := .home, price := 200000 } == 11600
#guard p6dmto.amount { kind := .home, price := 2000000 } == 116000
#guard p6dmto.amount { kind := .vehicle, price := 100000 } == 0

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard baseTfb25 4001 == 2001
#guard tfbParis 4001 == 424
#guard tfbParis 4005 == 425
#guard fullPriceVatPrincipal 6500 == 46
#guard divR .halfUp (fullPriceVatPrincipal 6500 * 214) 10000 == 1
#guard fullPriceVatPrincipal 17000 == 119
#guard divR .halfUp (fullPriceVatPrincipal 17000 * 214) 10000 == 3
#guard fullPriceVatPrincipal 1000 == 25
#guard divR .halfUp (fullPriceVatPrincipal 1000 * 214) 10000 == 1

end FrGlobal.Property
