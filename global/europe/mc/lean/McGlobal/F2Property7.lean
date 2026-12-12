import McGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys

/-!
# Monaco — mutations immobilières, 2025 et 2026
Loi 580 art. 13 bis(1), loi 581 art. unique: « biens immeubles à titre onéreux ».
Art. 12(1), loi 1.381 art. 17: « réalisées au profit d’une personne physique »; « sur la valeur vénale ».
Loi 1.548 arts. 9 et 30: « 4,50% » remplacé par « 4,75% », actes présentés depuis le 1er octobre 2023.
Loi 580 art. 2, loi 1.225 art. 6: « minimum de perception »; loi 1.247 art. 16, euros;
loi 1.548 art. 1: « dix » remplacé par « cinquante ». Loi 1.211 art. 4: « à l’euro le plus proche »;
« La fraction de franc ou d’euro égale à 0,50 est comptée pour un », aussi au résultat de la liquidation.
Loi n° 842 du 1er mars 1968 tendant à modifier le régime des droits d'enregistrement applicable aux opérations immobilières soumises à la taxe sur la valeur ajoutée, art. 1er (loi 1.548 art. 18): « exonération de moitié des droits d’enregistrement applicables »
sous réserve des arts. 2 et 3. Loi 1.560 art. 11: régime distinct des marchands de biens.
Loi 1.381 art. 17, loi 580 art. 12(1): « société civile immatriculée à Monaco, autre que celles ayant
la forme anonyme ou en commandite », associés « exclusivement des personnes physiques agissant pour
leur propre compte lorsque leur identité est connue de la Direction des services fiscaux » et actif
comprenant « des biens immeubles ou des droits réels » immobiliers situés en Principauté.
Voir owners/MC/CORPORATE_DEEDS.md pour les conditions et les autres classes non liquidées.
Loi n° 223 du 27 juillet 1936 portant codification et modification des droits d'enregistrement, de timbre et d'hypothèques, art. 18 (loi 1.225, art. 1), « biens immeubles, situés en pays étranger », « à l’enregistrement le droit fixe » ; loi 1.247, art. 10 ; loi 1.548, arts. 3 et 30. La situation de l’immeuble est distincte du lieu de présentation. Ce droit fixe n’est pas liquidé ici. Voir owners/MC/FOREIGN_DEEDS.md.
Sources officielles, versions, empreintes et contrat des entrées: global/owners/MC/PROPERTY_EVIDENCE.md.
-/

namespace McGlobal.F2Property7
open TaxKernel TaxKernel.Global

open Lean

def name : String := "4400 Droits d'enregistrement (mutations immobilières) (reviewer F2)"

def deedLevy : TransferLevy := { tax := "Droits d'enregistrement (mutations immobilières)" }

def ordinaryStatute : String := "Loi 580, art. 12(1): valeur vénale; loi 1.548, art. 9: 4,75 %. Minimum: loi 580, art. 2; arrondi: loi 1.211, art. 4."

def ordinaryDue (value : Int) : Int := max 50 ((value * 19 + 200) / 400)

def textIn (fact : PropRead) (values : List String) : Bool :=
  match fact with
  | .absent => true
  | .text value => values.contains value
  | _ => false

def flagOff (fact : PropRead) : Bool := fact == .absent || fact == .flag false

def eligibleCivilBuyer (person : CanonGlobal) (society : Json) : Bool :=
  textIn (TaxKernel.K.«entityKind».readText person.raw) ["company", "ordinary", "ordinaryCivilSociety"] &&
  TaxKernel.K.«form».readText society == .text "ordinaryCivilSociety" &&
  TaxKernel.K.«registeredIn».readText society == .text "MC" &&
  ["allMembersNaturalPersons", "allMembersActForOwnAccount", "allMemberIdentitiesKnownToDSF",
   "holdsMonacoImmovableRights"].all (fun key => readKey society key readBoolVal == .flag true)

def registrationAt (person : CanonGlobal) (deed : Json) (index : Nat) (single : Bool) : Except String (Option Charge) := do
  let note := fun (why : String) => s!"acte {index}: {why}"
  unless deed.getObj?.isOk do throw (note "objet de mutation illisible")
  match deedLevy.roleRes deed index with
  | .fails => return none
  | .unknown why => throw why
  | .holds => pure ()
  match deedLevy.dateRes person deed index with
  | .fails => return none
  | .unknown why => throw why
  | .holds => pure ()
  let text := fun key => readKey deed key readStrVal
  let flag := fun key => readKey deed key readBoolVal
  unless textIn (text "country") ["MC"] && textIn (readProp person.raw "country" readStrVal) ["MC"] do
    throw (note "lieu hors de Monaco ou non classé")
  let nested := (TaxKernel.K.«asset».propVal deed).map (fun asset => TaxKernel.K.«situs».readText asset)
  let sites := [text "country", text "situs", text "assetCountry", nested.getD .absent]
  let snapshot := readProp person.raw "situs" readStrVal
  unless sites.all (fun site => textIn site ["MC"]) &&
      (!(single || sites.all (· == .absent)) || textIn snapshot ["MC"]) do
    throw (note "lieu de situation étranger, contradictoire ou non classé : droit proportionnel non liquidé")
  let society := TaxKernel.K.«buyerCivilSociety».propVal deed
  let individual := person.entity == .household && society.isNone && textIn (text "buyerType") ["individual", "nonResident"]
  let civil := person.entity == .company && textIn (text "buyerType") ["company"] && society.any (eligibleCivilBuyer person)
  unless individual || civil do
    throw (note "catégorie de l’acquéreur ou conditions propres aux personnes morales non liquidées")
  unless textIn (text "kind") ["sale"] && textIn (text "right") ["fullOwnership"] do
    throw (note "nature de la mutation ou du droit non liquidée")
  unless flagOff (flag "dealerReliefClaimed") do throw (note "régime des marchands de biens non liquidé")
  let .num price := TaxKernel.K.«price».readNum deed | throw (note "prix de la mutation à titre onéreux non établi")
  unless price > 0 do throw (note "mutation à titre onéreux non établie")
  let localValue := TaxKernel.K.«marketValue».readNum deed
  let valuation := if localValue == .absent && single then readPropNum person.raw .marketValue else localValue
  let .num value := valuation | throw (note "valeur vénale propre à cette mutation non établie")
  unless value > 0 do throw (note "valeur vénale positive non établie")
  let vat := text "registrationVAT"
  let land := flag "constructionLand"
  let newBuild := flag "newBuild"
  let use := readPropUse person.raw
  let relief ← match vat with
    | .text "paidAtFiling" => do
      unless land == .flag false do throw (note "conditions des terrains à bâtir non liquidées")
      if value * 19 < 50 * 800 then throw (note "interaction de la réduction TVA et du minimum non liquidée")
      if (ordinaryDue value + 1) / 2 != (value * 19 + 400) / 800 then
        throw (note "ordre des arrondis sur le droit réduit non liquidé")
      pure true
    | .text "notSubject" => pure false
    | .absent => do
      unless flagOff newBuild && flagOff land && textIn use ["residential", "commercial", "industrial", "agricultural"] do
        throw (note "régime TVA de cette mutation non établi")
      pure false
    | _ => throw (note "paiement de la TVA ou sûreté et conditions non liquidés")
  let due := if relief then fun amount => (amount * 19 + 400) / 800 else ordinaryDue
  let buyerStatute := if civil then " Loi 1.381, art. 17: société civile visée à l’article 12(1)." else ""
  let authority := ordinaryStatute ++ buyerStatute ++ (if relief then " Loi 842, art. 1 modifié: exonération de moitié." else "")
  return some (charge .transactions deedLevy.tax value id due (event := s!"property transfer {index}") (statute := authority))

def outcomes (person : CanonGlobal) (deeds : List Json) : List (Except String (Option Charge)) :=
  let single := deeds.length == 1
  deeds.zipIdx.map fun (deed, index) => registrationAt person deed (index + 1) single

def charges (person : CanonGlobal) : List Charge :=
  match readTransfers person.raw with
  | .list deeds => (outcomes person deeds).filterMap fun result => result.toOption.join
  | _ => []

def family25 : Family := { name, covers := [.transactions], run := fun _ person _ => charges person }

def notes25 (person : CanonGlobal) : List String :=
  match readTransfers person.raw with
  | .list deeds => (outcomes person deeds).filterMap fun result => match result with
    | .error why => some (deedLevy.head ++ ": not computed: " ++ why)
    | .ok _ => none
  | _ => deedLevy.notes person

abbrev family26 := family25
abbrev notes26 := notes25

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ordinaryDue 100 == 50
#guard ordinaryDue 1052 == 50
#guard ordinaryDue 1064 == 51
#guard ordinaryDue 1000000 == 47500
#guard ordinaryDue 1000199 == 47509
#guard ordinaryDue 1000200 == 47510
#guard ordinaryDue 1200000 == 57000
#guard ordinaryDue 2000000 == 95000

end McGlobal.F2Property7
