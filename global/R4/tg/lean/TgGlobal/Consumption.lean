import TgGlobal.Sub
import TaxKernel.Global2
import R4Common
import R4Common.K21
import TaxKernel.WellFormed

/-!
# Togo 2025: VAT (5111) and excises (5121)

Source: Code général des impôts et livre des procédures fiscales, édition 2025 (OTR), with the LF 2025 changes:
`world/B07-west-africa-fr-pt/tg/law/rescue2/otr_cgi_lpf_2025.txt`.

* **TVA** art. 195: "Le taux de la taxe sur la valeur ajoutée est un taux unique de 18% applicable à toutes les
  activités et à tous les produits à l'exception de ceux exonérés en vertu de l'article 180". Exemptions art. 180:
  I 2) "les opérations bancaires et financières soumises à la taxe sur les activités financières (TAF)"; 3) insurance
  (taxe sur les conventions d'assurance); III 1) "les consultations médicales, les soins présentant un caractère
  médical, toutes les prestations médicales fournies par les hôpitaux, les cliniques …"; III 2) "les activités
  d'enseignement"; III 3) "les livraisons de journaux et de publications périodiques d'information"; V 1) the
  products of the annex (Annexe TVA: medicines of chapter 30, butane for household use 2711.13, school books
  4901.99.10, fresh fish, cereals, vegetables …). Passenger transport is exempt only from transporters under the
  taxe professionnelle unique (art. 180 I 4); rents of dwellings are not exempt.
* **Droits d'accises** art. 243 (table): sweetened soft drinks 10 %, other non-alcoholic 5 %, "Bières 20 %",
  "Autres boissons alcoolisées 60 %", "Tabacs 50 %". Base art. 245: "à l'importation, par la valeur en douane majorée
  des droits et taxes perçus à l'entrée, à l'exception de la taxe sur la valeur ajoutée; en régime intérieur, par le
  prix de vente sortie-usine, à l'exclusion de la taxe sur la valeur ajoutée" (`R4.Exc`).
* **Droit d'accises sur les produits pétroliers (DAPP)** art. 241: "Supercarburant sans plomb 57,76 FCFA par litre;
  Gas-oil ou gazole 48,06 FCFA par litre"; art. 240: "Son montant est inclus dans le prix de vente".
-/

namespace TgGlobal
open TaxKernel TaxKernel.Global

def tva : Vat :=
  { name := "Taxe sur la valeur ajoutée", standard := 1800,
    classOf := fun gd => match gd with
      | .health | .medicines | .education | .financial | .insurance | .newspapers | .gas => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem tva_valid : TaxKernel.Global.Vat.wf tva = true := by decide

def vat : Family := R4.vatFamily tva "CGI art. 195 (18 %), art. 180 I 2)-3), III 1)-3), V 1) and Annexe TVA (exemptions)"

def accises : List R4.Exc :=
  [ { good := .beer, name := "Droits d'accises (bières)", advBp := 2000, vatBp := 1800, statute := "CGI art. 243 n° 2 (20 %)" },
    { good := .wine, name := "Droits d'accises (autres boissons alcoolisées)", advBp := 6000, vatBp := 1800, statute := "CGI art. 243 n° 2 (60 %)" },
    { good := .spirits, name := "Droits d'accises (autres boissons alcoolisées)", advBp := 6000, vatBp := 1800, statute := "CGI art. 243 n° 2 (60 %)" },
    { good := .cigarettes, name := "Droits d'accises (tabacs)", advBp := 5000, vatBp := 1800, statute := "CGI art. 243 n° 3 (50 %)" },
    { good := .tobaccoOther, name := "Droits d'accises (tabacs)", advBp := 5000, vatBp := 1800, statute := "CGI art. 243 n° 3 (50 %)" },
    { good := .petrol, name := "Droit d'accises sur les produits pétroliers", perUnitNum := 5776, perUnitDen := 100, vatBp := 1800,
      statute := "CGI art. 241 n° 1 (57,76 FCFA/l supercarburant)" },
    { good := .diesel, name := "Droit d'accises sur les produits pétroliers", perUnitNum := 4806, perUnitDen := 100, vatBp := 1800,
      statute := "CGI art. 241 n° 2 (48,06 FCFA/l gas-oil)" } ]

/-- OTRofficialCGI2025arts243/245/246: domesticfactorysalepriceexcludingVAT supplied, beer20percent,otheralcohol60percent,tobacco50percent. Publishedarticle241fuelcontrolsunchanged. https://www.otr.tg/index.php/fr/impots/reglementations-fiscales/code-general-des-impots/600-code-general-des-impots-livre-des-procedures-fiscales-mis-a-jour-2025/file.html Caller supplies the complete legal base and stated classification. -/
def declaredDuty (g : CanonGlobal) (s : Spend) (x : SpendX) : Option Int :=
  if (g.year != 2025 && g.year != 2026) || s.amount < 0 || s.quantity < 0 then none else
  if x.imported || TgGlobal.TgSub.ofText x.sub != TgGlobal.TgSub.«statutoryExciseValue» then none else
  if s.good == .beer then some (divR .down (s.amount * 20) 100)
  else if s.good == .wine || s.good == .spirits then some (divR .down (s.amount * 60) 100)
  else if s.good == .cigarettes then some (divR .down (s.amount * 50) 100)
  else none

def beverageRate (facts : SpendX) : Option Int :=
  if [TgGlobal.TgSub.«sweetenedDrinks», TgGlobal.TgSub.«energyDrinks», TgGlobal.TgSub.«carbonatedDrinks»].contains (TgGlobal.TgSub.ofText facts.sub) then some 1000
  else if TgGlobal.TgSub.ofText facts.sub == TgGlobal.TgSub.«otherNonAlcoholicDrinks» then some 500 else none

def beverageCharges (year : Nat) (spend : Spend) (facts : SpendX) : List Charge :=
  match beverageRate facts with
  | none => []
  | some rate =>
    let rule : R4.Exc :=
      { good := .nonAlcoholic, name := "Droits d'accises (boissons non alcoolisées)", advBp := rate, vatBp := 1800
        statute := "CGI arts. 243 n° 1 and 245: ordinary rate; consumer-price estimate, not a factory or customs assessment" }
    [rule.toRule.toCharge year spend facts]

def withBeverageNotes (dated : DatedModel) : DatedModel :=
  let addNotes (model : GlobalModel) : GlobalModel :=
    { model with unsupported := fun args entity =>
        model.unsupported args entity ++
        (if (consumptionX entity).any (fun (spend, facts) => spend.good == .nonAlcoholic &&
            (spend.amount > 0 || spend.quantity > 0) && (beverageRate facts).isNone) then
          ["CGI art. 243 n° 1: beverage class unknown; no excise estimate"] else []) }
  { dated with base := addNotes dated.base, years := dated.years.map addNotes }

def declaredCharges (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s,x) =>
    if s.good == .nonAlcoholic then beverageCharges g.year s x else
    match declaredDuty g s x with
    | some due => [charge .excise "Excise: declared statutory facts" s.amount id (fun _ => due)
        (event := "taxable release") (bearer := .consumer)
        (statute := if g.year == 2025 then
          "OTRofficialCGI2025arts243/245/246: domesticfactorysalepriceexcludingVAT supplied, beer20percent,otheralcohol60percent,tobacco50percent. Publishedarticle241fuelcontrolsunchanged. https://www.otr.tg/index.php/fr/impots/reglementations-fiscales/code-general-des-impots/600-code-general-des-impots-livre-des-procedures-fiscales-mis-a-jour-2025/file.html"
        else "CGI arts. 243–246: ordinary domestic factory selling price excluding VAT; LF 2026 art. 16 special regime for certified natural products of local SMEs not modelled")]
    | none => ((accises.map R4.Exc.toRule).filter (fun e => e.appliesTo g.year s x)).map (fun e => e.toCharge g.year s x)

def excise : Family :=
  { (exciseRuleFamily "droits d'accises (CGI art. 240-246)" (accises.map R4.Exc.toRule)) with run := fun _ g _ => declaredCharges g }

/-- kernel 2.1 `ExciseRule` (value before tax) gives the R4 figures on a mixed basket (local and imported). -/
def excT : CanonGlobal := { id := "x", household := { id := "x" }, consumption := [{ good := .beer, amount := 1180, quantity := 1000, abvBp := 500 }, { good := .wine, amount := 3540, quantity := 1000, abvBp := 1200 }, { good := .spirits, amount := 9000, quantity := 700, abvBp := 4000 }, { good := .cigarettes, amount := 1500, quantity := 20000 }, { good := .petrol, amount := 100000, quantity := 100000 }, { good := .nonAlcoholic, amount := 1180, quantity := 1000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges (accises.map R4.Exc.toRule) excT).map (·.due) == (R4.exciseCharges accises excT.consumption).map (·.due)

def consumptionNotes (g : CanonGlobal) : List String :=
  (if g.consumption.any (·.good == .food) then
     ["CGI Annexe TVA: listed unprocessed foods (fish, cereals, vegetables, dairy items) are exempt; the basket's food line is taxed at 18 %"] else [])
  ++ (if g.consumption.any (·.good == .transport) then
     ["CGI art. 180 I 4): passenger transport by operators under the taxe professionnelle unique is exempt; taxed at 18 %"] else [])
  ++ (if g.consumption.any (·.good == .rent) then
     ["rents: no VAT exemption in art. 180; charged at 18 % (only due when the landlord is a taxable person)"] else [])
  ++ (if g.consumption.any (·.good == .books) then
     ["Annexe TVA 4901.99.10: only school and scientific books are exempt; books taxed at 18 %"] else [])

-- 1 180 F of beer: net 1 000, base 1 000 / 1,2 = 833, 20 % = 166
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges accises [{ good := .beer, amount := 1180, quantity := 1000 }]).map (·.due) == [166]
-- 1 000 l of super: 57 760 F
#guard (R4.exciseCharges accises [{ good := .petrol, amount := 0, quantity := 1000000 }]).map (·.due) == [57760]
#guard tva.embedded { good := .other, amount := 11800 } == 1800
#guard tva.embedded { good := .newspapers, amount := 11800 } == 0

end TgGlobal
