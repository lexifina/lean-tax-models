import CmGlobal.Sub
import R4Common
import TaxKernel.Global2
import TaxKernel.WellFormed

/-!
# Cameroon 2025: VAT (5111) and excises (5121) — partial (grade B)

Source: Code général des impôts, édition 2024 (DGI; `world/B08-central-africa-fr/cm/law/cgi2024.raw.txt`),
with the LF 2025 circular (`circ_lf2025.ocr.txt`: LF 2025 changes art. 17 ter, 70, 142 for ball-point pens, 228
quinquies, 242; none touches the rates used here).

* art. 142 (1): "a) Taxe sur la Valeur Ajoutée : Taux général …… 17,5 %; Taux zéro …. 0 %; b) Droit d'accises : Taux
  super élevé : 50 %; Taux élevé : 30 %; Taux général 25 %; Taux moyen 12,5 %". e): "Le taux élevé s'applique aux
  cigares, cigarettes, et autres tabacs du chapitre 24"; (7): for tobacco the duty "ne peut être inférieur à 5 000 F
  CFA pour 1000 tiges de cigarettes, s'agissant des produits finis de tabac importés".
* **CGI Livre deuxième (fiscalité locale), Titre III, art. C 53**: "Il est institué au profit des communes, des
  centimes additionnels sur les impôts et taxes ci-après : ... - la taxe sur la valeur ajoutée (TVA)"; **art. C 54
  (1)**: "Le taux des centimes additionnels est fixé à 10 % du principal de l'impôt concerné" (`cgi2024.raw.txt`
  lines 29584-29600; FT review 2026-11-21). VAT and CAC together: 17,5 % x 1,10 = 19,25 % of the price before tax,
  booked as one 5111 charge (the price on a basket line includes both).
* Not read (OCR of the two-column edition interleaves the columns): the art. 128 exemption list, the products of the general and medium excise rates and the
  specific duties per centilitre on alcoholic drinks (art. 142 (8)-(9)): every basket line is at 17,5 %, alcohol is
  not taxed by excise here (listed in `unsupported`).
-/

namespace CmGlobal
open TaxKernel TaxKernel.Global

/-- CGI art. 142 (1) a) 17,5 % plus the centimes additionnels communaux, art. C 53-C 54 (1): 10 % of the principal. -/
def tva : Vat := { name := "Taxe sur la valeur ajoutée + centimes additionnels communaux", standard := 1925 }

-- provenance: property (well-formedness of the parameter record)
theorem tva_valid : TaxKernel.Global.Vat.wf tva = true := by decide

/-- Specified local products in CGI article 128(6) and annex I. The subcategory
asserts local production; a contrary imported fact prevents this treatment. -/
def localStapleExempt (g : CanonGlobal) (s : Spend) (x : SpendX) : Bool :=
  (g.year == 2025 || g.year == 2026) && !x.imported &&
  ((s.good == .food && [CmGlobal.CmSub.«localMaizeFlour», CmGlobal.CmSub.«localCassavaFlour», CmGlobal.CmSub.«localPatateFlour»].contains (CmGlobal.CmSub.ofText x.sub)) ||
   ((s.good == .food || s.good == .other) && CmGlobal.CmSub.ofText x.sub == CmGlobal.CmSub.«localMaizeBran»))

def vat : Family :=
  { R4.vatFamily tva "CGI art. 142 (1) a) (17,5 %); art. C 53, C 54 (1) (centimes additionnels communaux 10 % of the VAT: 19,25 %); art. 128 exemptions not read" with
    run := fun args g prev =>
      let eligible := (consumptionX g).filter fun (s, x) => localStapleExempt g s x
      let cs := (R4.vatFamily tva "CGI art. 142 (1) a) (17,5 %); art. C 53, C 54 (1) (centimes additionnels communaux 10 % of the VAT: 19,25 %); art. 128 exemptions not read").run args g prev
      if eligible.isEmpty then cs else
        let amount := isum (eligible.map fun (s, _) => s.amount)
        let excluded := isum (eligible.map fun (s, _) => tva.embedded s)
        cs.map fun c =>
          if c.isEvent .basket then
            { c with relieved := c.relieved - amount, gross := c.gross - excluded, due := c.due - excluded, statute := "CGI art. 142(1)(a), C53-C54: ordinary VAT and communal centimes; art. 128(6)(a), annex I: specified locally produced flour and maize bran exempt" }
          else c }

def accises : List R4.Exc :=
  [ { good := .cigarettes, name := "Droit d'accises (tabacs)", advBp := 3000, vatBp := 1925, imported := some false,
      statute := "CGI art. 142 (1) b), e) (taux élevé 30 %)" },
    { good := .cigarettes, name := "Droit d'accises (tabacs)", advBp := 3000, vatBp := 1925, imported := some true,
      minNum := 5, statute := "CGI art. 142 (1) b), e), (7) [2025], (8) [2026] (30 %, at least 5 000 F per 1 000 imported cigarettes)" },
    { good := .tobaccoOther, name := "Droit d'accises (tabacs)", advBp := 3000, vatBp := 1925, statute := "CGI art. 142 (1) b), e)" } ]

/-- DGI CGI2024 arts135,139,141,142(8)-(9),229-232, with LF2025 circular3.3/6.1.
https://www.impots.cm/ ; official held cgi2024.raw.txt and circ_lf2025.ocr.txt.
Classified beverage/tobacco amounts are established statutory values before art141 rounding.
Beer sub states 65cl containers and returnability; wine/whisky sub states domestic production and returnables.
The diplomatic fuel sub states the formal agreement and full quantity within the authorized quota. -/
def classifiedExcise (g : CanonGlobal) (s : Spend) (x : SpendX) : Option Int :=
  if (g.year != 2025 && g.year != 2026) || s.quantity < 0 || s.amount < 0 then none
  else if s.good == .petrol || s.good == .diesel then
    if g.year == 2026 && s.good == .petrol &&
        !([CmGlobal.CmSub.«super», CmGlobal.CmSub.«superDiplomaticReciprocityQuota»].contains (CmGlobal.CmSub.ofText x.sub)) then none else
      some (if CmGlobal.CmSub.ofText x.sub == CmGlobal.CmSub.«diplomaticReciprocityQuota» ||
                (s.good == .petrol && CmGlobal.CmSub.ofText x.sub == CmGlobal.CmSub.«superDiplomaticReciprocityQuota») then 0
            else divR .down (s.quantity * (if s.good == .petrol then 110 else 65)) 1000)
  else if x.imported then none
  else if g.year == 2026 then none
  else
    let b := (s.amount / 1000) * 1000
    if s.good == .beer && s.quantity % 650 == 0 &&
        [CmGlobal.CmSub.«domesticBeer65clReturnableValue», CmGlobal.CmSub.«domesticBeer65clNonReturnableValue»].contains (CmGlobal.CmSub.ofText x.sub) then
      some (b / 4 + (s.quantity / 650) *
        (if CmGlobal.CmSub.ofText x.sub == CmGlobal.CmSub.«domesticBeer65clNonReturnableValue» then 90 else 75))
    else if s.good == .wine && CmGlobal.CmSub.ofText x.sub == CmGlobal.CmSub.«domesticWineReturnableValue» then
      some (b / 4 + divR .down (s.quantity * 2) 10)
    else if s.good == .spirits && CmGlobal.CmSub.ofText x.sub == CmGlobal.CmSub.«domesticWhiskyReturnableValue» then
      some (b / 4 + divR .down (s.quantity * 8) 10)
    else if s.good == .cigarettes && CmGlobal.CmSub.ofText x.sub == CmGlobal.CmSub.«domesticTobaccoValue» then
      some (divR .down (b * 30) 100)
    else none

def excise : Family :=
  { R4.exciseFamily "droit d'accises (CGI art. 142)" accises with
    run := fun y g k => (consumptionX g).flatMap fun (s, x) =>
      match classifiedExcise g s x with
      | some d =>
        [charge .excise "Droit d'accises / taxe spéciale sur les produits pétroliers" s.quantity id
          (fun _ => d) (bearer := .consumer)
          (statute := if g.year == 2026 then
            (if s.good == .diesel || s.good == .petrol then "CGI 2026 arts229,230bis,231,232: TSPP on diesel or super and qualified diplomatic exemption; https://www.impots.cm/" else "CGI 2026 arts135,139,141,142(8): classified domestic alcoholic beverages; https://www.impots.cm/")
          else "CGI arts135/139/141/142(8)-(9),229/230bis/231/232; LF2025 circular3.3/6.1; https://www.impots.cm/")]
      | none => R4.exciseCharges accises [s] (if x.imported then [s.good.name] else []) }


def consumptionNotes (g : CanonGlobal) : List String :=
  (if g.consumption.isEmpty then [] else
    if (consumptionX g).any (fun (s, x) => localStapleExempt g s x) then
      ["CGI art. 128: other VAT exemptions not read; specified local flour and maize bran exempt"]
    else ["CGI art. 128 (VAT exemptions) not read: every basket line at 17,5 % + 10 % CAC"])
  ++ (if (consumptionX g).any (fun (s, x) => (s.good == .beer || s.good == .wine || s.good == .spirits || s.good == .nonAlcoholic) && (classifiedExcise g s x).isNone) then
    ["CGI art. 142: unclassified drinks lack statutory value, manufacturing class or container facts; no excise computed"] else [])
  ++ (if g.year == 2026 && (consumptionX g).any (fun (s, x) => s.good == .beer && CmGlobal.CmSub.ofText x.sub == CmGlobal.CmSub.«domesticBeer65clNonReturnableValue») then
    ["CGI art. 228 octies/nonies: producer or importer environmental levy on non-returnable containers not modelled"] else [])
  ++ (if g.year == 2026 && (consumptionX g).any (fun (s, x) => s.good == .petrol && (classifiedExcise g s x).isNone) then
    ["taxe spéciale sur les produits pétroliers: 2026 petrol grade not modelled"] else [])
  ++ (if g.year != 2025 && g.year != 2026 && g.consumption.any (fun s => s.good == .petrol || s.good == .diesel) then
    ["taxe spéciale sur les produits pétroliers: rates outside 2025 and 2026 not established"] else [])

-- 100 imported cigarettes at 1 000 F: net of VAT and CAC 838, base 645, 30 % = 193; minimum 500
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges accises [{ good := .cigarettes, amount := 1000, quantity := 100000 }] ["cigarettes"]).map (·.due) == [500]
#guard (R4.exciseCharges accises [{ good := .cigarettes, amount := 1000, quantity := 100000 }]).map (·.due) == [193]
-- art. 142 (1) a) and C 54 (1): 17,5 % + 1,75 % = 19,25 % on the price before tax
#guard tva.embedded { good := .food, amount := 11925 } == 1925
#guard tva.embedded { good := .food, amount := 11924 } == 1924

end CmGlobal

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/cgi2026_dgi_full_20261211.txt: "aux secteurs à marge administrée visés à l’article 21 du Code Général des Impôts, les retenues visées ci-dessus sont effectuées aux taux ci-après : - 19,25% pour la TVA ; Code Général des Im", quoted): standard rate 19.25 % on a round base; a supply not listed for another rate (`.other`) of net 1,000,000 bears 192,500, and a tax-inclusive price of 1,192,500 holds 192,500
#guard CmGlobal.tva.outputTax [{ good := .other, net := 1000000 }] == 192500
#guard CmGlobal.tva.embedded { good := .other, amount := 1192500 } == 192500
-- B3 statute tests: end
