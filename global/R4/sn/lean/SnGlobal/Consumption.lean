import SnGlobal.Sub
import R4Common
import R4Common.K21
import TaxKernel.WellFormed

/-!
# Senegal 2025: VAT (5111) and excises (5121)

Source: Code général des impôts (loi n° 2012-31 du 31 décembre 2012), "CGI annoté Janvier 2025" (DGID), which carries
the LFI 2025 (loi n° 2025-02 du 6 janvier 2025) amendments: `world/B07-west-africa-fr-pt/sn/src/CGI-2025.txt`.

* **TVA** art. 369: "Le taux de la TVA est fixé à 18%. … Ce taux est réduit à 10% pour les prestations fournies par
  les établissements d'hébergement touristique agréés."
  Exemptions, art. 361: 1) hospitalisation and care by the medical professions; 2) "les livraisons de médicaments et
  produits pharmaceutiques"; 3) "les livraisons de produits alimentaires non transformés et de première nécessité"
  (list: arrêté n° 3517 of 11 March 2013: cereals except luxury rice, vegetables, legumes, fresh meat, eggs, fish,
  unprocessed milk); 4) "l'enseignement scolaire ou universitaire"; 5) water and electricity only within the social
  tranche; 6) "les opérations financières et les prestations d'assurance et de réassurance, qui sont imposables à une
  taxation spécifique" (TAF, art. 404: 17 %); 11) "les locations d'immeubles nus à usage d'habitation"; 20) public
  passenger transport (unless the option of art. 353); 24) "le gaz butane à usage domestique" (bottles ≤ 38 kg).
* **Taxe sur les boissons** art. 413 (loi 2023-18, LFI 2025): "a) 50 % pour les alcools et liquides alcoolisés.
  Toutefois, pour les boissons alcoolisées produites localement, le taux est de 25 %"; additional tax "800 FCFA par
  litre d'alcool pour les alcools d'un tirage supérieur à 6° d'alcool et inférieur ou égal à 15°; 3 000 FCFA par litre
  d'alcool pour les alcools d'un tirage supérieur à 15°"; "b) 5 % pour les autres boissons et liquides".
* **Taxe sur les tabacs** art. 434 (LFI 2025): "Le taux de la taxe est fixé à 70%."
* Base of the specific taxes, art. 408: "le prix normal de vente tous frais et taxes compris, à l'exclusion de la taxe
  sur la valeur ajoutée et de la taxe spécifique elle-même" (import: customs value plus duties): `R4.Exc`.
* **Taxe sur les produits pétroliers** art. 444: "21.665 FCFA par hectolitre pour le super carburant … 10.395 FCFA par
  hectolitre pour le gasoil", the amount "diminué … de 1 000 francs par hectolitre représentatif de la taxe annuelle
  sur les véhicules": 206,65 FCFA per litre of super, 93,95 per litre of gas oil.
-/

namespace SnGlobal
open TaxKernel TaxKernel.Global

def tva : Vat :=
  { name := "Taxe sur la valeur ajoutée", standard := 1800, reduced := 1000,
    classOf := fun gd => match gd with
      | .health | .medicines | .education | .financial | .insurance | .rent | .transport | .gas => .exempt
      | .hotels => .reduced
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem tva_valid : TaxKernel.Global.Vat.wf tva = true := by decide

def vat : Family := R4.vatFamily tva
  "CGI art. 369 (18 %; 10 % approved tourist accommodation), art. 361 1), 2), 4), 6), 11), 20), 24) (exemptions)"

/-- art. 413 a): 50 % (25 % for local production) plus the additional tax per litre of alcohol by strength band. -/
def alcohol : List R4.Exc :=
  [Good.beer, .wine, .spirits].flatMap fun gd =>
    [(false, 2500, "25 %, local"), (true, 5000, "50 %")].flatMap fun (imp, r, rs) =>
      [(-1, 600, 0, ""), (600, 1500, 800, " + 800 FCFA/l of alcohol (6°-15°)"), (1500, 100000, 3000, " + 3 000 FCFA/l of alcohol (> 15°)")].map
        fun (lo, hi, sp, ss) =>
          { good := gd, name := "Taxe sur les boissons (alcools)", advBp := r, perUnitNum := sp, onPureAlcohol := true,
            vatBp := 1800, minAbvBp := lo, maxAbvBp := hi, imported := some imp,
            statute := s!"CGI art. 413 a) ({rs}{ss}), art. 408 (base)" }

def accises : List R4.Exc :=
  alcohol ++
  [ { good := .nonAlcoholic, name := "Taxe sur les boissons (autres)", advBp := 500, vatBp := 1800,
      statute := "CGI art. 413 b) (5 %)" },
    { good := .cigarettes, name := "Taxe sur les tabacs", advBp := 7000, vatBp := 1800, statute := "CGI art. 434 (70 %), art. 408" },
    { good := .tobaccoOther, name := "Taxe sur les tabacs", advBp := 7000, vatBp := 1800, statute := "CGI art. 434 (70 %), art. 408" },
    { good := .petrol, name := "Taxe sur les produits pétroliers", perUnitNum := 20665, perUnitDen := 100, vatBp := 1800,
      statute := "CGI art. 444 (21.665 FCFA/hl super carburant less 1 000 FCFA/hl)" },
    { good := .diesel, name := "Taxe sur les produits pétroliers", perUnitNum := 9395, perUnitDen := 100, vatBp := 1800,
      statute := "CGI art. 444 (10.395 FCFA/hl gasoil less 1 000 FCFA/hl)" } ]

/-- Loi n° 2025-17 du 27 septembre 2025 modifiant le CGI (JO n° 7853 du 2 octobre 2025; fix2025/sn_src/jo7853.txt), art. 6:
"« Article 413.- a) 65% pour les alcools et liquides alcoolisés. Toutefois, pour les boissons alcoolisées produites
localement, le taux de la taxe est de 40% »"; art. 7: "« Article 434. - Le taux de la taxe est fixé à 100% »". It sets no
date of its own ("La présente loi sera exécutée comme loi de l'Etat"), so loi n° 70-14 du 6 février 1970 art. 2 applies:
"exécutoires ... dans la région du Cap-Vert ... le 3ème jour suivant la date du dépôt" of the JO (5th day elsewhere).
Taken as 5 October 2025 (deposit = the JO's date, 2 October; B). The per-litre additions of art. 413 a) are not amended.
FIXES_2025 batch 3 (row 24). `accises` stays the list in force to 4 October 2025 (the Y2026 key builds on it). -/
-- L057 D5: the day as a typed value (table bounds); its text below for the input-date tests
def loi17Day : TaxKernel.Global.CalDay := TaxKernel.Global.CalDay.ymd 2025 10 5
def loi17From : String := loi17Day.iso

def loi17Ref : String :=
  "; from 5.10.2025: Loi n° 2025-17 du 27.9.2025 (JO n° 7853 du 2.10.2025; loi n° 70-14 art. 2: 3rd day after the JO's deposit, taken as 2.10.2025: B)"

def loi17Goods (e : R4.Exc) : Bool :=
  e.good == .beer || e.good == .wine || e.good == .spirits || e.good == .cigarettes || e.good == .tobaccoOther

/-- the rates of Loi n° 2025-17 art. 6 (art. 413 a) first alinéa) and art. 7 (art. 434) -/
def accisesLoi17 : List R4.Exc :=
  (accises.filter loi17Goods).map fun e =>
    if e.good == .cigarettes || e.good == .tobaccoOther then { e with advBp := 10000, statute := "CGI art. 434 (100 %, art. 7), art. 408" ++ loi17Ref }
    else if e.imported == some true then { e with advBp := 6500, statute := e.statute ++ "; 65 % (art. 6)" ++ loi17Ref }
    else { e with advBp := 4000, statute := e.statute ++ "; local 40 % (art. 6)" ++ loi17Ref }

/-- the rules by date: the changed goods at the LFI 2025 rates to 4.10.2025 and at Loi 2025-17's from 5.10.2025 (an undated line is taken for each window's share of the year) -/
def accisesD : List ExciseRule :=
  accises.map (fun e => if loi17Goods e then { e.toRule with validTo := some loi17Day } else e.toRule)
    ++ accisesLoi17.map fun e => { e.toRule with validFrom := some loi17Day }

/-- Official DGID CGI annotated January2025, arts408-410,412-413,434,444.
https://www.dgid.sn/ ; held world/B07-west-africa-fr-pt/sn/src/CGI-2025.txt.
Explicit statutory values exclude VAT and the specific duty. Tobacco eligibility includes the
280XOF/20-stick floor and confirmation that an earlier higher base has not been reduced.
Fuel categories establish grade and absence of a further parafiscal road levy. -/
def declaredBeerBasis (spend : Spend) (facts : SpendX) : Bool :=
  SnGlobal.SnSub.ofText facts.sub == SnGlobal.SnSub.«domesticStatutoryValue» && spend.good == .beer && !facts.imported &&
    spend.abvBp > 100 && spend.abvBp <= 600 && spend.amount >= 0

def classifiedDuty2025 (s : Spend) (x : SpendX) : Option Int :=
  if SnGlobal.SnSub.ofText x.sub == SnGlobal.SnSub.«actualExport» && [Good.beer, .wine, .spirits, .cigarettes].contains s.good then some 0
  else if SnGlobal.SnSub.ofText x.sub == SnGlobal.SnSub.«pureCider» && s.good == .wine then some 0
  else if declaredBeerBasis s x then
    some (divR .down (s.amount * 25) 100)
  else if SnGlobal.SnSub.ofText x.sub == SnGlobal.SnSub.«statutoryValueFloorConfirmed» && s.good == .cigarettes &&
      s.amount >= 0 && s.amount * 20000 >= pos s.quantity * 280 then
    some (divR .down (s.amount * 70) 100)
  else if s.good == .petrol && SnGlobal.SnSub.ofText x.sub == SnGlobal.SnSub.«superNoRoadLevy» then
    some (divR .down (pos s.quantity * 20665) 100000)
  else if s.good == .petrol && SnGlobal.SnSub.ofText x.sub == SnGlobal.SnSub.«ordinaryNoRoadLevy» then
    some (divR .down (pos s.quantity * 18847) 100000)
  else if s.good == .diesel && SnGlobal.SnSub.ofText x.sub == SnGlobal.SnSub.«standardNoRoadLevy» then
    some (divR .down (pos s.quantity * 9395) 100000)
  else none

def exciseOnLine (rules : List ExciseRule) (year : Nat) (spend : Spend) (facts : SpendX) : List Charge :=
  (rules.filter (·.appliesTo year spend facts)).map fun rule =>
    if declaredBeerBasis spend facts && (year == 2026 ||
        (facts.date.text >= loi17From && (dayOfYear? year facts.date.text).isSome)) then
      charge .excise rule.name spend.amount id (fun base => divR .down (base * rule.adValoremBp) BP)
        (event := facts.sub) (bearer := .consumer)
        (statute := "CGI art. 408, 411, 413(a); loi 2025-17 art. 6 : valeur imposable hors TVA et taxe spécifique")
    else rule.toCharge year spend facts

def excise : Family :=
  { exciseRuleFamily "taxes spécifiques (CGI livre II titre II)" accisesD with
    run := fun _ g _ => (consumptionX g).flatMap fun (s, x) =>
      match (if g.year == 2025 && x.date.text >= "2025-02-01" && x.date.text < loi17From
        then classifiedDuty2025 s x else none) with
      | some due => [charge .excise "Taxe specifique (categorie declaree)" s.amount id
          (fun _ => due) (bearer := .consumer)
          (statute := "CGI Jan2025arts408-410,412(3),413,434,444; Arrete19479/2018art2-3; https://www.dgid.sn/")]
      | none => exciseOnLine accisesD g.year s x }

def excDT (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- FIXES_2025 batch 3: 18 alcohol bands and 2 tobacco lines take the Loi 2025-17 rates from 5.10.2025
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard accisesLoi17.length == 20
#guard accisesD.length == accises.length + 20
-- cigarettes 11 800 paid on 4.10.2025: 70 % (net of VAT 10 000 / 1.7 x 0.7)
#guard (exciseRuleCharges accisesD (excDT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"year\":2025,\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":11800,\"quantity\":20000,\"date\":\"2025-10-04\"}]}")).map (·.due) == [4117]
-- the same on 5.10.2025: 100 % (10 000 / 2)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges accisesD (excDT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"year\":2025,\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":11800,\"quantity\":20000,\"date\":\"2025-10-05\"}]}")).map (·.due) == [5000]
-- undated 365 000: 277/365 at 70 %, 88/365 at 100 %
#guard (exciseRuleCharges accisesD (excDT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"year\":2025,\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":365000,\"quantity\":365000}]}")).map (·.due) == [96659, 37288]
-- local beer 1 180 on 5.10.2025: 40 % (1 000 / 1.4 x 0.4)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges accisesD (excDT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"year\":2025,\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"amount\":1180,\"quantity\":1000,\"abvBp\":500,\"date\":\"2025-10-05\"}]}")).map (·.due) == [285]
-- imported beer on 5.10.2025: 65 %
#guard (exciseRuleCharges accisesD (excDT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"year\":2025,\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"amount\":1180,\"quantity\":1000,\"abvBp\":500,\"imported\":true,\"date\":\"2025-10-05\"}]}")).map (·.due) == [393]
-- imported beer on 30.9.2025: 50 % as before
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges accisesD (excDT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"year\":2025,\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"amount\":1180,\"quantity\":1000,\"abvBp\":500,\"imported\":true,\"date\":\"2025-09-30\"}]}")).map (·.due) == [333]
-- imported wine 12 % on 1.12.2025: 65 % + 800 FCFA/l of alcohol (96)
#guard (exciseRuleCharges accisesD (excDT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"year\":2025,\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"wine\",\"amount\":3540,\"quantity\":1000,\"abvBp\":1200,\"imported\":true,\"date\":\"2025-12-01\"}]}")).map (·.due) == [1240]
-- soft drinks not amended (5 %)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges accisesD (excDT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"year\":2025,\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"nonAlcoholic\",\"amount\":1180,\"quantity\":1000,\"date\":\"2025-10-05\"}]}")).map (·.due) == [47]
#guard (exciseRuleCharges accisesD (excDT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"year\":2025,\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":11800,\"quantity\":20000,\"date\":\"2025-10-05\"}]}")).map (·.statute.startsWith "CGI art. 434 (100 %, art. 7)") == [true]

/-- kernel 2.1 `ExciseRule` (value before tax) gives the R4 figures on a mixed basket (local and imported). -/
def excT : CanonGlobal := { id := "x", household := { id := "x" }, consumption := [{ good := .beer, amount := 1180, quantity := 1000, abvBp := 500 }, { good := .wine, amount := 3540, quantity := 1000, abvBp := 1200 }, { good := .spirits, amount := 9000, quantity := 700, abvBp := 4000 }, { good := .cigarettes, amount := 1500, quantity := 20000 }, { good := .petrol, amount := 100000, quantity := 100000 }, { good := .nonAlcoholic, amount := 1180, quantity := 1000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges (accises.map R4.Exc.toRule) excT).map (·.due) == (R4.exciseCharges accises excT.consumption).map (·.due)

def consumptionNotes (g : CanonGlobal) : List String :=
  (if g.consumption.any (·.good == .food) then
     ["CGI art. 361 3): unprocessed staple foods (arrêté n° 3517 of 2013 list) are VAT-exempt; the basket's food line is taxed as processed food (18 %)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .water || s.good == .electricity) then
     ["CGI art. 361 5): water and electricity within the social tranche are exempt; the tranche is set by arrêté (not read): taxed at 18 %"] else [])
  ++ (if g.consumption.any (fun s => s.good == .financial || s.good == .insurance) then
     ["taxe sur les activités financières (CGI art. 404, 17 %) and insurance taxes: not modelled in the basket"] else [])

-- 1 180 FCFA of soft drinks: net of VAT 1 000, base 952, 5 % = 47
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges accises [{ good := .nonAlcoholic, amount := 1180, quantity := 1000 }]).map (·.due) == [47]
-- imported beer at 5 % vol (≤ 6°): 50 % only; local beer 25 %; imported wine at 12 %: 50 % + 800 FCFA per litre of
-- alcohol (0,12 l per litre: 96)
#guard (R4.exciseCharges accises [{ good := .beer, amount := 1180, quantity := 1000, abvBp := 500 }] ["beer"]).map (·.due) == [333]
#guard (R4.exciseCharges accises [{ good := .beer, amount := 1180, quantity := 1000, abvBp := 500 }]).map (·.due) == [200]
#guard (R4.exciseCharges accises [{ good := .wine, amount := 3540, quantity := 1000, abvBp := 1200 }] ["wine"]).map (·.due) == [96 + 968]
-- the 15° edge: a 15 % vol wine is in the 800 band, 15,01 % in the 3 000 band
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges accises [{ good := .wine, amount := 0, quantity := 1000, abvBp := 1500 }]).map (·.due) == [120]
#guard (R4.exciseCharges accises [{ good := .wine, amount := 0, quantity := 1000, abvBp := 1501 }]).map (·.due) == [450]
-- art. 444: 100 litres of super pay 21 665 − 1 000 = 20 665 FCFA
#guard (R4.exciseCharges accises [{ good := .petrol, amount := 100000, quantity := 100000 }]).map (·.due) == [20665]
#guard tva.embedded { good := .food, amount := 11800 } == 1800
#guard tva.embedded { good := .hotels, amount := 11000 } == 1000
#guard tva.embedded { good := .medicines, amount := 11800 } == 0

end SnGlobal

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3, applied by B4; not the model's output)
-- provenance: statute (law/sn_cgi2025_dgid_20261005.txt: "es, selon les mêmes modalités que lesdits biens au moment de leur mise à la consommation. SECTION IV : TAUX Article 369. Le taux de la TVA est fixé à 18%. (Loi n° 2015-06 du 23 mars 2015). C", quoted): standard rate 18 % on a round base; a supply not listed for another rate (`.other`) of net 1,000,000 bears 180,000, and a tax-inclusive price of 1,180,000 holds 180,000
#guard SnGlobal.tva.outputTax [{ good := .other, net := 1000000 }] == 180000
#guard SnGlobal.tva.embedded { good := .other, amount := 1180000 } == 180000
-- B3 statute tests: end
