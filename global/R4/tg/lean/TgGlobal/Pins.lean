import TgGlobal.Model
import TgGlobal.Y2026.Model
import TgGlobal.Gambling

/-! # TgGlobal: exact-value pins for 2026 literal sites (O9B). Expected values from the law and hand arithmetic.
Law text: `law/tg_cgi_lpf_2025_otr_20261127.txt` (OTR, CGI et LPF 2025, sha256 7ef1a1cb55439d72...); LF 2026
(loi 2025-002) does not amend the articles pinned here (Y2026/Model.lean notes). -/

namespace TgGlobal.Pins
open TaxKernel TaxKernel.Global Lean

/-- Dues of the R4 excise rules on one consumption line. Test helper, no law figure. -/
def exc (g : Good) (amount qty : Int) : List Int :=
  (R4.exciseCharges TgGlobal.accises [{ good := g, amount := amount, quantity := qty }]).map (·.due)

-- provenance: statute (CGI art. 243 "Bières 20 %", "Autres boissons alcoolisées 60 %", "Tabacs 50 %", art. 195 TVA 18 %; price 1,234,567 incl. VAT: net 1,234,567 x 10,000 / 11,800 = 1,046,243; base 1,046,243 x 10,000 / 12,000 = 871,869, duty 20 % = 174,373; /16,000 = 653,901, 60 % = 392,340; /15,000 = 697,495, 50 % = 348,747)
#guard exc .beer 1234567 1000 == [174373] && exc .wine 1234567 1000 == [392340] && exc .spirits 1234567 1000 == [392340] && exc .cigarettes 1234567 1000 == [348747] && exc .tobaccoOther 1234567 1000 == [348747]

-- provenance: statute (CGI art. 241 "Supercarburant sans plomb 57,76 FCFA par litre; Gas-oil ou gazole 48,06 FCFA par litre": 7,654.321 l -> quantity 7,654,321 thousandths: 7,654,321 x 5,776 / 100,000 = 442,113.58 -> 442,113; x 4,806 / 100,000 = 367,866.67 -> 367,866)
#guard exc .petrol 9876543 7654321 == [442113] && exc .diesel 9876543 7654321 == [367866]

def g26 : CanonGlobal := { id := "x", year := 2026, household := { id := "x" } }

-- provenance: statute (CGI arts. 243, 245 "en régime intérieur, par le prix de vente sortie-usine, à l'exclusion de la taxe sur la valeur ajoutée": factory price 1,234,567: 20 % = 246,913.4 -> 246,913; 60 % = 740,740.2 -> 740,740; 50 % = 617,283.5 -> 617,283)
#guard TgGlobal.declaredDuty g26 { good := .beer, amount := 1234567, quantity := 1 } { sub := "statutoryExciseValue" } == some 246913 && TgGlobal.declaredDuty g26 { good := .spirits, amount := 1234567, quantity := 1 } { sub := "statutoryExciseValue" } == some 740740 && TgGlobal.declaredDuty g26 { good := .wine, amount := 1234567, quantity := 1 } { sub := "statutoryExciseValue" } == some 740740 && TgGlobal.declaredDuty g26 { good := .cigarettes, amount := 1234567, quantity := 1 } { sub := "statutoryExciseValue" } == some 617283

-- provenance: statute (CGI art. 243 n° 1 sweetened drinks 10 %, other non-alcoholic 5 %, TVA 18 %: 1,234,567 / 1.18 = 1,046,243; /1.10 = 951,130, 10 % = 95,113; /1.05 = 996,421, 5 % = 49,821.05 -> 49,821)
#guard (TgGlobal.beverageCharges 2026 { good := .nonAlcoholic, amount := 1234567, quantity := 1 } { sub := "sweetenedDrinks" }).map (·.due) == [95113] && (TgGlobal.beverageCharges 2026 { good := .nonAlcoholic, amount := 1234567, quantity := 1 } { sub := "otherNonAlcoholicDrinks" }).map (·.due) == [49821]

-- provenance: statute (CGI arts. 47, 80 personne physique 13 % on fixed-income products: bond gain 9,876,543 - 1,234,567 = 8,641,976 x 13 % = 1,123,456.88 -> 1,123,456)
#guard (TgGlobal.pv.run [] { g26 with disposals := [{ kind := .bonds, proceeds := 9876543, cost := 1234567 }] } []).map (·.due) == [1123456]

-- provenance: statute (CGI art. 79 dividends 13 %, art. 80 interest to a personne morale 6 %: 7,654,321 x 13 % = 995,061.73 -> 995,061; x 6 % = 459,259.26 -> 459,259)
#guard TgGlobal.retenues.amount {kind := .dividend, amount := 7654321} == 995061 && TgGlobal.retenues.amount {kind := .interest, toCompany := true, amount := 7654321} == 459259

def co (raw : Json) : CanonGlobal :=
  { id := "c", year := 2026, entity := .company, household := { id := "c" }, company := { turnover := 0, profit := 12345678, payroll := 0 }, raw := raw }

-- provenance: statute (CGI art. 113 "toute fraction du bénéfice imposable inférieure à mille (1 000) francs CFA est négligée", 27 %: 12,345,678 -> 12,345,000 x 27 % = 3,333,150 (> art. 120 minimum 20,000); same for a cooperative (art. 121 no minimum))
#guard (TgGlobal.corporate.run [] (co Json.null) []).map (·.due) == [3333150] && (TgGlobal.corporate.run [] (co (Json.mkObj [("entityKind", "cooperative")])) []).map (·.due) == [3333150]

def gamb : String := "{\"id\":\"t\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"gambling\":[{\"kind\":\"casino\",\"role\":\"operator\",\"organizerCountry\":\"TG\",\"operatorClass\":\"casino\",\"class\":\"otherGames\",\"grossReceipts\":7654321}]}"

-- provenance: statute (CGI arts. 230-233 "7% des recettes brutes pour les paris mutuels et les autres jeux": 7,654,321 x 7 / 100 = 535,802.47 -> 535,802)
#guard match Json.parse gamb with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (TgGlobal.Gambling.operatorLevies.flatMap (·.charges g)).map (·.due) == [535802]
    | .error _ => false)
  | .error _ => false

def pat (t : Int) : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { turnover := t, profit := 0, payroll := 0 }, raw := (Json.parse "{\"company\": {\"premisesRentalValue\": 0, \"premisesOwned\": false}}").toOption.getD Json.null }

-- provenance: statute (CGI art. 254 commerce column: "0,60 %" from 500 000 001, "0,65 %" from 10 000 000 001, "0,70 %" above 50 000 000 000, rate of the bracket on the whole turnover: 500,000,001 x 0.60 % = 3,000,000.006 -> 3,000,000; 10,000,000,001 x 0.65 % = 65,000,000; 50,000,000,001 x 0.70 % = 350,000,000)
#guard [500000001, 10000000001, 50000000001].map (fun t => (TgGlobal.patente.run [] (pat t) []).map (·.due)) == [[3000000], [65000000], [350000000]]

def veh (hp : Nat) : CanonGlobal := { id := "h", household := { id := "h" }, raw := (Json.parse s!"\{\"assets\": [\{\"kind\": \"vehicle\", \"value\": 1, \"fiscalHp\": {hp}}]}").toOption.getD Json.null }

-- provenance: statute (CGI art. 162 2) passenger vehicles: below 5 CV 5 000, 5-7 CV 10 000, 8-11 CV 15 000, 12-15 CV 20 000, 16-20 CV 30 000, above 20 CV 40 000)
#guard [4, 7, 11, 12, 15, 20, 21].map (fun h => (TgGlobal.tvm.run [] (veh h) []).map (·.due)) == [[5000], [10000], [15000], [20000], [20000], [30000], [40000]]

-- provenance: statute (CGI art. 23-3: pensions "dont le montant total annuel n'excède pas deux millions quatre cent mille (2 400 000) francs CFA" exempt; art. 27: 25 % retained between 2 400 000 and 3 600 000: 2,400,001 x 25 / 100 = 600,000)
#guard TgTax.pensionTaxable 2400000 == 0 && TgTax.pensionTaxable 2400001 == 600000

-- provenance: statute (CGI art. 90 "7% en ce qui concerne les cessions d'immeubles ... et d'actions ou de parts sociales": 7,654,321 x 7 / 100 = 535,802.47 -> 535,802)
#guard TgTax.gainTax 7654321 == 535802

end TgGlobal.Pins
