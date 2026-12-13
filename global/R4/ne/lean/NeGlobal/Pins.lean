import NeGlobal.Model
import NeGlobal.Y2026.Model

/-! # NeGlobal: exact-value pins for 2026 literal sites (O9D). Expected values from the law and hand arithmetic.
Law text: `law/ne_dgi_cgi2025_lf2025.txt` (DGI, Code Général des Impôts 2025, sha256 86eff99b2c5d883b...). The 2026
key carries these 2025 families (`Y2026/Model.lean`, `.same`); LF 2026 (ord. 2025-44,
`law/ne_ord2025-44_lf2026_finances-gouv_20261128.txt`) was searched for the articles pinned here and does not amend
their figures. Not pinned here (open, see O9D progress): CGI art. 175 floor "75 000 francs CFA" (model 150 000) and
art. 212 bands from 12 cv (law 30 000 / 45 000 / 60 000 / 80 000, model 25 000 / 35 000 / 45 000 / 60 000). -/

namespace NeGlobal.Pins
open TaxKernel TaxKernel.Global Lean

-- provenance: statute (CGI art. 226 "Le taux normal de la taxe sur la valeur ajoutée est de 19%. Toutefois, sont soumises à un taux réduit : - de 10% les activités de transport terrestre ... - de 10%, les activités de prestations d'hébergement et de restauration": 1 900 bp, 1 000 bp)
#guard NeGlobal.tva.rateOf .food == 1900 && NeGlobal.tva.rateOf .clothing == 1900 && NeGlobal.tva.rateOf .hotels == 1000 && NeGlobal.tva.rateOf .transport == 1000

/-- Dues of the excise rules on one consumption line. Test helper, no law figure. -/
def exc (g : Good) (amount qty : Int) : List Int :=
  (R4.exciseCharges NeGlobal.accises [{ good := g, amount := amount, quantity := qty }]).map (·.due)

-- provenance: statute (CGI art. 260 "Boissons non alcoolisées à l'exclusion de l'eau 15%", "Bières de malt, vins ... 45%", "spiritueux 50%", tabacs 50 %, art. 271 "Gas-oil, est de 7,5%", art. 226 TVA 19 %; price 1,234,567 incl. VAT: net 1,234,567 x 10,000 / 11,900 = 1,037,451; base /1.15 = 902,131, 15 % = 135,319; /1.45 = 715,483, 45 % = 321,967; /1.50 = 691,634, 50 % = 345,817; /1.075 = 965,070, 7,5 % = 72,380)
#guard exc .nonAlcoholic 1234567 1000 == [135319] && exc .beer 1234567 1000 == [321967] && exc .wine 1234567 1000 == [321967] && exc .spirits 1234567 1000 == [345817] && exc .cigarettes 1234567 1000 == [345817] && exc .tobaccoOther 1234567 1000 == [345817] && exc .petrol 1234567 1000 == [72380] && exc .diesel 1234567 1000 == [72380]

-- provenance: statute (CGI art. 74 "Le taux de l'impôt est fixé à : - 10% pour les dividendes": dividend 9,876,543 paid to an individual x 10 % = 987,654.3 -> 987,654)
#guard (NeGlobal.ircm.charges { turnover := 0, profit := 0, payroll := 0, paymentsAbroad := [{ kind := .dividend, amount := 9876543, toCompany := false }] }).map (·.due) == [987654]

def co (profit : Int) : CanonGlobal :=
  { id := "c", year := 2026, entity := .company, household := { id := "c" }, company := { turnover := 0, profit := profit, payroll := 0 } }

-- provenance: statute (CGI art. 27 "fixé à 30%, sans abattement, du bénéfice net imposable et arrondi au millier de francs inférieur": profit 12,345,678 -> 12,345,000 x 30 % = 3,703,500; no turnover, so the art. 37 minimum on turnover is 0)
#guard (NeGlobal.corporate.run [] (co 12345678) []).map (·.due) == [3703500]

/-- An individual with business income `se` and, when `t > 0`, the turnover `t` of activity `act`. Test helper. -/
def biz (se t : Int) (act : String) : CanonGlobal :=
  let ad : TaxKernel.Adult := { selfEmployment := se }
  let r : Lean.Json := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("businessActivity", Lean.Json.str act), ("businessRevenue", Lean.toJson t)]])]
  let hh : TaxKernel.HouseholdLine := { id := "h", adults := [ad], raw := r }
  { id := "h", year := 2026, household := hh }
def isbI (se t : Int) (act : String) : List (Int × Int) :=
  (NeGlobal.isbIndividual.run [] (biz se t act) []).map fun c => (c.due, c.base)

-- provenance: statute (CGI art. 27 "30%, sans abattement, du bénéfice net imposable et arrondi au millier de francs inférieur", art. 197 turnover of at least 50 million: profit 98,765,432 -> base 98,765,000 x 30 % = 29,629,500)
#guard isbI 98765432 0 "services" == [(29629500, 98765000)]

def syn (act : String) (t : Int) : Int := ((isbI 1 t act).head?.map (·.1)).getD (-1)

-- provenance: statute (CGI art. 199 TABLEAU M 1 négoce "0 à 1 000 000 30 000; 1 000 001 à 2 500 000 45 000; 2 500 001 à 5 000 000 65 000; 5 000 001 à 7 500 000 90 000; 7 500 001 à 10 000 000 150 000; 10 000 001 à 15 000 000 200 000; 15 000 001 à 20 000 000 275 000; 20 000 001 à 25 000 000 325 000; 25 000 001 à 30 000 000 400 000"; each upper bound + 1 falls in the next band; art. 199 bis 3 % above 30 000 000: 30,000,001 x 3 / 100 = 900,000.03 -> 900,000; 41,234,567 x 3 % = 1,237,037)
#guard [1, 1000000, 1000001, 2500001, 5000001, 7500001, 10000001, 15000001, 20000001, 25000001, 30000000, 30000001, 41234567].map (syn "goods") == [30000, 30000, 45000, 65000, 90000, 150000, 200000, 275000, 325000, 400000, 400000, 900000, 1237037]

-- provenance: statute (CGI art. 199 TABLEAU M 2 autres activités "0 à 1 000 000 40 000; 1 000 001 à 2 500 000 60 000; 2 500 001 à 5 000 000 85 000; 5 000 001 à 10 000 000 125 000; 10 000 001 à 15 000 000 175 000; 15 000 001 à 20 000 000 250 000; 20 000 001 à 25 000 000 350 000; 25 000 001 à 30 000 000 450 000"; art. 199 bis 5 % above 30 000 000: 30,000,001 x 5 / 100 = 1,500,000.05 -> 1,500,000; 41,234,567 x 5 % = 2,061,728)
#guard [1, 1000001, 2500001, 5000001, 10000001, 15000001, 20000001, 25000001, 30000001, 41234567].map (syn "services") == [40000, 60000, 85000, 125000, 175000, 250000, 350000, 450000, 1500000, 2061728]

def pat (t : Int) : CanonGlobal := { id := "c", year := 2026, entity := .company, household := { id := "c" }, company := { turnover := t, profit := 0, payroll := 0 }, raw := (Json.parse "{\"company\": {\"premisesRentalValue\": 0, \"premisesOwned\": false}}").toOption.getD Json.null }
def tp (t : Int) : Int := (((NeGlobal.taxePro.run [] (pat t) []).map (·.due)).head?).getD (-1)

-- provenance: statute (CGI art. 175 "un pour mille (1‰) du chiffre d'affaires"; plafonds "Jusqu'à 10 milliards 3.000.000; Supérieur à 10 milliards et inférieur ou égal à 30 milliards 7.000.000; Supérieur à 30 milliards et inférieur ou égal à 50 milliards 15.000.000; Supérieur à 50 milliards 30.000.000": 1,234,567,890 x 1‰ = 1,234,567; 9,876,543,210 x 1‰ = 9,876,543 > 3,000,000; 10,000,000,001 -> 7,000,000; 30,000,000,001 -> 15,000,000; 50,000,000,001 -> 30,000,000)
#guard [1234567890, 9876543210, 10000000000, 10000000001, 30000000000, 30000000001, 50000000000, 50000000001].map tp == [1234567, 3000000, 3000000, 7000000, 7000000, 15000000, 15000000, 30000000]

def veh (hp : Nat) : CanonGlobal := { id := "h", year := 2026, household := { id := "h" }, raw := (Json.parse s!"\{\"assets\": [\{\"kind\": \"vehicle\", \"value\": 1, \"fiscalHp\": {hp}}]}").toOption.getD Json.null }

-- provenance: statute (CGI art. 212 "de 1 à 2 cv 5 000 F CFA; de 3 à 6 cv 15 000 F CFA; de 7 à 11 cv 20 000 F CFA")
#guard [1, 2, 3, 6, 7, 11].map (fun hp => (NeGlobal.vignette.run [] (veh hp) []).map (·.due)) == [[5000], [5000], [15000], [15000], [20000], [20000]]

-- provenance: statute (CGI art. 74 "10% pour les dividendes"; art. 80 "il est de 10% pour les intérêts ... des comptes de dépôts": dividends 9,876,543 x 10 % = 987,654; interest 1,234,567 x 10 % = 123,456; no wages, so no ITS and no CNSS)
#guard (NeTax.out { id := "x", dividends := 9876543, interest := 1234567 }).incomeTax == 1111110

end NeGlobal.Pins

namespace NeGlobal.Pins
open TaxKernel TaxKernel.Global Lean
-- provenance: statute (CGI 2025 art. 175 "un pour mille (1‰) du chiffre d'affaires ... sans toutefois être inférieur à 75 000 francs CFA": 61,234,567 x 1‰ = 61,234 < 75,000 -> 75,000; 76,543,210 x 1‰ = 76,543 > 75,000 -> 76,543)
#guard [61234567, 76543210].map tp == [75000, 76543]
-- provenance: statute (CGI 2025 art. 212 "de 12 à 14 cv 30 000 F CFA; de 15 à 19 cv 45 000 F CFA; de 20 à 24 cv 60 000 F CFA; de 25 cv et plus 80 000 F CFA")
#guard [12, 14, 15, 19, 20, 24, 25, 37].map (fun hp => (NeGlobal.vignette.run [] (veh hp) []).map (·.due)) == [[30000], [30000], [45000], [45000], [60000], [60000], [80000], [80000]]
end NeGlobal.Pins
