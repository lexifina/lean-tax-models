import BjGlobal.Consumption
import BjGlobal.Other
import BjGlobal.ShareIncome
import BjGlobal.Z1Records5
import BjGlobal.Model
import BjTax.Verify

/-! # BJ pins (ltm-o7c, 2026-12-13): exact-value tests for literals of the 2026 path that a +1 change did not break
(probe/bj.survivors.tsv). Expected values are worked by hand from the CGI 2026 (DGI edition, LF 2025-22),
law/bj_cgi2026_dgi_lf2025-22_20261127.txt; they are not the model's own output. Inputs are non-round. -/

namespace BjGlobal.Pins
open TaxKernel TaxKernel.Global

/- Wine 1 234 567 F incl. VAT: net of VAT 1234567*10000/11800 = 1046243; excise base 1046243/1.15 = 909776;
15 % = 136466. Pins vatBp 1800 (art. 241) on the alcohol lines. -/
-- provenance: statute (CGI 2026 art. 241 "fixé à 18%"; art. 277 2) "boissons alcoolisées : 15 %")
#guard (R4.exciseCharges accises [{ good := .wine, amount := 1234567, quantity := 1000 }]).map (·.due) == [136466]
-- provenance: statute (CGI 2026 art. 241 "fixé à 18%"; art. 277 2) "boissons alcoolisées : 15 %")
#guard (R4.exciseCharges accises [{ good := .beer, amount := 1234567, quantity := 1000 }]).map (·.due) == [136466]
-- provenance: statute (CGI 2026 art. 241 "fixé à 18%"; art. 277 2) "boissons alcoolisées : 15 %")
#guard (R4.exciseCharges accises [{ good := .spirits, amount := 1234567, quantity := 1000 }]).map (·.due) == [136466]
/- Cigarettes 1 234 567: net 1046243; /1.40 = 747316; 40 % = 298926. -/
-- provenance: statute (CGI 2026 art. 241 "fixé à 18%"; art. 277 1) "cigarettes, cigares ... : 40%")
#guard (R4.exciseCharges accises [{ good := .cigarettes, amount := 1234567, quantity := 1000 }]).map (·.due) == [298926]
-- provenance: statute (CGI 2026 art. 241 "fixé à 18%"; art. 277 1) "tabac à fumer et autres succédanés de tabacs : 40%")
#guard (R4.exciseCharges accises [{ good := .tobaccoOther, amount := 1234567, quantity := 1000 }]).map (·.due) == [298926]
/- Soft drink 1 234 567: net 1046243; /1.07 = 977797; 7 % = 68445. -/
-- provenance: statute (CGI 2026 art. 241 "fixé à 18%"; art. 277 3) "boissons non alcoolisées à l'exception de l'eau non gazéifiée : 7%")
#guard (R4.exciseCharges accises [{ good := .nonAlcoholic, amount := 1234567, quantity := 1000 }]).map (·.due) == [68445]

def g26 : CanonGlobal := { id := "h", year := 2026, household := { id := "h" } }
/- Declared statutory excise value 1 234 567: 40 % = 493826.8, rounded down 493826. -/
-- provenance: statute (CGI 2026 art. 277 1) "cigarettes ... : 40%")
#guard declaredDuty2025 g26 { good := .cigarettes, amount := 1234567, quantity := 1000 } { sub := "statutoryExciseValue" } == some 493826
/- 15 % of 1 234 567 = 185185.05, rounded down 185185. -/
-- provenance: statute (CGI 2026 art. 277 2) "boissons alcoolisées : 15 %")
#guard declaredDuty2025 g26 { good := .beer, amount := 1234567, quantity := 1000 } { sub := "statutoryExciseValue" } == some 185185

def patA : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { turnover := 1000000000, profit := 0, payroll := 0 }, raw := (Lean.Json.parse "{\"company\": {\"premisesRentalValue\": 0, \"premisesOwned\": false}}").toOption.getD Lean.Json.null }
def patB : CanonGlobal := { patA with company := { turnover := 1000000001, profit := 0, payroll := 0 } }
/- Turnover exactly 1 000 000 000: fixed duty 70 000; proportional duty minimum a third = 23333. -/
-- provenance: statute (CGI 2026 art. 202 "inférieur ou égal à un milliard ... 70 000"; art. 205 minimum un tiers du droit fixe)
#guard (patente.run [] patA []).map (·.due) == [70000, 23333]
/- Turnover 1 000 000 001: 70 000 + 10 000 for the started billion = 80 000; a third = 26666. -/
-- provenance: statute (CGI 2026 art. 202 "10 000 francs CFA par milliard ou fraction de milliard supplémentaire")
#guard (patente.run [] patB []).map (·.due) == [80000, 26666]

def tvmB : CanonGlobal := { id := "h", household := { id := "h" }, raw := (Lean.Json.parse "{\"assets\": [{\"kind\": \"vehicle\", \"value\": 1, \"fiscalHp\": 7}, {\"kind\": \"vehicle\", \"value\": 1, \"fiscalHp\": 10}, {\"kind\": \"vehicle\", \"value\": 1, \"fiscalHp\": 11}, {\"kind\": \"vehicle\", \"value\": 1, \"fiscalHp\": 15}]}").toOption.getD Lean.Json.null }
/- Band edges 7, 10, 11, 15 CV -> 20 000, 30 000, 40 000, 40 000. -/
-- provenance: statute (CGI 2026 art. 168 1) "inférieure ou égale à 7 chevaux : 20 000 francs CFA ; de 8 à 10 chevaux : 30 000 ; de 11 à 15 chevaux : 40 000")
#guard (tvm.run [] tvmB []).map (·.due) == [20000, 30000, 40000, 40000]

/- Cash receipt 100 001 (above 100 000): 100 F + 1 % of 100 001 = 1000. -/
-- provenance: statute (CGI 2026 art. 423 4) b) "1% du montant total du paiement lorsque les sommes sont supérieures à cent mille (100 000)")
#guard Z1Records5.dues Z1Records5.family26 (Z1Records5.gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":100001,\"paymentMethod\":\"cash\",\"date\":\"2026-03-01\"}]}") == [100, 1000]
/- Share transfer deed: fixed duty 10 000. -/
-- provenance: statute (CGI 2026 art. 348 "droit fixe de dix mille (10 000)" ... "4) les actes portant cession d'actions")
#guard Z1Records5.dues Z1Records5.family26 (Z1Records5.gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"shareTransfer\",\"amount\":5000000,\"date\":\"2026-03-01\"}]}") == [10000]

-- 2025 key (levies25; CGI 2026 edition notes art. 423 last modified by LF 2025, in force 1.1.2025, so 2025 = 2026)
-- provenance: statute (CGI 2026 art. 423 4) b) "1% du montant total du paiement lorsque les sommes sont supérieures à cent mille (100 000)")
#guard Z1Records5.dues Z1Records5.family25 (Z1Records5.gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":100001,\"paymentMethod\":\"cash\",\"date\":\"2025-03-01\"}]}") == [100, 1000]
-- provenance: statute (CGI 2026 art. 348 "droit fixe de dix mille (10 000)" ... "4) les actes portant cession d'actions")
#guard Z1Records5.dues Z1Records5.family25 (Z1Records5.gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"shareTransfer\",\"amount\":5000000,\"date\":\"2025-03-01\"}]}") == [10000]

/- Dividends 1 234 567: 10 % = 123456.7, rounded down 123456. -/
-- provenance: statute (CGI 2026 art. 86 2) 10 % on revenus des valeurs mobilières other than those in 1))
#guard BjTax.Verify.fig [] "ircm" "{\"id\":\"a\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":0,\"selfEmployment\":0,\"pension\":0}],\"married\":false,\"children\":[],\"interest\":0,\"dividends\":1234567,\"capitalGains\":0,\"rentalIncome\":0,\"charitable\":0,\"pensionContributions\":0}" == 123456

def shareG : CanonGlobal := { id := "h", year := 2026, household := { id := "h" }, disposals := [{ kind := .unlistedShares, proceeds := 1234560, cost := 0 }] }
/- Gain 1 234 560 on shares by an individual: 5 % = 61728. Pins ShareIncome rate 500 bp. -/
-- provenance: statute (CGI 2026 art. 86 1) "5% pour ... les plus-values dégagées lors des cessions d'actions par les particuliers")
#guard ((ShareIncome.individualFamily model).run [] shareG []).map (·.due) == [61728]

end BjGlobal.Pins
