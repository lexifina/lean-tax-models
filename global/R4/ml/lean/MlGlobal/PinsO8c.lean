import MlGlobal.Model
import MlGlobal.Y2026.Model

/-! # ML pins (O8C): exact-value tests of the 2026 literal sites; expected values from the statute and hand arithmetic
(XOF). Law text: exchange/law/ML/CGI.html (DGI consolidation of 23 Aug 2017, sha256 32cbd24e; carried to 2026: the
Y2026 model records no amendment of these articles in the JO 2025-26 screen, LF 2026 = Loi 2025-056). -/

namespace MlGlobal.PinsO8c
open TaxKernel TaxKernel.Global

def co (p : Int) : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := p, employees := 10 } }
def hi (k : IncomeKind) (a : Int) : CanonGlobal := { id := "h", household := { id := "h" }, incomes := [{ kind := k, amount := a }] }
def veh (hp : Nat) : CanonGlobal := { id := "h", household := { id := "h" }, raw := (Lean.Json.parse s!"\{\"assets\": [\{\"kind\": \"vehicle\", \"value\": 1, \"fiscalHp\": {hp}}]}").toOption.getD Lean.Json.null }

-- provenance: statute (CGI art. 10, sha8 32cbd24e: «0 à 330.000 : 0 % ; 330.001 à 578.400 : 5 % ; 578.401 à 1.176.400 : 12 % ; 1.176.401 à 1.789.733 : 18 % ; 1.789.734 à 2.384.195 : 26 % ; 2.384.196 à 3.494.130 : 31 % ; au-delà de 3.494.130 : 37 %»; art. 12-A «réduit de deux points»: income 4,123,457: 248,400x5% = 12,420; 598,000x12% = 71,760; 613,333x18% = 110,399.94; 594,462x26% = 154,560.12; 1,109,935x31% = 344,079.85; 629,327x37% = 232,850.99; sum 926,070.90 -> 926,070; less 2% x 4,123,457 = 82,469 -> 843,601)
#guard MlTax.its false 0 4123457 == 843601
-- provenance: statute (CGI art. 11 «marié(e), sans enfant à charge : 10 %»: 926,070 - 92,607 = 833,463; - 82,469 = 750,994)
#guard MlTax.its true 0 4123457 == 750994
-- provenance: statute (CGI art. 11 «par enfant à charge, jusqu'au dixième inclus : 2,5 %»: 3 children 17.5 %: 926,070 x 17.5 % = 162,062.25 -> 162,062; 764,008 - 82,469 = 681,539)
#guard MlTax.its true 3 4123457 == 681539
-- provenance: statute (CGI art. 11 «jusqu'au dixième inclus»: 12 children count as 10, 35 %: 926,070 x 35 % = 324,124.5 -> 324,124; 601,946 - 82,469 = 519,477)
#guard MlTax.its true 12 4123457 == 519477
-- provenance: statute (CGI art. 10 / 12-A, reading bandRates: 2 % x (4,123,457 - 330,000) = 75,869.14 -> 75,869; 926,070 - 75,869 = 850,201)
#guard MlTax.its false 0 4123457 .bandRates == 850201
-- provenance: statute (CGI art. 10: income 1,500,001: 12,420 + 71,760 + 323,601 x 18 % = 58,248.18 -> 142,428; less 2 % x 1,500,001 = 30,000 -> 112,428)
#guard MlTax.its false 0 1500001 == 112428

-- provenance: statute (CGI art. 160 «taux est fixé à 3,5 %» «La base taxable est arrondie aux mille francs inférieurs»: 123,456,000 x 3.5 % = 4,320,960)
#guard (MlGlobal.cfe.run [] (co 123456789) []).map (·.due) == [4320960]
-- provenance: statute (CGI art. 184 «taux est fixé à 2 %» «arrondie aux mille francs inférieurs»: 123,456,000 x 2 % = 2,469,120)
#guard (MlGlobal.tfp.run [] (co 123456789) []).map (·.due) == [2469120]
-- provenance: statute (CGI art. 185-B «taux est fixé à 2 %» «arrondie aux mille francs inférieurs»: 123,456,000 x 2 % = 2,469,120)
#guard (MlGlobal.tej.run [] (co 123456789) []).map (·.due) == [2469120]
-- provenance: statute (CGI art. 22 «12 % pour les immeubles en dur et semi dur» «La base taxable est arrondie aux mille francs inférieurs»: 1,234,000 x 12 % = 148,080)
#guard (MlGlobal.irf.run [] (hi .rent 1234567) []).map (·.due) == [148080]
-- provenance: statute (CGI art. 42 1) «10 % pour les dividendes distribués»: 1,234,567 x 10 % = 123,456.7 -> 123,456)
#guard (MlGlobal.irvmDiv.run [] (hi .dividend 1234567) []).map (·.due) == [123456]
-- provenance: statute (CGI art. 42 4) 9 % on deposit and current-account interest: 1,234,567 x 9 % = 111,111.03 -> 111,111)
#guard (MlGlobal.irvmInt.run [] (hi .interest 1234567) []).map (·.due) == [111111]
-- provenance: statute (CGI art. 129: 7 % on shares; art. 124 gain = price less cost: 5,234,567 - 3,000,000 = 2,234,567 x 7 % = 156,419.69 -> 156,419)
#guard (MlGlobal.tpvShares.run [] ({ id := "h", household := { id := "h" }, disposals := [{ kind := .listedShares, proceeds := 5234567, cost := 3000000 }] }) []).map (·.due) == [156419]
-- provenance: statute (CGI art. 185-L: 3 % of the annual rental value: 1,234,567 x 3 % = 37,037.01 -> 37,037)
#guard (MlGlobal.tf.run [] ({ id := "h", household := { id := "h" }, assets := [{ kind := .realEstate, value := 0, annualValue := 1234567 }] }) []).map (·.due) == [37037]
-- provenance: statute (CGI art. 270 15 %; art. 261 «la base de taxation est arrondie aux cinq cents francs inférieurs»: 12,345,500 x 15 % = 1,851,825, a multiple of 5 (art. 262))
#guard (MlGlobal.mutImm.run [] ({ id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 12345678 }] }) []).map (·.due) == [1851825]
-- provenance: statute (CGI art. 263 «Il ne peut être perçu moins de 1.250 FCFA»: 5,400 -> base 5,000 x 15 % = 750 -> 1,250)
#guard (MlGlobal.mutImm.run [] ({ id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 5400 }] }) []).map (·.due) == [1250]
-- provenance: statute (CGI art. 170: «de 2 à 6 CV : 7.000 · de 7 à 9 CV : 13.000 · de 10 à 14 CV : 32.000 · de 15 à 19 CV : 50.000 · à partir de 20 CV : 75.000», tested at each band edge)
#guard [2,6,7,9,10,14,15,19,20,33].map (fun hp => (MlGlobal.tva.run [] (veh hp) []).map (·.due)) == [[7000],[7000],[13000],[13000],[32000],[32000],[50000],[50000],[75000],[75000]]

end MlGlobal.PinsO8c
