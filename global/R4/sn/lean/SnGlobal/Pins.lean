import SnGlobal.Model
import SnGlobal.Y2026.Model
import SnGlobal.CxeConcepts
import SnTax.Basic
import SnTax.Verify

/-!
# SN: exact-value pins for literals on the 2026 path (O4C, ltm-o4c, 13 Dec 2026)
Law text: global/R4/sn/law/sn_cgi2025_dgid_20261005.txt (CGI, DGID edition January 2025; the 2026
finance law, Loi 2025-17, amends arts. 413/434 only among these). Expected values are worked by hand
from the quoted words; the arithmetic is beside each guard.
-/

namespace SnGlobal.Pins
open TaxKernel TaxKernel.Global Lean

-- Excise duties, 2026 key (CGI arts. 413 ss. as amended by Loi 2025-17).
-- provenance: statute (CGI art. 413, wine band "plus de 6° et 15° au plus": 7350 ml at 15 % = 1102 litre-ml units x 800 / 1000 = 881; 15 % is the inclusive top)
#guard (R4.exciseCharges SnGlobal.Y2026.accises26 [{ good := .wine, amount := 0, quantity := 7350, abvBp := 1500 }]).map (·.due) == [881]
-- provenance: statute (CGI art. 413, spirits "plus de 15°": 10000 ml at 15.01 % = 1501 units x 3000 / 1000 = 4503)
#guard (R4.exciseCharges SnGlobal.Y2026.accises26 [{ good := .spirits, amount := 0, quantity := 10000, abvBp := 1501 }]).map (·.due) == [4503]
-- provenance: statute (CGI art. 413, lower edge of the wine band "plus de 6°": 50000 ml at 6.01 % = 3005 units x 800 / 1000 = 2404)
#guard (R4.exciseCharges SnGlobal.Y2026.accises26 [{ good := .wine, amount := 0, quantity := 50000, abvBp := 601 }]).map (·.due) == [2404]
-- provenance: statute (CGI art. 413, beverages of 6° or less carry no per-litre addition: beer 50000 ml at 6 % -> 0)
#guard (R4.exciseCharges SnGlobal.Y2026.accises26 [{ good := .beer, amount := 0, quantity := 50000, abvBp := 600 }]).map (·.due) == [0]
-- provenance: statute (CGI art. 413 carried, gasoil: 1300 x 9395 / 100000 = 122.135 -> 122)
#guard (R4.exciseCharges SnGlobal.Y2026.carriedAccises26 [{ good := .diesel, amount := 0, quantity := 1300 }]).map (·.due) == [122]
-- provenance: statute (CGI art. 413 carried, supercarburant: 1300 x 20665 / 100000 = 268.645 -> 268)
#guard (R4.exciseCharges SnGlobal.Y2026.carriedAccises26 [{ good := .petrol, amount := 0, quantity := 1300 }]).map (·.due) == [268]
-- provenance: statute (CGI arts. 413-414, boissons non alcoolisées 5 %, VAT 18 % out of the price: 12390 / 1.18 = 10500; base 10500 / 1.05 = 10000; 5 % = 500)
#guard (R4.exciseCharges SnGlobal.Y2026.carriedAccises26 [{ good := .nonAlcoholic, amount := 12390, quantity := 1000 }]).map (·.due) == [500]
-- provenance: statute (CGI art. 413 as amended by Loi 2025-17, tabacs 100 %: 23718 / 1.18 = 20100; base 20100 / 2 = 10050; 100 % = 10050)
#guard (R4.exciseCharges SnGlobal.Y2026.accises26 [{ good := .cigarettes, amount := 23718, quantity := 20000 }]).map (·.due) == [10050]

-- CGF and TRIMF (CGI art. 78 (CGF) and art. 282 (TRIMF tariffs)).
-- provenance: statute (CGI art. 78, CGF tranches: 12 000 000 -> 1 000 000)
#guard SnTax.cgf 12000000 == 1000000
-- provenance: statute (CGI art. 78, next tranche above 12 000 000 -> 1 500 000)
#guard SnTax.cgf 12000001 == 1500000
-- provenance: statute (CGI art. 78, 18 000 000 -> 2 250 000)
#guard SnTax.cgf 18000000 == 2250000
-- provenance: statute (CGI art. 78, above 18 000 000 -> 3 000 000)
#guard SnTax.cgf 18000001 == 3000000
-- provenance: statute (CGI art. 78, minimum 30 000 at 300 000)
#guard SnTax.cgf 300000 == 30000
-- provenance: statute (CGI art. 282, TRIMF, income below 600 000 -> 900)
#guard SnTax.trimf 599999 == 900
-- provenance: statute (CGI art. 282, TRIMF, 600 000 starts the 3 600 tranche)
#guard SnTax.trimf 600000 == 3600

-- Gifts and inheritances (CGI art. 472 ss.): siblings 5 % inheritance / 10 % gift, children and parents 2 %.
-- provenance: statute (CGI art. 472 (I: "10%" on gifts between living persons; reduced rates in the same article), 1 234 567 x 5 % = 61728; x 10 % = 123456; x 2 % = 24691; x 2 % = 24691, rounded down)
#guard ((SnGlobal.mutGratuit.run [] (R4.tG [{ kind := .inheritance, value := 1234567, relation := .sibling }, { kind := .gift, value := 1234567, relation := .sibling }, { kind := .gift, value := 1234567, relation := .child }, { kind := .inheritance, value := 1234567, relation := .parent }]) []).map (·.due)) == [61728, 123456, 24691, 24691]

-- Withholding (CGI art. 173): dividends 10 %, interest 16 %.
-- provenance: statute (CGI art. 173, "10 %" on dividends: 1 234 567 x 10 % = 123456)
#guard SnGlobal.retenues.amount { kind := .dividend, amount := 1234567 } == 123456
-- provenance: statute (CGI art. 173, "16 %, pour les autres revenus de capitaux mobiliers" on interest: 1 234 567 x 16 % = 197530)
#guard SnGlobal.retenues.amount { kind := .interest, amount := 1234567 } == 197530

-- Household path, year 2026.
-- provenance: statute (CGI art. 168, abatement that cannot "dépasser 900 000 francs": wages 10 000 000 less 900 000 = 9 100 000; art. 55 3., "versements volontaires pour la constitution de retraite, dans la limite de 10 %" = 1 000 000; 8 100 000)
#guard SnTax.Verify.fig [] "taxableIncome" "{\"id\":\"a\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":10000000,\"selfEmployment\":0,\"pension\":0}],\"married\":false,\"children\":[],\"interest\":0,\"dividends\":1234567,\"capitalGains\":1234567,\"rentalIncome\":0,\"charitable\":0,\"pensionContributions\":5000000}" == 8100000
-- provenance: statute (CGI art. 173, dividends 1 234 567 x 10 % = 123456)
#guard SnTax.Verify.fig [] "dividendTax" "{\"id\":\"a\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":10000000,\"selfEmployment\":0,\"pension\":0}],\"married\":false,\"children\":[],\"interest\":0,\"dividends\":1234567,\"capitalGains\":1234567,\"rentalIncome\":0,\"charitable\":0,\"pensionContributions\":5000000}" == 123456
-- provenance: statute (CGI art. 259, 25 % on half the gain: 1 234 567 x 2500 / 20000 = 154320)
#guard SnTax.Verify.fig [] "capitalGainTax" "{\"id\":\"a\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":10000000,\"selfEmployment\":0,\"pension\":0}],\"married\":false,\"children\":[],\"interest\":0,\"dividends\":1234567,\"capitalGains\":1234567,\"rentalIncome\":0,\"charitable\":0,\"pensionContributions\":5000000}" == 154320
-- provenance: statute (CGI art. 259(2), family holding above 25 % ("dépassé ensemble 25 %"): one third taxed, 1 234 567 x 2500 / 30000 = 102880)
#guard SnTax.Verify.fig [] "capitalGainTax" "{\"id\":\"a\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":10000000,\"selfEmployment\":0,\"pension\":0}],\"married\":false,\"children\":[],\"interest\":0,\"dividends\":1234567,\"capitalGains\":1234567,\"rentalIncome\":0,\"charitable\":0,\"pensionContributions\":5000000,\"snFamilyManagement5y\":true,\"snFamilyPeakProfitShareBp5y\":2501}" == 102880
-- provenance: statute (CGI art. 259(2), exactly 25 % is not "dépassé": half taxed, 154320)
#guard SnTax.Verify.fig [] "capitalGainTax" "{\"id\":\"a\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":10000000,\"selfEmployment\":0,\"pension\":0}],\"married\":false,\"children\":[],\"interest\":0,\"dividends\":1234567,\"capitalGains\":1234567,\"rentalIncome\":0,\"charitable\":0,\"pensionContributions\":5000000,\"snFamilyManagement5y\":true,\"snFamilyPeakProfitShareBp5y\":2500}" == 154320
-- provenance: statute (CGI arts. 168, 173, income tax on 10 000 000 wages, one part: 2 731 000 (hand-worked by O4C, 13 Dec))
#guard SnTax.Verify.fig [] "incomeTax" "{\"id\":\"a\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":10000000,\"selfEmployment\":0,\"pension\":0}],\"married\":false,\"children\":[],\"interest\":0,\"dividends\":0,\"capitalGains\":0,\"rentalIncome\":0,\"charitable\":0,\"pensionContributions\":0}" == 2731000
-- provenance: statute (CGI arts. 174, 177 1., "enfants mineurs" at charge: a child of 17 adds a half part: 2 457 900)
#guard SnTax.Verify.fig [] "incomeTax" "{\"id\":\"a\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":10000000,\"selfEmployment\":0,\"pension\":0}],\"married\":false,\"children\":[{\"age\":17}],\"interest\":0,\"dividends\":0,\"capitalGains\":0,\"rentalIncome\":0,\"charitable\":0,\"pensionContributions\":0}" == 2457900
-- provenance: statute (CGI arts. 174, 177 1., a child of 18 is no longer "mineur" (no studies flag): 2 731 000)
#guard SnTax.Verify.fig [] "incomeTax" "{\"id\":\"a\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":10000000,\"selfEmployment\":0,\"pension\":0}],\"married\":false,\"children\":[{\"age\":18}],\"interest\":0,\"dividends\":0,\"capitalGains\":0,\"rentalIncome\":0,\"charitable\":0,\"pensionContributions\":0}" == 2731000

-- CEL (CGI arts. 335-338): minimum "0,15 %" or reduced "0,075 %" of the preceding turnover.
def celP1 : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { turnover := 3000000000, profit := 0, payroll := 0 }, raw := (Lean.Json.parse "{\"company\": {\"snCelPreviousYearTurnover\": 3000000000, \"snCelPreviousYearValueAdded\": 0}}").toOption.getD Lean.Json.null }
def celP2 : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { turnover := 3000000000, profit := 0, payroll := 0 }, raw := (Lean.Json.parse "{\"company\": {\"snCelPreviousYearTurnover\": 3000000000, \"snCelPreviousYearValueAdded\": 0, \"snCelReducedMinimum\": true}}").toOption.getD Lean.Json.null }
-- provenance: statute (CGI art. 337, minimum "0,15 %": 3 000 000 000 x 0.15 % = 4 500 000)
#guard (SnGlobal.cel.run [] celP1 []).map (·.due) == [4500000]
-- provenance: statute (CGI art. 337, reduced minimum "0,075 %": 3 000 000 000 x 0.075 % = 2 250 000)
#guard (SnGlobal.cel.run [] celP2 []).map (·.due) == [2250000]

-- Corporate tax (CGI art. 36): base rounded down to 1 000 F, 30 %.
def corpP : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { turnover := 100000000, profit := 10000999, payroll := 0 } }
-- provenance: statute (CGI art. 36, 10 000 999 rounded down to 10 000 000 x 30 % = 3 000 000; IMF 0,5 % x 100 000 000 = 500 000 is lower)
#guard (SnGlobal.corporate.run [] corpP []).map (·.due) == [3000000]

-- Participation exemption, 2026 key (CGI arts. 21, 22, 25).
-- provenance: statute (CGI arts. 21-22, holding "au moins 10 %": 116 000 000 less 5 % quote-part = 110 200 000 exempt)
#guard (match Json.parse "{\"id\":\"t\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":2900000000,\"profit\":580000000,\"employees\":50,\"payroll\":580000000,\"dividendsReceived\":116000000,\"participationBp\":1000}}" with | .ok j => (match parseGlobal j with | .ok g => (SnGlobal.CxeConcepts.deltas SnGlobal.CxeConcepts.params26 g).1 == 110200000 | .error _ => false) | .error _ => false)
-- provenance: statute (CGI art. 25, below 10 %: taxed on "une quote-part représentative de 40 %", so 60 % = 69 600 000 deducted)
#guard (match Json.parse "{\"id\":\"t\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":2900000000,\"profit\":580000000,\"employees\":50,\"payroll\":580000000,\"dividendsReceived\":116000000,\"participationBp\":999}}" with | .ok j => (match parseGlobal j with | .ok g => (SnGlobal.CxeConcepts.deltas SnGlobal.CxeConcepts.params26 g).1 == 69600000 | .error _ => false) | .error _ => false)

end SnGlobal.Pins
