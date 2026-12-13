import MzGlobal.Model
import MzGlobal.Y2026.Model
import MzGlobal.Anchors
/-! Exact-value pins (O4C, 13 Dec 2026). Expected values are worked out by hand from the held texts:
Lei 19/2022 ICE annex (law/mz_lei19_2022_ice.txt, ARCHIVE_INDEX, 2026 column, extended by Lei 7/2025 art. 1, in force 1 Jan 2026),
CIRPS Lei 19/2017 arts. 54-60 (law/mz_lei19-2017_cirps_arts54-56-57-60_ocr.txt), ISV Tabela I and art. 7 n.º 2
(R4/fetch/p18/mz_isv.txt). Quantities are in millilitres; abvBp is alcohol in basis points. -/
namespace MzGlobal.Pins
open TaxKernel TaxKernel.Global

def gj (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
def hh (cons : String) : String := "{\"id\": \"p\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"p\", \"year\": 2026, \"adults\": [{\"age\": 40, \"wages\": 0}]}, \"consumption\": [" ++ cons ++ "]}"
def ex (c : String) : List Int := (MzGlobal.Y2026.excise26.run [] (gj (hh c)) []).map (·.due)
def it (good hs : String) (q abv : Int) (extra : String := "") : String := "{\"good\": \"" ++ good ++ "\", \"amount\": 50000, \"quantity\": " ++ toString q ++ ", \"abvBp\": " ++ toString abv ++ (if hs == "" then "" else ", \"hs\": \"" ++ hs ++ "\"") ++ extra ++ ", \"date\": \"2026-03-17\"}"
def veh (ccm : Nat) (fuel : String) (reg : Nat) : String := "{\"id\": \"v\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"v\", \"year\": 2026, \"adults\": [{\"age\": 40, \"wages\": 0}]}, \"assets\": [{\"kind\": \"vehicle\", \"value\": 500000, \"engineCcm\": " ++ toString ccm ++ ", \"fuel\": \"" ++ fuel ++ "\", \"firstRegYear\": " ++ toString reg ++ "}]}"
def isvd (ccm : Nat) (fuel : String) (reg : Nat) : List Int := (MzGlobal.isv.run [] (gj (veh ccm fuel reg)) []).map (·.due)

-- provenance: statute (ICE annex l. 659 beer 2026 «475» MT per litre of pure alcohol: 1 234 ml x 4.5 % = 55.53 ml x 475 / 1000 = 26.4 -> 26; 12 345 ml x 4.5 % = 555.5 ml -> 263.9 -> 263)
#guard ex (it "beer" "" 1234 450) == [26] && ex (it "beer" "" 12345 450) == [263]
-- provenance: statute (ICE annex l. 659 2203.00.10 «De malte ... 475/Litro Alc.», alcohol range 0.5 %-100 % vol as in Consumption.lean l. 109: 12 345 ml at 0.5 % = 61.7 ml, floored to 61 ml x 0.475 = 28.9 -> 28; 100 % = 12 345 ml x 475 = 5 863.9 -> 5 863; outside the bounds none)
#guard [49, 50, 10000, 10001].map (fun a => ex (it "beer" "22030010" 12345 a)) == [[], [28], [5863], []]
-- provenance: statute (ICE annex l. 774 2402.20.00 «Cigarros contendo tabaco ... 540/mil Unid» (2026 column): quantity in thousandths of a unit (kernel convention, as ml for litres): 123.457 cigarettes x 540 / 1 000 = 66.67 -> 66; art. 28 «redução da taxa ... em 75%»: 123.457 x 540 / 4 000 = 16.67 -> 16)
#guard ex (it "cigarettes" "" 123457 0) == [66] && ex (it "cigarettes" "24022000" 123457 0) == [66] &&
       ex (it "cigarettes" "" 123457 0 ", \"sub\": \"mzArticle28CertifiedLocal\"") == [16]
-- provenance: statute (ICE art. 28 l. 360-371 «redução da taxa ... em 75%»: beer 555 ml x 475 / 4 000 = 65.9 -> 65)
#guard ex (it "beer" "" 12345 450 ", \"sub\": \"mzArticle28CertifiedLocal\"") == [65]
-- provenance: statute (ICE annex l. 829 petrol «7,71/Litro»: 123 457 ml = 123.457 l x 7.71 = 951.85 -> 951; l. 837 diesel «4,27»: 527.16 -> 527; art. 39 agriculture verified: 263)
#guard ex (it "petrol" "" 123457 0) == [951] && ex (it "diesel" "" 123457 0) == [527] &&
       ex (it "diesel" "" 123457 0 ", \"sub\": \"mzArticle39VerifiedAgriculture\"") == [263]
-- provenance: statute (ICE annex l. 672 wine «619»: 12 345 ml x 12.5 % = 1 543 ml x 0.619 = 955.1 -> 955; l. 727-760 spirits «460»: 4 938 ml x 0.460 = 2 271.5 -> 2 271)
#guard ex (it "wine" "" 12345 1250) == [955] && ex (it "spirits" "" 12345 4000) == [2271]
-- provenance: statute (ICE annex l. 727-760 headings 22089010 «435» up to 8.5 % vol and 22089020 «280» from 8.5 % vol: 1 049 ml x 0.435 = 456.3 -> 456; 1 049 x 0.280 = 293.7 -> 293; outside each band none)
#guard ex (it "spirits" "22089010" 12345 850) == [456] && ex (it "spirits" "22089010" 12345 851) == [] &&
       ex (it "spirits" "22089020" 12345 850) == [293] && ex (it "spirits" "22089020" 12345 849) == []
-- provenance: statute (ICE annex l. 666 2203.00.60 «Opacas, com menos 10% de malte ... 5,50/Litro» (2026 column), per litre of product: 12 345 ml = 12.345 l x 5.50 = 67.9 -> 67)
#guard ex (it "beer" "22030060" 12345 300) == [67]
-- provenance: statute (ICE annex l. 686 22042910 «470»: 1 357 ml x 0.470 = 637.8 -> 637; l. 703 22060000 «475»: 740 x 0.475 = 351.5 -> 351; l. 672 22051000 «619»: 1 975 x 0.619 = 1 222.5 -> 1 222)
#guard ex (it "wine" "22042910" 12345 1100) == [637] && ex (it "other" "22060000" 12345 600) == [351] &&
       ex (it "wine" "22051000" 12345 1600) == [1222]
-- provenance: statute (ICE annex 2710.12.31 «Gasolinas de aviação ... 4,67/Litro»: 123.457 l x 4.67 = 576.5 -> 576; l. 830 2710.12.40 «Carboreatores (jetfuel) ... 1,02/Litro»: 125.9 -> 125; l. 839 2710.19.45 «Fuelóleo ... 0,75/Litro»: 92.6 -> 92)
#guard ex (it "other" "27101231" 123457 0) == [576] && ex (it "other" "27101240" 123457 0) == [125] &&
       ex (it "other" "27101945" 123457 0) == [92]
-- provenance: statute (ICE annex l. 773 2402.10.00 «Charutos e cigarrilhas ... 75% ... 550/kg», l. 780-787 «75% 640/kg», l. 509 «aplica-se a que resultar em maior valor do imposto»: 50 000 x 75 % = 37 500; 12 345 g x 550/kg = 6 789.75 vs 50 x 75 % = 37.5 -> 6 789)
#guard ex (it "other" "24031900" 0 0 ", \"massG\": 12345, \"customsValue\": 50000, \"imported\": true, \"origin\": \"ZA\"") == [37500] &&
       ex (it "other" "24021000" 0 0 ", \"massG\": 12345, \"customsValue\": 50, \"imported\": true, \"origin\": \"ZA\"") == [6789] &&
       ex (it "other" "24021000" 0 0 ", \"massG\": 12345, \"customsValue\": 50000, \"imported\": true, \"origin\": \"ZA\"") == [37500]

-- provenance: statute (CIRPS art. 54 scale l. 10-14: 10 % to 42 000, 15 % to 168 000, 20 % to 504 000, 25 % to 1 512 000, 32 % above; hand: 123 457 -> 4 200 + 12 218.55 = 16 418; 345 678 -> 23 100 + 35 535.4 = 58 635; 2 000 003 -> 342 300 + 156 160.96 = 498 460)
#guard [41999, 42000, 42001, 123457, 168001, 345678, 504001, 1000001, 1512001, 2000003].map MzTax.scale54 ==
       [4199, 4200, 4200, 16418, 23100, 58635, 90300, 214300, 342300, 498460]
-- provenance: statute (CIRPS art. 60 l. 120-121 «1.800,00MT ... 600,00 ... 900,00 ... 1.200,00 ... 1.800,00»: credit by dependants 1, 2, 3, 4 or more)
#guard [0, 1, 2, 3, 4, 5].map MzTax.depCredit == [0, 600, 900, 1200, 1800, 1800]
-- provenance: statute (CIRPS art. 56 n.º 1 «inferior ou igual a 225.000,00MT» not taxed, scale on the excess, art. 60 1 800 MT credit: 568 457 -> 343 457 x 20 % = 68 691 - 10 500 = 58 191 - 1 800 = 56 391; 2 dependants -900 = 55 491; 1 234 567 -> 1 009 567 x 25 % = 252 391 - 35 700 = 216 691 - 1 800 - 1 800 = 213 091)
#guard [(225000, 0), (225001, 0), (568457, 0), (568457, 2), (1234567, 4)].map (fun (b, d) => MzTax.annualTax b d) ==
       [0, 0, 56391, 55491, 213091]
-- provenance: statute (CIRPS l. 92-94 «10% ... juros de depósito a prazo» and l. 53 «20%» on dividends: 123 457 x 10 % = 12 345 + 123 457 x 20 % = 24 691 = 37 036)
#guard MzGlobal.Y2026.Withholding.otherTax26 { id := "m", year := 2026, interest := 123457, dividends := 123457 } 0 == 37036
-- provenance: statute (Lei 11/2025 CIRPS art. 48 n.º 1 deducts only «despesas ... comprovadamente documentadas ... até ao limite de 30%», so 2026 has no flat 30 % deduction (2025 key keeps it): 1 000 000 - 225 000 = 775 000 x 25 % = 193 750 - 35 700 = 158 050 - 1 800 = 156 250; 2025: 700 000 -> 475 000 x 20 % = 95 000 - 10 500 = 84 500 - 1 800 = 82 700)
#guard MzGlobal.Y2026.Withholding.otherTax26 { id := "m", year := 2026, rentalIncome := 1000000, adults := [{ age := 40 }] } 0 == 156250 &&
       MzGlobal.Y2026.Withholding.otherTax26 { id := "m", year := 2025, rentalIncome := 1000000, adults := [{ age := 40 }] } 0 == 82700
-- provenance: statute (Lei 11/2025 CIRPS art. 65-A table (law/mz_br248-sup_2025-12-29_lei11-2025_irps_20261127.txt) l. 866-881: «Até 20.249,99 -»; «De 20.250,00 ... 0,00»; 60 750 row 7 375 + 0.25 x (144 749 - 60 750) = 28 374.75 -> 28 375; «De 144.750,00 em diante 28.375,00 ... 28.225,00 ... 0,32»: 150 000 with 3 = 28 275 + 0.32 x 5 250 = 29 955; 22 250 row 200 + 0.15 x 2 750 = 612.5 -> 613)
#guard [(150000, 3), (25000, 0), (20249, 0), (20250, 0), (144749, 0), (144750, 0), (144750, 4)].map
         (fun (m, d) => MzGlobal.Y2026.Withholding.monthly26 m d) == [29955, 613, 0, 0, 28375, 28375, 28225]

-- provenance: statute (ISV Tabela I l. 462-484, petrol: to 1 000 cc 200; 1 001-1 300 400; 1 301-1 750 600; 1 751-2 600 1 600; 2 601-3 500 2 400; above 4 400)
#guard [1000, 1001, 1300, 1301, 1750, 1751, 2600, 2601, 3500, 3501].map (fun c => isvd c "petrol" 2024) ==
       [[200], [400], [400], [600], [600], [1600], [1600], [2400], [2400], [4400]]
-- provenance: statute (ISV Tabela I diesel: to 1 500 cc 200; 1 501-2 000 400; 2 001-3 000 600; above 1 600)
#guard [1500, 1501, 2000, 2001, 3000, 3001].map (fun c => isvd c "diesel" 2024) == [[200], [400], [400], [600], [600], [1600]]
-- provenance: statute (ISV art. 7 n.º 2 l. 145-147 age bands counted in civil years incl. registration year: to 6 years full; 7-12 half; 13-25 quarter; from 26 none)
#guard [2021, 2020, 2015, 2014, 2002, 2001].map (fun r => isvd 3501 "petrol" r) == [[4400], [2200], [2200], [1100], [1100], []] &&
       [2021, 2020, 2015, 2014, 2002, 2001].map (fun r => isvd 3001 "diesel" r) == [[1600], [800], [800], [400], [400], []]
-- provenance: property (seven families in the 2026 model)
#guard MzGlobal.Y2026.model.families.length == 7

end MzGlobal.Pins
