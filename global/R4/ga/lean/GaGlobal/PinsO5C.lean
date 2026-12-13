import GaGlobal.Model
import GaGlobal.Y2026.Model
import GaGlobal.MF
import GaTax
/-! Exact-value pins (O5C, 13 Dec 2026) for literal sites in the 2026 computation path.
Expected values are worked out by hand from the cited texts (saved under `../law/`). -/
open TaxKernel TaxKernel.Global

-- Excise (CGI art. 250 nouveau, LF 2026 = law/ga_lf2026_loi041-2025_jo_20261128.txt l.165-202, in force 1.1.2026).
-- Price 23 456 F incl. VAT 18 % (CGI art. 221, law/ga_cgi2025_dgi_20261128.txt l.3490: "Taux normal : 18 %"):
-- net = 23456*10000/11800 = 19877; base = (net - spec)*10000/(10000+adv); duty = spec + adv*base/10000.
-- provenance: statute (CGI art. 250 nouveau, LF 2026 l.173-175: "Bières d'importation ... 25% 200 FCFA par litre", in force 2026)
-- 1 l: spec 200; base (19877-200)*10000/12500 = 15741; 25 % = 3935; 4135
#guard (R4.exciseCharges GaGlobal.Y2026.accLF26 [{ good := .beer, amount := 23456, quantity := 1000 }] ["beer"]).map (·.due) == [4135]
-- provenance: statute (CGI art. 250 nouveau, LF 2026 l.176-178: "Vins locaux 22% 100 FCFA par litre", in force 2026)
-- spec 100; base 19777*10000/12200 = 16210; 22 % = 3566; 3666
#guard (R4.exciseCharges GaGlobal.Y2026.accLF26 [{ good := .wine, amount := 23456, quantity := 1000, abvBp := 1200 }]).map (·.due) == [3666]
-- provenance: statute (CGI art. 250 nouveau, LF 2026 l.179-181: "Vins d'importation ... inférieur ou égal à 50 000 fcfa 25% 500 FCFA par litre", in force to 16.7.2026)
-- spec 500; base 19377*10000/12500 = 15501; 25 % = 3875; 4375
#guard (R4.exciseCharges GaGlobal.Y2026.accLF26 [{ good := .wine, amount := 23456, quantity := 1000, abvBp := 1200 }] ["wine"]).map (·.due) == [4375]
-- provenance: statute (CGI art. 250 nouveau, LF 2026 l.191-193: "Autres boissons locales ... supérieur à 12% 25% 500 FCFA par litre", in force 2026)
#guard (R4.exciseCharges GaGlobal.Y2026.accLF26 [{ good := .spirits, amount := 23456, quantity := 1000, abvBp := 4000 }]).map (·.due) == [4375]
-- provenance: statute (CGI art. 250 nouveau, LF 2026 l.194-196: "Autres boissons importées ... supérieur à 12% 30% 500 FCFA par litre", in force 2026)
-- spec 500; base 19377*10000/13000 = 14905; 30 % = 4471; 4971
#guard (R4.exciseCharges GaGlobal.Y2026.accLF26 [{ good := .spirits, amount := 23456, quantity := 1000, abvBp := 4000 }] ["spirits"]).map (·.due) == [4971]
-- provenance: statute (CGI art. 250 nouveau, LF 2026 l.197-198: "Boissons sucrées 5%", in force 2026)
-- base 19877*10000/10500 = 18930; 5 % = 946
#guard (R4.exciseCharges GaGlobal.Y2026.accLF26 [{ good := .nonAlcoholic, amount := 23456, quantity := 1000 }]).map (·.due) == [946]
-- provenance: statute (CGI art. 250 nouveau, LF 2026 l.201-202: "Cigarettes ... 32% 250 FCFA par paquet", in force 2026)
-- one pack of 20 sticks (quantity 20 000 = 20 units): spec 20000*250/(20*1000) = 250; base 19627*10000/13200 = 14868; 32 % = 4757; 5007
#guard (R4.exciseCharges GaGlobal.Y2026.accLF26 [{ good := .cigarettes, amount := 23456, quantity := 20000 }]).map (·.due) == [5007]
-- provenance: statute (CGI art. 366, law/ga_cgi2025_dgi_20261128.txt l.6634-6635: "supercarburant : 53,20 FCFA par litre ; gasoil : 47,08 FCFA par litre", unchanged by LF/LFR 2026)
-- 7 l: 7000*5320/(100*1000) = 372.4 -> 372; 7000*4708/100000 = 329.56 -> 329
#guard (R4.exciseCharges GaGlobal.Y2026.accLF26 [{ good := .petrol, amount := 23456, quantity := 7000 }]).map (·.due) == [372]
#guard (R4.exciseCharges GaGlobal.Y2026.accLF26 [{ good := .diesel, amount := 23456, quantity := 7000 }]).map (·.due) == [329]

-- provenance: statute (CGI arts. 24-25, law/ga_cgi2025_dgi_20261128.txt l.1095-1098, l.1110: "taux de 1 %" ... "500.000 FCFA"; "arrondie au millier FCFA inférieur", unchanged 2026)
-- turnover 123 456 789 -> 123 456 000; 1 % = 1 234 560 > 500 000; no profit
#guard R4.corpTax (GaGlobal.isOf {}) GaGlobal.imf (GaGlobal.imfCompany { profit := 0, turnover := 123456789 }) 1000 == 1234560

-- provenance: statute (CGI arts. 385, 387, law/ga_cgi2025_dgi_20261128.txt l.6711-6712: "loyer mensuel de moins de 200.000 FCFA"; l.6720: "fixé à 15 %", in force 2026)
-- 2 469 135 a year: 205 761 a month (3 months 205 762) >= 200 000; 15 % monthly floors = 12 x 30864 = 370 368
#guard ((GaGlobal.tsil.run [] { id := "h", household := { id := "h" }, incomes := [{ kind := .rent, amount := 2469135 }] } []).map (·.due)) == [370368]
-- 2 345 678 a year: 195 473 a month < 200 000: nil
#guard ((GaGlobal.tsil.run [] { id := "h", household := { id := "h" }, incomes := [{ kind := .rent, amount := 2345678 }] } []).map (·.due)) == [0]

-- provenance: statute (CGI arts. 125-126, law/ga_cgi2025_dgi_20261128.txt l.2134: "abattement de 15 %"; l.2136: "20 %", in force 2026)
-- gain 12 345 678: less 15 % (1 851 851) = 10 493 827; 20 % = 2 098 765
#guard ((GaGlobal.MF.gainCharges { id := "h", household := { id := "h" }, disposals := [{ kind := .realEstate, proceeds := 12345678, cost := 0 }] }).map (·.due)) == [2098765]

-- provenance: statute (CGI art. 403 nouveau, LFR 2026 law/ga_lfr2026_loi002-2026_jo123bis_20261128.txt l.224: "fixé à 3%"; 2 % before 17.7.2026, art. 403 CGI 2025)
-- 2026: 197 days at 2 % + 168 days at 3 %: 12 345 678 x (200x197 + 300x168) / (10000 x 365) = 12345678 x 89800 / 3650000 = 303 737
#guard GaGlobal.Y2026.fnhDue 2026 12345678 == 303737
-- provenance: statute (décret 0487/PR/MASI art. 4, law l.39: "1.500.000 francs CFA par mois"; art. 2: 5 % + 2 % + 11 % employer, in force 1.1.2026)
-- payroll 108 000 000, 6 employees: cap 18 000 000 x 6 = 108 000 000; FNH 108000000 x 89800/3650000 = 2 657 095; CNSS 18 % = 19 440 000
def pinCo (p : Int) : CanonGlobal := { id := "c", year := 2026, entity := .company, household := { id := "c" }, company := { payroll := p, employees := 6 } }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((GaGlobal.Y2026.fnh26.run [] (pinCo 108000000) []).map (·.due)) == [2657095]
#guard ((GaGlobal.Y2026.cnss26.run [] (pinCo 108000000) []).map (·.due)) == [19440000]
-- payroll 123 456 789 is capped at 108 000 000: same dues
#guard ((GaGlobal.Y2026.fnh26.run [] (pinCo 123456789) []).map (·.due)) == [2657095]
#guard ((GaGlobal.Y2026.cnss26.run [] (pinCo 123456789) []).map (·.due)) == [19440000]

-- provenance: statute (CGI art. 94, law/ga_cgi2025_dgi_20261128.txt l.1731-1733: "20 %, mais limités à 10.000.000 FCFA"; arts. 347, 349 TCS; art. 174 tariff; in force 2026)
-- single, pension 80 000 000 (no CNAMGS on pensions): TCS 5 % x (6 666 667 - 150 000) x 12 (monthly split) = 3 909 996;
-- after TCS 76 090 004; frais 20 % = 15 218 001 capped 10 000 000; taxable 66 090 004 -> 66 090 000;
-- one part: 35 % x 66 090 000 - 1 669 000 = 21 462 500
#guard (GaTax.out { id := "g", adults := [{ pension := 80000000 }] }).incomeTax == 21462500
-- provenance: statute (CGI art. 347, law/ga_cgi2025_dgi_20261128.txt l.6517: "150.000 FCFA par mois est exonérée"; art. 349 l.6529: "fixé à 5 %")
-- pension 16 614 840 = 1 384 570 a month: 5 % x 1 234 570 = 61 728.5 -> 61 729 (half up) x 12 = 740 748
#guard (GaTax.out { id := "g", adults := [{ pension := 16614840 }] }).surtaxes == [("TCS", 740748)]
-- provenance: statute (CGI art. 89, law/ga_cgi2025_dgi_20261128.txt l.1571: "déduction forfaitaire égale à 30 %"; arts. 385/387 TSIL 15 %; art. 174)
-- rent 12 345 678: TSIL 12 monthly 15 % = 1 851 846; 30 % = 3 703 703; foncier 6 790 129 -> 6 790 000;
-- one part: 25 % x 6 790 000 - 744 000 = 953 500
#guard (GaTax.out { id := "g", adults := [{}], rentalIncome := 12345678 }).incomeTax == 953500
-- provenance: statute (CGI arts. 125-126, l.2134 "abattement de 15 %", l.2136 "20 %"): capitalGains 12 345 678 -> 2 098 765
#guard (GaTax.out { id := "g", adults := [{}], capitalGains := 12345678 }).incomeTax == 2098765
