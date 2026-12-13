import CgGlobal.Other
import CgGlobal.SecuritiesIncome
import CgGlobal.CorporateRules
import CgGlobal.Payroll

/-! # CG: exact-value pins of CGI tome 2 art. 243 (duty on transfers on death; gifts by art. 238)

Source: exchange/law/CG/cg_code_tome2_adj4.pdf (INDEX.tsv l.19), art. 243: "Tarif applicable par centaines
de Francs à la fraction de part nette comprise entre 1 et 200.000 / 200.001 et 1.000.000 / 1.000.001 et 2.000.000 /
Plus de 2.000.000": "Entre frères et sœurs 10 18 22 25"; "Entre oncles et tantes, et neveux et nièces 13 22 25 27";
"Entre grands-oncles ... et entre cousins germains 15 24 26 30"; "Entre parents au-delà du 4ème degré et entre
personnes non-parentes 18 28 30 35"; direct line and spouses "Exempt". In force 2026: LF 2026 (Loi 42-2025) does
not amend art. 243. Ticks = units x basis points (1 % = 100 bp). Share 2 345 678 F (hand):
siblings 200000*1000 + 800000*1800 + 1000000*2200 + 345678*2500 = 200000000+1440000000+2200000000+864195000
  = 4 704 195 000 ticks (470 419,5 F);
nephews 200000*1300 + 800000*2200 + 1000000*2500 + 345678*2700 = 260000000+1760000000+2500000000+933330600
  = 5 453 330 600;
cousins 200000*1500 + 800000*2400 + 1000000*2600 + 345678*3000 = 300000000+1920000000+2600000000+1037034000
  = 5 857 034 000;
non-relatives 200000*1800 + 800000*2800 + 1000000*3000 + 345678*3500 = 360000000+2240000000+3000000000+1209873000
  = 6 809 873 000. Each threshold or rate +1 changes the tick total. -/

namespace CgGlobal
open TaxKernel TaxKernel.Global

-- provenance: statute (CGI tome 2 art. 243, frères et sœurs 10/18/22/25 par centaines de francs; arithmetic above)
#guard (mgSched .sibling).map (·.ticks 2345678) == some 4704195000
-- provenance: statute (CGI tome 2 art. 243, oncles/tantes/neveux/nièces 13/22/25/27)
#guard (mgSched .nieceNephew).map (·.ticks 2345678) == some 5453330600
-- provenance: statute (CGI tome 2 art. 243, grands-oncles ... cousins germains 15/24/26/30)
#guard (mgSched .otherRelative).map (·.ticks 2345678) == some 5857034000
-- provenance: statute (CGI tome 2 art. 243, au-delà du 4ème degré et non-parentes 18/28/30/35)
#guard (mgSched .unrelated).map (·.ticks 2345678) == some 6809873000
-- provenance: statute (CGI tome 2 art. 243, siblings: 470 419,5 F rounded down to whole francs = 470 419)
#guard (mgSched .sibling).map (·.tax {} 2345678) == some 470419
-- provenance: statute (CGI tome 2 art. 243, ligne directe and époux "Exempt")
#guard (mgSched .child).isNone && (mgSched .spouse).isNone && (mgSched .parent).isNone

end CgGlobal

/-! ## CG 2026 IBA, IRF, IRCM rate pins (LF 2026 Loi n° 42-2025 art. 47, CGI tome 1 as amended)

Source: law/cg_lf2026_loi42-2025_jo-es3-2026_20261126.txt (sha256 287e3836...), in force 2026:
art. 95 (l. 9034-9038) "toute fraction du bénéfice imposable inférieure à mille francs, est négligée. Le taux de l'impôt
sur les bénéfices d'affaires est fixé à 30%"; art. 113 (l. 9660-9663) "9% pour les revenus locatifs"; art. 110
(l. 9511-9512) "Le taux de l'impôt sur le revenu des capitaux mobiliers est fixé à 15%".
Hand arithmetic: IBA profit 12 345 678 -> 12 345 000 (fraction < 1 000 dropped) x 30 % = 3 703 500;
IRF rents 7 654 321 x 9 % = 688 888,89 -> 688 888; IRCM gains 4 567 891 x 15 % = 685 183,65 -> 685 183. -/

namespace CgGlobal.SecuritiesIncome
open TaxKernel TaxKernel.Global

def pinO8bIba : CanonGlobal := { id := "h", household := { id := "h", adults := [{ selfEmployment := 12345678 }] } }
-- provenance: statute (LF 2026 Loi 42-2025, CGI art. 95: fraction < 1 000 F négligée, IBA 30 %; 12 345 000 x 30 % = 3 703 500)
#guard ((ibaCharges pinO8bIba).map (·.due)) == [3703500]
def pinO8bRent : CanonGlobal := { id := "h", household := { id := "h", rentalIncome := 7654321 } }
-- provenance: statute (LF 2026 Loi 42-2025, CGI art. 113: 9 % pour les revenus locatifs; 7 654 321 x 9 % = 688 888)
#guard ((rentCharges pinO8bRent).map (·.due)) == [688888]
def pinO8bGain : CanonGlobal := { id := "h", household := { id := "h", capitalGains := 4567891 } }
-- provenance: statute (LF 2026 Loi 42-2025, CGI art. 110: IRCM 15 %; 4 567 891 x 15 % = 685 183)
#guard ((scalarGainCharges pinO8bGain).map (·.due)) == [685183]

end CgGlobal.SecuritiesIncome

/-! ## CG TUS rate pins (2026). Sources: owners/CG/TUS_SOURCES.json (LFR 2021 Loi 37-2021 point 24 Article 6,
sha256 0d50e212...; LF 2022 point 9 Article 8 "Le reste sans changement"; LF 2023-2026 keep Article 6): "7,5% du
salaire brut"; "2,5% ... sociétés pétrolières". Hand: 12 345 678 x 7,5 % = 925 925,85 -> 925 925 (rate 750 bp);
petroleum 12 345 678 x 2,5 % = 308 641,95 -> 308 641 (rate 250 bp). -/
namespace CgGlobal.Payroll
open TaxKernel TaxKernel.Global
-- provenance: statute (TUS Article 6 as amended by LFR 2021 point 24: 7,5 % du salaire brut, ordinary employer)
#guard rate default [] true == some 750
-- provenance: statute (TUS Article 6, LFR 2021: 2,5 % for the stated petroleum-company class)
#guard rate default ["cgTusPetroleumCompany"] true == some 250
-- provenance: statute (arithmetic of 7,5 % and 2,5 % on 12 345 678 F, rounded down)
#guard ((rate default [] true).map fun bp => divR .down (bp * 12345678) BP) == some 925925
-- provenance: statute (TUS Article 6, 2,5 % petroleum class: 12 345 678 x 2,5 % rounded down = 308 641)
#guard ((rate default ["cgTusPetroleumCompany"] true).map fun bp => divR .down (bp * 12345678) BP) == some 308641
end CgGlobal.Payroll

/-! ## CG 2026 corporate pins. LF 2026 (Loi n° 42-2025 art. 47), CGI art. 18: change-of-control gains taxed « pour la
moitié de leur montant lorsque la cession intervient moins de cinq ans après ... ; b) pour le tiers de leur montant,
dans les autres cas »; control read as a stake above 50 % (5 000 bp). CGI art. 19: « quote-part ... fixée au taux de
5 % » (95 % exempt), stake « au moins 25 % » held « au cours des 365 jours précédents ».
Hand: gain 7 654 321, stake 50,01 %, held 3 650 days: exempt 2/3 = 5 102 880,67 -> 5 102 880; stake exactly 50 %: 0.
Held 1 000 days: exempt 1/2 = 3 827 160,5 -> 3 827 160. Dividends 7 654 321, stake 25 %, 365 days: 95 % =
7 271 604,95 -> 7 271 604; 364 days: 0. -/
namespace CgGlobal.CorporateRules
open TaxKernel TaxKernel.Global Lean
def pinO8bCo (days : Int) : Json := Json.mkObj [("shareGain", toJson (7654321 : Int)), ("participationHeldDays", toJson days)]
-- provenance: statute (CGI art. 18 LF 2026: control stake > 50 %, tiers taxed after five years -> 2/3 exempt)
#guard shareGainExempt (pinO8bCo 3650) { participationBp := 5001 } == 5102880
-- provenance: statute (CGI art. 18 LF 2026: a 50 % stake is no change of control; general rate, nothing exempt)
#guard shareGainExempt (pinO8bCo 3650) { participationBp := 5000 } == 0
-- provenance: statute (CGI art. 18 LF 2026: moins de cinq ans -> moitié taxed, 1/2 exempt)
#guard shareGainExempt (pinO8bCo 1000) { participationBp := 6000 } == 3827160
-- provenance: statute (CGI art. 19 LF 2026: quote-part 5 %, au moins 25 %, 365 jours)
#guard dividendExempt "2026" (pinO8bCo 365) { participationBp := 2500, dividendsReceived := 7654321 } == 7271604
-- provenance: statute (CGI art. 19 LF 2026: held 364 days < 365 jours -> no exemption)
#guard dividendExempt "2026" (pinO8bCo 364) { participationBp := 2500, dividendsReceived := 7654321 } == 0
end CgGlobal.CorporateRules
