import CmGlobal.Model
import CmGlobal.Y2026.Model
import CmGlobal.Anchors
/-! Exact-value pins (O4C, 13 Dec 2026). Expected values are worked out by hand from the held CGI édition officielle 2026
(law/cgi2026_dgi_full_20261211.txt, ARCHIVE_INDEX): Ordonnance 89/004 art. 3 (5) RAV table (txt l. 16482-16495), art.
C 86 a TDL table (l. 20723-20734), DGI note "Formule de calcul" (l. 45112-45123). Every band edge is tested. -/
namespace CmGlobal.Pins
open TaxKernel CmTax

-- provenance: statute (Ord. 89/004 art. 3 (5) "de 0 à 50 000 FCFA 0; 50 001 à 100 000 750; 100 001 à 200 000 1 950; ... 900 001 à 1 000 000 12 350; Au-dessus de 1 000 000 FCFA 13 000", each band edge)
#guard [50000, 50001, 100000, 100001, 200000, 200001, 300000, 300001, 400000, 400001, 500000, 500001, 600000, 600001,
        700000, 700001, 800000, 800001, 900000, 900001, 1000000, 1000001].map CmTax.rav ==
       [0, 750, 750, 1950, 1950, 3250, 3250, 4550, 4550, 5850, 5850, 7150, 7150, 8450, 8450, 9750, 9750, 11050, 11050,
        12350, 12350, 13000]
-- provenance: statute (CGI 2026 art. C 86 a "salaire de base mensuel compris entre 62 000 et 75 000 FCFA : 3 000 FCFA/an; ... 300 001 et 500 000 FCFA : 27 000; supérieur à 500 000 FCFA : 30 000", each band edge; below 62 000 none)
#guard [61999, 62000, 75000, 75001, 100000, 100001, 125000, 125001, 150000, 150001, 200000, 200001, 250000, 250001,
        300000, 300001, 500000, 500001].map CmTax.tdl ==
       [0, 3000, 3000, 6000, 6000, 9000, 9000, 12000, 12000, 15000, 15000, 18000, 18000, 24000, 24000, 27000, 27000, 30000]
-- provenance: official-example (DGI note "Formule de calcul": "(Sbm * 70 % - Sbm * 2,8 % - 41,667) * 10 %" with CNPS on at most 300 000: 234 567*0.672 = 157 629.02 - 41 667 = 115 962.02 * 10 % = 11 596.2 -> 11 596; 305 000: 213 500 - 8 400 - 41 667 = 163 433 * 10 % = 16 343.3 -> 16 343)
#guard CmTax.dgiMonthly 234567 == 11596 && CmTax.dgiMonthly 305000 == 16343
-- provenance: official-example (same note: "16 693 + (Sbm – 310 000) * 70 % * 15 %": 345 678 -> 35 678*0.105 = 3 746.19 -> 16 693 + 3 746 = 20 439; "29 188 + (Sbm – 429 000) * 70 % * 25 %": 555 555 -> 126 555*0.175 = 22 147.13 -> 51 335; "70 830 + (Sbm – 667 000) * 70 % * 35 %": 1 234 567 -> 567 567*0.245 = 139 053.92 -> 209 884; 667 001 -> 70 830)
#guard CmTax.dgiMonthly 345678 == 20439 && CmTax.dgiMonthly 555555 == 51335 && CmTax.dgiMonthly 1234567 == 209884 &&
       CmTax.dgiMonthly 667001 == 70830
-- provenance: statute (Décret 2016/072 arts. 3-4, as quoted in CmTax/Basic.lean: 4.2 % on at most 750 000 a month; 12 x 800 000: 750 000*4.2 % = 31 500 x 12 = 378 000; 12 x 700 000: 29 400 x 12 = 352 800)
#guard (CmTax.person 9600000 0).cnps == 378000 && (CmTax.person 8400000 0).cnps == 352800

-- provenance: statute (CGI 2026 art. C 40 (1) "Inférieur à 500 mille 20 000; Égal ou supérieur à 500 mille et inférieur à 1 million 30 000; ... 1 million ... 1,5 millions 40 000; ... 1,5 ... 2 millions 50 000; ... 2 ... 2,5 millions 60 000; ... 2,5 ... 5 millions 150 000; ... 5 ... 10 millions 300 000; ... 10 ... 20 millions 500 000; ... 20 ... 30 millions 1 000 000; ... 30 ... 50 millions 2 000 000", txt l. 20105-20120; lower edge included, upper excluded)
#guard [499999, 500000, 999999, 1000000, 1499999, 1500000, 1999999, 2000000, 2499999, 2500000, 4999999, 5000000, 9999999,
        10000000, 19999999, 20000000, 29999999, 30000000].map CmGlobal.MF.igsAmount ==
       [20000, 30000, 30000, 40000, 40000, 50000, 50000, 60000, 60000, 150000, 150000, 300000, 300000, 500000, 500000,
        1000000, 1000000, 2000000]
-- provenance: statute (CGI 2026 art. C 40 (2) "les tarifs ... sont réduits de moitié en cas d'adhésion à un Centre de Gestion Agréé": 7 654 321 is in the 5-10 million class, 300 000 / 2 = 150 000; non-member 300 000)
#guard CmGlobal.MF.igsDue true 7654321 == 150000 && CmGlobal.MF.igsDue false 7654321 == 300000
-- provenance: statute (CGI 2026 art. C 13 (1) "0,494 % ... petites entreprises ... plancher de FCFA 50 000 et un plafond de FCFA 140 000; 0,283 % ... moyennes ... plancher de FCFA 141 500 et un plafond de FCFA 4 500 000; 0,159 % ... grandes ... plancher de FCFA 5 000 000 et un plafond de FCFA 2,5 milliards", txt l. 19858-19864; classes small < 50 m, large from 3 bn as in the model. Hand: 12 345 678 * 0.494 % = 60 987.65 -> 60 987; 9 000 000 -> 44 460 < floor 50 000; 40 000 000 -> 197 600 > cap 140 000; 50 000 000 * 0.283 % = 141 500; 123 456 789 * 0.283 % = 349 382.71 -> 349 382; 2 999 999 999 -> 8 489 999.99 > cap 4 500 000; 3 000 000 000 * 0.159 % = 4 770 000 < floor 5 000 000; 3 456 789 012 * 0.159 % = 5 496 294.53 -> 5 496 294; 2 000 000 000 000 -> 3.18 bn > cap 2.5 bn)
#guard [12345678, 9000000, 40000000, 49999999, 50000000, 123456789, 2999999999, 3000000000, 3456789012,
        2000000000000].map CmGlobal.MF.patenteDue ==
       [60987, 50000, 140000, 140000, 141500, 349382, 4500000, 5000000, 5496294, 2500000000]

def tgPins (ps : List Int) : TaxKernel.Global.CanonGlobal :=
  { id := "h", household := { id := "h" }, purchases := ps.map fun p => { kind := .home, price := p } }
-- provenance: statute (CGI 2026 art. 586 "F CFA 25 000 pour la valeur comprise entre 0 et 1 000 000 F CFA; 50 000 ... entre 1 000 001 et 20 000 000; 75 000 ... 20 000 001 et 50 000 000; 150 000 ... 50 000 001 et 100 000 000; 250 000 ... 100 000 001 et 500 000 000; 400 000 au-dessus de 500 000 000 F CFA", txt l. 10638-10660; each band edge)
#guard (CmGlobal.timbreGradue.run [] (tgPins [1000000, 1000001, 20000000, 20000001, 50000000, 50000001, 100000000,
        100000001, 500000000, 500000001]) []).map (·.due) ==
       [25000, 50000, 50000, 75000, 75000, 150000, 150000, 250000, 250000, 400000]

def g26Pins : TaxKernel.Global.CanonGlobal := { id := "h", household := { id := "h" }, year := 2026 }
-- provenance: statute (CGI 2026 art. 231 "110 F CFA à prélever sur le litre de super; 65 F CFA ... le litre de gasoil", txt l. 6790-6797: quantity in millilitres (CmGlobal/Consumption.lean l. 75 divides by 1 000): 12 345 678 ml = 12 345.678 l x 110 = 1 358 024.58 -> 1 358 024; gasoil 12 345.678 l x 65 = 802 469.07 -> 802 469; petrol without sub not super: none)
#guard CmGlobal.classifiedExcise g26Pins { good := .petrol, amount := 0, quantity := 12345678 } { sub := "super" } == some 1358024 &&
       CmGlobal.classifiedExcise g26Pins { good := .diesel, amount := 0, quantity := 12345678 } {} == some 802469 &&
       CmGlobal.classifiedExcise g26Pins { good := .petrol, amount := 0, quantity := 12345678 } {} == none

def grPins : TaxKernel.Global.CanonGlobal := { id := "h", household := { id := "h", rentalIncome := 12345678 }, year := 2026 }
def grpPins : TaxKernel.Global.CanonGlobal := { grPins with raw := Lean.Json.mkObj [("incomePayers", Lean.Json.mkObj
  [("rentalIncome", Lean.Json.mkObj [("payer", "privateIndividual")])])] }
-- provenance: statute (CGI 2026 art. 48 (2) deduction "30 % du revenu brut" l. 2841-2843; art. 69 (2) l. 3170 rate of art. 17 = 30 %; art. C 83 (1) l. 20678 10 % CAC: 70 % x 33 % = 23.1 %; 12 345 678 x 0.231 = 2 851 851.6 -> 2 851 851. Private tenant: art. 89 l. 3409-3416 "taux libératoire de 10%, majoré de 10 %" = 11 %: 1 358 024.58 -> 1 358 024)
#guard (CmGlobal.MF.rentalCharges grPins).map (fun c => (c.base, c.due)) == [(12345678, 2851851)] &&
       (CmGlobal.MF.rentalCharges grpPins).map (fun c => (c.base, c.due)) == [(12345678, 1358024)]

def co1Pins : TaxKernel.Global.Company := { turnover := 1000000000, profit := 123456789, paymentsAbroad := [{ kind := .royalty, amount := 12345678, toCompany := true }] }
def gcPins : TaxKernel.Global.CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, year := 2026, company := co1Pins, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("turnover", Lean.toJson (1000000000 : Int))])] }
def gmPins : TaxKernel.Global.CanonGlobal := { gcPins with company := { co1Pins with profit := 1234567 } }
-- provenance: statute (CGI 2026 art. 17 bis l. 1774-1783 turnover up to "(3) milliards est fixé à 25%": profit 123 456 789 rounded down to 1 000 = 123 456 000 x 25 % = 30 864 000; art. C 83 (1) 10 % CAC = 3 086 400; art. 225 ter TSR 15 % of 12 345 678 = 1 851 851.7 -> 1 851 851; art. C 83 (2) l. 20681 "cinq pour cent (5 %) du principal ... taxe spéciale sur le revenu" = 92 592.55 -> 92 592)
#guard (CmGlobal.corporate.run [] gcPins []).map (fun c => (c.tax, c.due)) ==
       [("Impôt sur les sociétés", 30864000), ("Centimes additionnels communaux (IS)", 3086400), ("IRCM (retenue)", 0),
        ("Taxe spéciale sur les revenus (non-résidents)", 1851851), ("Centimes additionnels communaux (TSR)", 92592)]
-- provenance: statute (CGI 2026 art. 17 (1) l. 1741 "fixé à 30 %" when turnover is not shown: 123 456 000 x 30 % = 37 036 800, CAC 10 % = 3 703 680)
#guard ((CmGlobal.corporate.run [] { gcPins with raw := Lean.Json.mkObj [] } []).map (fun c => (c.tax, c.due))).take 2 ==
       [("Impôt sur les sociétés", 37036800), ("Centimes additionnels communaux (IS)", 3703680)]
-- provenance: statute (CGI 2026 art. 21 (1) a l. 2220-2232 minimum 2 % of turnover with 10 % CAC: 1 000 000 000 x 2.2 % = 22 000 000 exceeds 25 % of 1 234 000)
#guard ((CmGlobal.corporate.run [] gmPins []).map (fun c => (c.tax, c.due))).take 2 ==
       [("Impôt sur les sociétés", 22000000), ("Centimes additionnels communaux (IS)", 0)]
-- provenance: statute (CGI 2026 art. 225 ter 15 % and art. C 83 (2) 5 %: as above)
#guard (CmGlobal.Y2026.Req39TsrTiers.tsrCharges gcPins).map (fun c => c.due) == [1851851, 92592]

-- provenance: statute (CGI 2026 art. C 53 "(1) ... fixé à 0,1 % ... (2) ... de 500 000 000 à 1 000 000 000 de F CFA : 0,2% ; au-delà de 1 000 000 000 de F CFA : 0,3 %", txt l. 24479-24484. Hand: 400 000 001 x 0.1 % = 400 000.001 -> 400 000; 1 234 567 890: 500 000 + 1 000 000 + 234 567 890 x 0.3 % = 703 703.67 -> 2 203 703; 777 777 777: 500 000 + 277 777 777 x 0.2 % = 555 555.55 -> 1 055 555)
#guard [400000001, 1234567890, 777777777].map CmGlobal.Y2026.tf26 == [400000, 2203703, 1055555]

end CmGlobal.Pins
