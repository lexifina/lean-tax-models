import ZmGlobal.Consumption

/-! # Zambia 2026: excise duty (5121)

Customs and Excise (Amendment) (No. 2) Act No. 18 of 2025 (assent 23 December 2025, in operation 1 January 2026;
parliament.gov.zm PDF via copy of 2026-08-13, read),
App. II (a): Second Schedule heading 4 "opposite subheading 2203.00.90, by the deletion of the figure "50%" and the
substitution therefor of the figure "40%"" (clear beer 40 %). Headings 5 (wine 22.04, 22.05), 6 (spirits) and 9
(petroleum spirit) are not amended by Act No. 18: wine and spirits stay at 80 % as set by Customs and Excise
(Amendment) Act No. 11 of 2025 (assent 8 August 2025, in operation from 19 August 2025, read: "by the deletion of the
figure "60%" and the substitution therefor of the figure "80%""), petroleum spirit at K2.34 a litre (Act No. 24 of
2024). The 2026 family charges these rates on every 2026 event (one period: no change inside 2026). VAT 16 % on the
excise-inclusive value as in the 2025 family. Acts of 2026 Nos. 1-74 list no Customs and Excise amendment (
Nos. 34, 35 not fetched). -/

namespace ZmGlobal.Y2026
open TaxKernel TaxKernel.Global

def accises26 : List R4.Exc :=
  [ { good := .beer, name := "Excise clear beer (2203.00.90)", advBp := 4000, vatBp := 1600, statute := "Second Schedule heading 4, 2203.00.90: 40 % from 1 Jan 2026 (Customs and Excise (Amendment) (No. 2) Act No. 18 of 2025, App. II (a))" },
    { good := .wine, name := "Excise wine (22.04)", advBp := 8000, vatBp := 1600, statute := "Second Schedule heading 5, 22.04: 80 % (Act No. 11 of 2025, from 19 Aug 2025; not amended by Act No. 18 of 2025)" },
    { good := .spirits, name := "Excise spirits (Ex.22.08)", advBp := 8000, vatBp := 1600, statute := "Second Schedule heading 6, Ex.22.08: 80 % (Act No. 11 of 2025, from 19 Aug 2025; not amended by Act No. 18 of 2025)" },
    { good := .petrol, name := "Excise petroleum spirit (2710.12.10)", perUnitNum := 2340, perUnitDen := 1000, vatBp := 1600, statute := "Second Schedule heading 9 (3) (a) (Act No. 24 of 2024): K2.34 per litre (not amended by Acts No. 11 or 18 of 2025)" },
    { good := .diesel, name := "Excise automotive gas-oils / diesel (2710.19.10)", perUnitNum := 750, perUnitDen := 1000, vatBp := 1600, statute := "Second Schedule heading 9 (3) (e) (Act No. 24 of 2024 App. II (e); unit K0.75/ltr in ZRA National Tariff Book May 2025 p. 457; unchanged by Acts 11 & 18 of 2025): K0.75 per litre" },
    { good := .cigarettes, name := "Excise cigarettes (24.02)", perUnitNum := 750, perUnitDen := 1000, vatBp := 1600, statute := "Second Schedule heading 7 (2) (Act No. 11 of 2025 App. I (f) (i), from 19 Aug 2025; unchanged by Act No. 18 of 2025; unit per mille in ZRA National Tariff Book May 2025 p. 456): K750 per 1,000 sticks" },
    { good := .electricity, name := "Excise electrical energy (2716.00.00)", advBp := 300, vatBp := 1600, statute := "Second Schedule heading 10 (2716.00.00, ZRA National Tariff Book May 2025 p. 457; unchanged by Acts 24/2024, 11/2025, 18/2025): 3 %" },
    { good := .communication, name := "Excise airtime / electronic communications (Eighth Schedule heading 1)", advBp := 1750, vatBp := 1600, statute := "Customs and Excise Act Cap. 322 s. 76B & Eighth Schedule heading 1 (0000.11-19: Voice, SMS/MMS, Data, Other; confirmed in ZRA 2026 Customs Tariff Book p. 542; unchanged by Act 18/2025): 17.5 %" },
    { good := .heatingOil, name := "Excise other fuel oils / heating oil (2710.19.20)", perUnitNum := 1050, perUnitDen := 1000, vatBp := 1600, statute := "Second Schedule heading 9 (3) (f) (Act No. 24 of 2024 App. II (e); unit K1.05/ltr in ZRA 2026 Customs Tariff Book p. 458; unchanged by Acts 11 & 18 of 2025): K1.05 per litre" } ]

/-- Zambia 2026 VAT: identical to 2025 except mains water supply (`.water`) moves from `.exempt` to `.zero`
per ZRA 2026 Budget Highlights §2.1.2 (sha256
`d921802bd4ce207a11b069df742152718f649539b7e137f2eba92bfeb45e2bd1`: `"2.1.2 Zero rate the supply of mains water ...
Currently, mains water supply services are VAT exempt"`). Consumers still pay 0 % VAT; water utilities gain input VAT credit. -/
def vatX26 : Vat :=
  { ZmGlobal.vatX with
    classOf := fun gd => match gd with
      | .water => .zero
      | _ => ZmGlobal.vatX.classOf gd }

def vat26 : Family :=
  { (ZmGlobal.zmVatFamily vatX26 "Value Added Tax Act Cap. 331 ss. 8 (1) (a) (Act 27/2023 s. 3) & 28 (16 % standard; K800 000 statutory / >K400 000 voluntary registration threshold unchanged in 2026; Act 19/2025 amends s. 19 remission only); VAT (Exemption) Order Groups 2, 3, 6, 7 & VAT (Zero-Rating) Order Groups 5, 6; mains water zero-rated in 2026 per ZRA 2026 Budget Highlights §2.1.2")
    with name := ZmGlobal.vat.name }

#guard vatX26.classOf .water == .zero ∧ ZmGlobal.vatX.classOf .water == .exempt
#guard vatX26.proRataBp [{ good := .water, net := 10000 }] == 10000 ∧ ZmGlobal.vatX.proRataBp [{ good := .water, net := 10000 }] == 0
#guard vat26.name == ZmGlobal.vat.name
-- 2026 VAT registration threshold boundary checks (same K800 000 statutory / >K400 000 voluntary rule as 2025)
#guard (vat26.run [] { id := "v26_1", entity := .company, household := { id := "v26_1" }, company := { turnover := 800000, sales := [{ good := .other, net := 100000 }] } } []).map (·.due) == [0]
#guard (vat26.run [] { id := "v26_2", entity := .company, household := { id := "v26_2" }, company := { turnover := 800001, sales := [{ good := .other, net := 100000 }] } } []).map (·.due) == [16000]
#guard (vat26.run [] { id := "v26_3", entity := .company, household := { id := "v26_3" }, company := { turnover := 500000, flags := ["voluntaryVat"], sales := [{ good := .other, net := 100000 }] } } []).map (·.due) == [16000]
#guard (vat26.run [] { id := "v26_4", entity := .company, household := { id := "v26_4" }, company := { sales := [{ good := .other, net := 100000 }] } } []).map (·.due) == [16000]

def excise26 : Family := R4.exciseFamily "Excise duty (Customs and Excise Act, Second Schedule)" accises26

def exciseFamilies26 : List Family := [excise26]

def exciseNotes26 (g : CanonGlobal) : List String :=
  if g.consumption.isEmpty then [] else
  ["VAT exempt/zero-rated classes & K800 000 statutory / >K400 000 voluntary registration threshold modelled per VAT Act Cap. 331 ss. 8 (1) (a), 28, VAT (Exemption) & (Zero-Rating) Orders (ZRA VAT Guide 2023 pp. 15-16, VAT Liability Guide & 2026 Budget Highlights §2.1.2): medicines, books & mains water zero-rated in 2026; health, education, residential rent, financial & insurance (5 % IPL applies) exempt; partial-scope groups (.food, .transport), commercial-property 16 % rent, and bottled water not separately distinguished",
   "Zambia 2026 excise: clear beer 40 % (Act No. 18 of 2025), wine and spirits 80 % (Act No. 11 of 2025), petrol K2.34/ltr, diesel K0.75/ltr, other fuel oils / heating oil K1.05/ltr (2710.19.20, Act No. 24 of 2024; domestic kerosene K0.54/ltr & VAT-exempt not separately distinguished), cigarettes K750/mille (Act No. 11 of 2025), electricity 3 % (Second Schedule heading 10), airtime/electronic communications 17.5 % (Eighth Schedule heading 1, ZRA 2026 Tariff Book p. 542); non-alcoholic drinks (heterogeneous subheadings) and opaque beer (K0.25/ltr) not modelled"]

/- 10 000 paid, VAT 16 % and excise inside; the kernel part rounds down at each step (net of VAT 8 620, as the 2025
guard 3 232 for 60 %): beer 8 620 / 1.40 = 6 157 -> x 0.40 = 2 462; wine/spirits 8 620 / 1.80 = 4 788 -> x 0.80 = 3 830. -/
#guard (R4.exciseCharges accises26 [{ good := .beer, amount := 10000, quantity := 1000, abvBp := 500 }] []).map (·.due) == [2462]
#guard (R4.exciseCharges accises26 [{ good := .wine, amount := 10000, quantity := 1000, abvBp := 1200 }] []).map (·.due) == [3830]
#guard (R4.exciseCharges accises26 [{ good := .spirits, amount := 10000, quantity := 1000, abvBp := 4000 }] []).map (·.due) == [3830]
/- Year boundary: the same beer through the 2025 definition gives 3 232 at 60 % (1 Jan-18 Aug 2025) and 2 873 at 50 % from
19 Aug 2025 (Act No. 11 of 2025; the 2025 list is dated since FIXES_2025 batch 3: entry 0 to 18 Aug, entry 1 from 19 Aug). -/
#guard (R4.exciseCharges ((ZmGlobal.accises.drop 1).take 1) [{ good := .beer, amount := 10000, quantity := 1000, abvBp := 500 }] []).map (·.due) == [2873]
#guard (R4.exciseCharges (ZmGlobal.accises.take 1) [{ good := .beer, amount := 10000, quantity := 1000, abvBp := 500 }] []).map (·.due) == [3232]
/- Petroleum spirit unchanged in both years. -/
#guard (R4.exciseCharges accises26 [{ good := .petrol, amount := 100000, quantity := 10000 }] []).map (·.due) ==
  (R4.exciseCharges ZmGlobal.accises [{ good := .petrol, amount := 100000, quantity := 10000 }] []).map (·.due)
#guard (R4.exciseCharges accises26 [{ good := .diesel, amount := 30000, quantity := 1000000 }] []).map (·.due) == [750]
#guard (R4.exciseCharges accises26 [{ good := .cigarettes, amount := 2000, quantity := 1000000 }] []).map (·.due) == [750]
#guard (R4.exciseCharges accises26 [{ good := .electricity, amount := 10000, quantity := 1000 }] []).map (·.due) == [251]
#guard (R4.exciseCharges accises26 [{ good := .communication, amount := 13630 }] []).map (·.due) == [1750]
#guard (R4.exciseCharges accises26 [{ good := .heatingOil, amount := 20000, quantity := 1000000 }] []).map (·.due) == [1050]
#guard excise26.name == ZmGlobal.excise.name

end ZmGlobal.Y2026
