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
    { good := .petrol, name := "Excise petroleum spirit (2710.12.10)", perUnitNum := 2340, perUnitDen := 1000, vatBp := 1600, statute := "Second Schedule heading 9 (3) (a) (Act No. 24 of 2024): K2.34 per litre (not amended by Acts No. 11 or 18 of 2025)" } ]

def excise26 : Family := R4.exciseFamily "Excise duty (Customs and Excise Act, Second Schedule)" accises26

def exciseFamilies26 : List Family := [excise26]

def exciseNotes26 (g : CanonGlobal) : List String :=
  if g.consumption.isEmpty then [] else
  ["zero-rated and exempt supplies are not listed in the guide: not applied",
   "Zambia 2026 excise: clear beer 40 % (Act No. 18 of 2025), wine and spirits 80 % (Act No. 11 of 2025), petroleum spirit K2.34 a litre; cigarettes (K750 per Act No. 11 of 2025), non-alcoholic drinks (K2.00), diesel and opaque beer not modelled (the amending Acts print the figure but not the unit; consolidated Second Schedule not held)"]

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
#guard excise26.name == ZmGlobal.excise.name

end ZmGlobal.Y2026
