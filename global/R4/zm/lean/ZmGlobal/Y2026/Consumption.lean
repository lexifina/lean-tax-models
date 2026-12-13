import ZmGlobal.Consumption
import TaxKernel.WellFormed
import ZmGlobal.Sub

/-! # Zambia 2026: excise duty (5121)

Customs and Excise (Amendment) (No. 2) Act No. 18 of 2025 (assent 23 December 2025, in operation 1 January 2026;
parliament.gov.zm PDF via the Internet Archive 20260813, read by research F, `y2026/workB/fetch/zm/cea18.pdf.txt`),
App. II (a): Second Schedule heading 4 "opposite subheading 2203.00.90, by the deletion of the figure "50%" and the
substitution therefor of the figure "40%"" (clear beer 40 %, A). Headings 5 (wine 22.04, 22.05), 6 (spirits) and 9
(petroleum spirit) are not amended by Act No. 18: wine and spirits stay at 80 % as set by Customs and Excise
(Amendment) Act No. 11 of 2025 (assent 8 August 2025, in operation from 19 August 2025, read: "by the deletion of the
figure "60%" and the substitution therefor of the figure "80%""), petroleum spirit at K2.34 a litre (Act No. 24 of
2024). The 2026 family charges these rates on every 2026 event (one period: no change inside 2026). VAT 16 % on the
excise-inclusive value as in the 2025 family. Acts of 2026 Nos. 1-74 list no Customs and Excise amendment (research F;
Nos. 34, 35 not fetched). Builder 3. -/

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
    { good := .heatingOil, name := "Excise other fuel oils / heating oil (2710.19.20)", perUnitNum := 1050, perUnitDen := 1000, vatBp := 1600, statute := "Second Schedule heading 9 (3) (f) (Act No. 24 of 2024 App. II (e); unit K1.05/ltr in ZRA 2026 Customs Tariff Book p. 458; unchanged by Acts 11 & 18 of 2025): K1.05 per litre" },
    { good := .nonAlcoholic, name := "Excise non-alcoholic beverages (20.09 / 2202.10.20/.91/.99)", perUnitNum := 2000, perUnitDen := 1000, vatBp := 1600, statute := "Second Schedule headings 1 (20.09 juices) & 3 (2)-(4) (2202.10.20/.91/.99 aerated/sweetened drinks; Act No. 11 of 2025 App. I (a)-(b), unchanged by Act No. 18 of 2025; ZRA 2026 Customs Tariff Book pp. 456-457): K2.00 per litre" } ]

/-- Zambia 2026 VAT: identical to 2025 except mains water supply (`.water`) moves from `.exempt` to `.zero`
per ZRA 2026 Budget Highlights §2.1.2 (held `owners/ZM/law/zra/2026-Budget-Highlights.pdf`, sha256
`d921802bd4ce207a11b069df742152718f649539b7e137f2eba92bfeb45e2bd1`: `"2.1.2 Zero rate the supply of mains water ...
Currently, mains water supply services are VAT exempt"`). Consumers still pay 0 % VAT; water utilities gain input VAT credit. -/
def vatX26 : Vat :=
  { ZmGlobal.vatX with
    classOf := fun gd => match gd with
      | .water => .zero
      | _ => ZmGlobal.vatX.classOf gd }

-- provenance: property (well-formedness of the parameter record)
theorem vatX26_valid : TaxKernel.Global.Vat.wf vatX26 = true := by decide

def vat26 : Family :=
  { (ZmGlobal.zmVatFamily vatX26 "Value Added Tax Act Cap. 331 ss. 8 (1) (a) (Act 27/2023 s. 3) & 28 (16 % standard; K800 000 statutory / >K400 000 voluntary registration threshold unchanged in 2026; Act 19/2025 amends s. 19 remission only); VAT (Exemption) Order Groups 2, 3, 6, 7 & VAT (Zero-Rating) Order Groups 5, 6; mains water zero-rated in 2026 per ZRA 2026 Budget Highlights §2.1.2")
    with name := ZmGlobal.vat.name }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vatX26.classOf .water == .zero ∧ ZmGlobal.vatX.classOf .water == .exempt
#guard vatX26.proRataBp [{ good := .water, net := 10000 }] == 10000 ∧ ZmGlobal.vatX.proRataBp [{ good := .water, net := 10000 }] == 0
#guard vat26.name == ZmGlobal.vat.name
-- 2026 VAT registration threshold boundary checks (same K800 000 statutory / >K400 000 voluntary rule as 2025)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (vat26.run [] { id := "v26_1", entity := .company, household := { id := "v26_1" }, company := { turnover := 800000, sales := [{ good := .other, net := 100000 }] } } []).map (·.due) == [0]
#guard (vat26.run [] { id := "v26_2", entity := .company, household := { id := "v26_2" }, company := { turnover := 800001, sales := [{ good := .other, net := 100000 }] } } []).map (·.due) == [16000]
#guard (vat26.run [] { id := "v26_3", entity := .company, household := { id := "v26_3" }, company := { turnover := 500000, flags := ["voluntaryVat"], sales := [{ good := .other, net := 100000 }] } } []).map (·.due) == [16000]
#guard (vat26.run [] { id := "v26_4", entity := .company, household := { id := "v26_4" }, company := { sales := [{ good := .other, net := 100000 }] } } []).map (·.due) == [16000]

/-- 2026-specific Second Schedule sub-category excises per Customs and Excise (Amendment) (No. 2) Act No. 18 of 2025
s. 12 & Appendix II (b), (d) (in operation 1 Jan 2026; held `R4/zm/law/zm_cea18_2025.pdf`, sha256
`8509ebfa38764005fabc8074d287096e4ec809166829222f1a343cb939c4970a`, pp. 287-288):
* Heading 12 (2)-(3) (`3923.21.91`, `3923.29.91`): plastic carrier bags raised from `30 %` to `100 %`.
* Heading 16 (`9302.00.00`-`9304.00.00`): firearms & other arms `30 %` (new from 1 Jan 2026).
* Heading 17 (`9306.21.00`/`.29.00`/`.30.00`): cartridges `30 %` (new from 1 Jan 2026). -/
def zmSubExcises26 : List ExciseRule :=
  [ { good := .other, sub := ZmGlobal.ZmSub.«plasticBags».text, name := "Excise plastic carrier bags (3923.21.91/.29.91)", adValoremBp := 10000, valueBase := .beforeTax, vatBp := 1600, statute := "Second Schedule heading 12 (2)-(3) (3923.21.91, 3923.29.91; Act No. 18 of 2025 s. 12 & App. II (b), from 1 Jan 2026): 100 %" },
    { good := .other, sub := ZmGlobal.ZmSub.«carrierBags».text, name := "Excise plastic carrier bags (3923.21.91/.29.91)", adValoremBp := 10000, valueBase := .beforeTax, vatBp := 1600, statute := "Second Schedule heading 12 (2)-(3) (3923.21.91, 3923.29.91; Act No. 18 of 2025 s. 12 & App. II (b), from 1 Jan 2026): 100 %" },
    { good := .other, sub := ZmGlobal.ZmSub.«firearms».text, name := "Excise firearms & other arms (93.02-93.04)", adValoremBp := 3000, valueBase := .beforeTax, vatBp := 1600, statute := "Second Schedule heading 16 (9302.00.00-9304.00.00; Act No. 18 of 2025 s. 12 & App. II (d), from 1 Jan 2026): 30 %" },
    { good := .other, sub := ZmGlobal.ZmSub.«cartridges».text, name := "Excise cartridges (9306.21/.29/.30)", adValoremBp := 3000, valueBase := .beforeTax, vatBp := 1600, statute := "Second Schedule heading 17 (9306.21.00/.29.00/.30.00; Act No. 18 of 2025 s. 12 & App. II (d), from 1 Jan 2026): 30 %" } ]

def accises26D : List ExciseRule := (accises26.map R4.Exc.toRule) ++ ZmGlobal.zmSubExcises ++ zmSubExcises26

def excise26 : Family :=
  { name := ZmGlobal.excise.name, covers := [.excise],
    run := fun _ g _ => ZmGlobal.zmExciseCharges true accises26D g }

def exciseFamilies26 : List Family := [excise26]

def exciseNotes26 (g : CanonGlobal) : List String :=
  if g.consumption.isEmpty then [] else
  ["VAT exempt/zero-rated classes & K800 000 statutory / >K400 000 voluntary registration threshold modelled per VAT Act Cap. 331 ss. 8 (1) (a), 28, VAT (Exemption) & (Zero-Rating) Orders (ZRA VAT Guide 2023 pp. 15-16, VAT Liability Guide & 2026 Budget Highlights §2.1.2): medicines, books & mains water zero-rated in 2026; health, education, residential rent, financial & insurance (5 % IPL applies) exempt; partial-scope groups (.food, .transport), commercial-property 16 % rent, and bottled water not separately distinguished",
   "Zambia 2026 excise: clear beer 40 % (Act No. 18 of 2025), opaque beer K0.25/ltr (sub opaque, heading 4 (a)), wine and spirits 80 % (Act No. 11 of 2025), cider 60 % (sub cider, heading 5 (3)), non-alcoholic beverages K2.00/ltr (headings 1 & 3 (2)-(4), Act No. 11 of 2025; sub mineralWater/bottledWater K1.00/ltr heading 2; sub sweetenedWater/stillWater K0.30/ltr heading 3 (1)), petrol K2.34/ltr, diesel K0.75/ltr, other fuel oils / heating oil K1.05/ltr (2710.19.20, Act No. 24 of 2024; domestic kerosene 0 % / jet kerosene K0.54/ltr not separately distinguished), cigarettes K750/mille & other manufactured tobacco 145 % or K750/kg (heading 7 (2)-(3), Act No. 11 of 2025; sub nicotine/heatedTobacco 145 % heading 7 (4)), electricity 3 % (heading 10), airtime/electronic communications 17.5 % (Eighth Schedule heading 1, ZRA 2026 Tariff Book p. 542)"]

/- 10 000 paid, VAT 16 % and excise inside; the kernel part rounds down at each step (net of VAT 8 620, as the 2025
guard 3 232 for 60 %): beer 8 620 / 1.40 = 6 157 -> x 0.40 = 2 462; wine/spirits 8 620 / 1.80 = 4 788 -> x 0.80 = 3 830. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges accises26 [{ good := .beer, amount := 10000, quantity := 1000, abvBp := 500 }] []).map (·.due) == [2462]
#guard (R4.exciseCharges accises26 [{ good := .wine, amount := 10000, quantity := 1000, abvBp := 1200 }] []).map (·.due) == [3830]
#guard (R4.exciseCharges accises26 [{ good := .spirits, amount := 10000, quantity := 1000, abvBp := 4000 }] []).map (·.due) == [3830]
/- Year boundary: the same beer through the 2025 definition gives 3 232 at 60 % (1 Jan-18 Aug 2025) and 2 873 at 50 % from
19 Aug 2025 (Act No. 11 of 2025; the 2025 list is dated since FIXES_2025 batch 3: entry 0 to 18 Aug, entry 1 from 19 Aug). -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges ((ZmGlobal.accises.drop 1).take 1) [{ good := .beer, amount := 10000, quantity := 1000, abvBp := 500 }] []).map (·.due) == [2873]
#guard (R4.exciseCharges (ZmGlobal.accises.take 1) [{ good := .beer, amount := 10000, quantity := 1000, abvBp := 500 }] []).map (·.due) == [3232]
/- Petroleum spirit unchanged in both years. -/
#guard (R4.exciseCharges accises26 [{ good := .petrol, amount := 100000, quantity := 10000 }] []).map (·.due) ==
  (R4.exciseCharges ZmGlobal.accises [{ good := .petrol, amount := 100000, quantity := 10000 }] []).map (·.due)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges accises26 [{ good := .diesel, amount := 30000, quantity := 1000000 }] []).map (·.due) == [750]
#guard (R4.exciseCharges accises26 [{ good := .cigarettes, amount := 2000, quantity := 1000000 }] []).map (·.due) == [750]
#guard (R4.exciseCharges accises26 [{ good := .electricity, amount := 10000, quantity := 1000 }] []).map (·.due) == [251]
#guard (R4.exciseCharges accises26 [{ good := .communication, amount := 13630 }] []).map (·.due) == [1750]
#guard (R4.exciseCharges accises26 [{ good := .heatingOil, amount := 20000, quantity := 1000000 }] []).map (·.due) == [1050]
#guard (excise26.run [] (ZmGlobal.excT "{\"id\":\"na26\",\"year\":2026,\"household\":{\"id\":\"na26\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"nonAlcoholic\",\"amount\":5000,\"quantity\":100000}]}") []).map (·.due) == [200]
#guard (excise26.run [] (ZmGlobal.excT "{\"id\":\"na26m\",\"year\":2026,\"household\":{\"id\":\"na26m\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"nonAlcoholic\",\"sub\":\"mineralWater\",\"amount\":5000,\"quantity\":100000}]}") []).map (·.due) == [100]
#guard (excise26.run [] (ZmGlobal.excT "{\"id\":\"na26s\",\"year\":2026,\"household\":{\"id\":\"na26s\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"nonAlcoholic\",\"sub\":\"sweetenedWater\",\"amount\":5000,\"quantity\":100000}]}") []).map (·.due) == [30]
#guard (excise26.run [] (ZmGlobal.excT "{\"id\":\"op26\",\"year\":2026,\"household\":{\"id\":\"op26\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"sub\":\"opaque\",\"amount\":5000,\"quantity\":100000}]}") []).map (·.due) == [25]
#guard (excise26.run [] (ZmGlobal.excT "{\"id\":\"cid26\",\"year\":2026,\"household\":{\"id\":\"cid26\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"wine\",\"sub\":\"cider\",\"amount\":10000}]}") []).map (·.due) == [3232]
#guard (excise26.run [] (ZmGlobal.excT "{\"id\":\"tob26a\",\"year\":2026,\"household\":{\"id\":\"tob26a\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":28420,\"massG\":1000}]}") []).map (·.due) == [14500]
#guard (excise26.run [] (ZmGlobal.excT "{\"id\":\"tob26b\",\"year\":2026,\"household\":{\"id\":\"tob26b\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1160,\"massG\":1000}]}") []).map (·.due) == [750]
#guard (excise26.run [] (ZmGlobal.excT "{\"id\":\"tob26c\",\"year\":2026,\"household\":{\"id\":\"tob26c\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"sub\":\"nicotine\",\"amount\":28420}]}") []).map (·.due) == [14500]
#guard excise26.name == ZmGlobal.excise.name

-- Fix 69 guards (2026 Second Schedule headings 8, 11, 12 [100 %], 13, 16-17 [30 %])
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (excise26.run [] (ZmGlobal.excT "{\"id\":\"cem26\",\"year\":2026,\"household\":{\"id\":\"cem26\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"sub\":\"cement\",\"amount\":5000,\"quantity\":10000}]}") []).map (·.due) == [400]
#guard (excise26.run [] (ZmGlobal.excT "{\"id\":\"cos26\",\"year\":2026,\"household\":{\"id\":\"cos26\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"sub\":\"cosmetics\",\"amount\":13920}]}") []).map (·.due) == [2000]
#guard (excise26.run [] (ZmGlobal.excT "{\"id\":\"bag26\",\"year\":2026,\"household\":{\"id\":\"bag26\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"sub\":\"plasticBags\",\"amount\":23200}]}") []).map (·.due) == [10000]
#guard (excise26.run [] (ZmGlobal.excT "{\"id\":\"ecig26\",\"year\":2026,\"household\":{\"id\":\"ecig26\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"sub\":\"ecigarettes\",\"amount\":28420}]}") []).map (·.due) == [14500]
#guard (excise26.run [] (ZmGlobal.excT "{\"id\":\"arm26\",\"year\":2026,\"household\":{\"id\":\"arm26\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"sub\":\"firearms\",\"amount\":15080}]}") []).map (·.due) == [3000]
#guard (excise26.run [] (ZmGlobal.excT "{\"id\":\"crt26\",\"year\":2026,\"household\":{\"id\":\"crt26\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"sub\":\"cartridges\",\"amount\":15080}]}") []).map (·.due) == [3000]

-- Fix 70 guards (2026 parity for headings 9 (1)-(3) coal/coke/kerosene/whiteSpirit/LPG & heading 15 reconstituted milk)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (excise26.run [] (ZmGlobal.excT "{\"id\":\"coal26\",\"year\":2026,\"household\":{\"id\":\"coal26\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"sub\":\"coal\",\"amount\":12180}]}") []).map (·.due) == [500]
#guard (excise26.run [] (ZmGlobal.excT "{\"id\":\"ker26\",\"year\":2026,\"household\":{\"id\":\"ker26\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"heatingOil\",\"sub\":\"kerosene\",\"amount\":10000,\"quantity\":100000}]}") []).map (·.due) == [54]
#guard (excise26.run [] (ZmGlobal.excT "{\"id\":\"lpg26\",\"year\":2026,\"household\":{\"id\":\"lpg26\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"gas\",\"sub\":\"lpg\",\"amount\":10000,\"quantity\":100000}]}") []).map (·.due) == [54]
#guard (excise26.run [] (ZmGlobal.excT "{\"id\":\"milk26\",\"year\":2026,\"household\":{\"id\":\"milk26\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"sub\":\"reconstitutedMilk\",\"amount\":5000,\"quantity\":100000}]}") []).map (·.due) == [150]

end ZmGlobal.Y2026

-- B6 statute tests: begin (kwacha, 2026 household lines read by parseGlobal; prices include the excise and 16 % VAT on the excise-inclusive value; expected values by arithmetic from the anchored rates (ZmGlobal/Anchors.lean); not the model's output)
section B6Excise
private def b6g (s : String) : TaxKernel.Global.CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
/- Customs and Excise Act Second Schedule as amended by Act No. 18 of 2025 s. 12, App. II (from 1 January 2026):
   plastic carrier bags 100 %, firearms 30 %, cartridges 30 % of the value. Price = value x (1 + rate) x 1,16:
   bags 232 000 -> value 100 000, excise 100 000; firearms 150 800 -> value 100 000, excise 30 000;
   cartridges 150 800 -> 30 000. -/
-- provenance: statute (Customs and Excise Act Second Schedule headings 12 (2)-(3), 16, 17 (Act No. 18 of 2025 s. 12, App. II (b), (d)), via anchor anchor_ZmGlobal_Y2026_zmSubExcises26)
#guard (ZmGlobal.zmExciseCharges true ZmGlobal.Y2026.accises26D (b6g "{\"id\":\"z\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"sub\":\"plasticBags\",\"amount\":232000}]}")).map (·.due) == [100000]
#guard (ZmGlobal.zmExciseCharges true ZmGlobal.Y2026.accises26D (b6g "{\"id\":\"z\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"sub\":\"firearms\",\"amount\":150800}]}")).map (·.due) == [30000]
#guard (ZmGlobal.zmExciseCharges true ZmGlobal.Y2026.accises26D (b6g "{\"id\":\"z\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"sub\":\"cartridges\",\"amount\":150800}]}")).map (·.due) == [30000]
end B6Excise
-- B6 statute tests: end
