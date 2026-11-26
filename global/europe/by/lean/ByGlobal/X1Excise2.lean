import TaxKernel.Global2

/-!
# BY 2: Акцизы (Налоговый кодекс ст. 155, приложение 1) (5121), generated (2026-11-23)

Kind `per_unit`, input `basket`. (2026-11-23): Law 127-Z of 30.12.2025 art. 2 item 178, 2026 table and the 2025-06-14 copy.
2025: Law 127-Z of 30.12.2025, art. 2 item 178 restates Prilozhenie 1 (rates) of the Tax Code from 1.1.2026: spirits +7 %, wine and beer +7-8 %, cigarettes group I 119.59 -> 133.94 per 1000 (group threshold retail price 265 -> 315), heated tobacco 370.01 -> 381.11 per kg, fuels +3 % (petrol 4079.56 -> 4201.95 per tonne); new items: energy drinks 0.50 per litre (item 9, not in force in the 2025 text), electronic smoking devices and tobacco-consumption systems 3.24 per piece. The 2025 rates are from the 2025-06-14 copy of the Code (Prilozhenie 1 then in force). 2026 table read from the saved current text and from the PDF of Law 127-Z.
2026: Law 127-Z of 30.12.2025, art. 2 item 178 restates Prilozhenie 1 (rates) of the Tax Code from 1.1.2026: spirits +7 %, wine and beer +7-8 %, cigarettes group I 119.59 -> 133.94 per 1000 (group threshold retail price 265 -> 315), heated tobacco 370.01 -> 381.11 per kg, fuels +3 % (petrol 4079.56 -> 4201.95 per tonne); new items: energy drinks 0.50 per litre (item 9, not in force in the 2025 text), electronic smoking devices and tobacco-consumption systems 3.24 per piece. The 2025 rates are from the 2025-06-14 copy of the Code (Prilozhenie 1 then in force). 2026 table read from the saved current text and from the PDF of Law 127-Z.
Parameters:
* alcoholic products 7% abv and more 2 (BYN per litre of 100% alcohol): 24.55 (2025) -> 26.27 (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)
* spirit-containing products 7% and over 8.1 (BYN per litre of 100% alcohol): 32.49 (2025) -> 34.76 (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)
* low-alcohol natural drinks 1.2-7% abv 6.1 (BYN per litre of 100% alcohol): 18.56 (2025) -> 19.86 (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)
* other low-alcohol drinks 6.2 (BYN per litre of 100% alcohol): 32.49 (2025) -> 34.76 (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)
* fortified branded fruit wines 3 (BYN per litre of finished product): 18.09 (2025) -> 19.36 (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)
* natural fruit wines under 13% and fruit ciders 4.1 (BYN per litre): 0.24 (2025) -> 0.26 (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)
* natural fruit wines 13% and over 4.2 (BYN per litre): 1.62 (2025) -> 1.73 (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)
* natural grape wines incl. sparkling 5 (BYN per litre): 1.42 (2025) -> 1.52 (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)
* ciders other than fruit ciders 6.3 (BYN per litre): 0.77 (2025) -> 0.82 (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)
* beer 0.5-7% abv 7.2 (BYN per litre): 0.50 (2025) -> 0.54 (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)
* beer 7% abv and over 7.3 (BYN per litre): 1.06 (2025) -> 1.13 (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)
* beer cocktails and beer-based drinks 7.4 (BYN per litre): 0.50 (2025) -> 0.54 (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)
* non-alcoholic energy drinks 9 (new; 2025 text: not in force) (BYN per litre): None (2025) -> 0.50 (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)
* pipe, smoking, snuff tobacco 10.1.1 (BYN per kg): 194.29 (2025) -> 207.89 (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)
* hookah tobacco 10.1.2 (BYN per kg): 194.29 (2025) -> 207.89 (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)
* heated tobacco 10.2 (BYN per kg): 370.01 (2025) -> 381.11 (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)
* cigars 10.3 (BYN per piece): 13.13 (2025) -> 14.05 (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)
* cigarillos 10.4 (BYN per 1000 pieces): 187.15 (2025) -> 200.25 (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)
* filter cigarettes group I (retail price below 265 in 2025 / 315 in 2026) 10.5.1 (BYN per 1000 sticks): 119.59 (2025) -> None (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)
* filter cigarettes group I (retail price below 265 in 2025 / 315 in 2026) 10.5.1 (BYN per 1000 sticks): None (2025) -> 133.94 (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)
* filter cigarettes group II (retail price from 265 / 315) 10.5.2 (BYN per 1000 sticks): 163.64 (2025) -> None (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)
* filter cigarettes group II (retail price from 265 / 315) 10.5.2 (BYN per 1000 sticks): None (2025) -> 175.09 (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)
* cigarettes without filter, papirosy 10.6 (BYN per 1000 sticks): 119.59 (2025) -> 133.94 (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)
* e-cigarette liquid 11 (BYN per ml): 0.85 (2025) -> 1.02 (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)
* non-tobacco nicotine products 12 (BYN per kg): 102.51 (2025) -> 123.01 (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)
* non-tobacco nicotine hookah mixes 13 (BYN per kg): 10.50 (2025) -> 11.24 (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)
* electronic smoking devices 14 (new item 2026) (BYN per device (plus 1.02 per ml of liquid)): None (2025) -> 3.24 (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)
* tobacco-consumption systems 15 (new item 2026) (BYN per device): None (2025) -> 3.24 (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)
* petrol not class 5, 16.1 (BYN per tonne): 4079.56 (2025) -> 4201.95 (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)
* petrol class 5, 16.2 (BYN per tonne): 2532.04 (2025) -> 2608.00 (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)
* diesel not class 5, 17.1 (BYN per tonne): 1976.26 (2025) -> 2035.55 (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)
* diesel class 5, 17.2 (BYN per tonne): 1563.12 (2025) -> 1610.01 (2026, from 2026-01-01); Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace ByGlobal.X1Excise2
open TaxKernel TaxKernel.Global

def name : String := "5121 Акцизы (Налоговый кодекс ст. 155, приложение 1) (X1)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def rules25 : List ExciseRule :=
  [{ good := .spirits, name := "Акциз: алкогольная продукция 7 % и более (п. 2)", perUnitNum := 491, perUnitDen := 20, minAbvBp := 699, maxAbvBp := 100000, onPureAlcohol := true, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per litre of 100% alcohol)" },
   { good := .spirits, name := "Акциз: спиртосодержащая продукция 7 % и более (п. 8.1)", sub := "spiritContaining", perUnitNum := 3249, perUnitDen := 100, minAbvBp := 699, maxAbvBp := 100000, onPureAlcohol := true, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per litre of 100% alcohol)" },
   { good := .spirits, name := "Акциз: слабоалкогольные натуральные напитки (п. 6.1)", sub := "lowAlcoholNatural", perUnitNum := 464, perUnitDen := 25, minAbvBp := 119, maxAbvBp := 699, onPureAlcohol := true, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per litre of 100% alcohol)" },
   { good := .spirits, name := "Акциз: прочие слабоалкогольные напитки (п. 6.2)", perUnitNum := 3249, perUnitDen := 100, minAbvBp := 119, maxAbvBp := 699, onPureAlcohol := true, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per litre of 100% alcohol)" },
   { good := .wine, name := "Акциз: крепленые плодовые вина (п. 3)", sub := "fortifiedFruitWine", perUnitNum := 1809, perUnitDen := 100, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per litre of finished product)" },
   { good := .wine, name := "Акциз: плодовые вина менее 13 % и сидры плодовые (п. 4.1)", sub := "fruitWine", perUnitNum := 6, perUnitDen := 25, minAbvBp := -1, maxAbvBp := 1299, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per litre)" },
   { good := .wine, name := "Акциз: плодовые вина 13 % и более (п. 4.2)", sub := "fruitWine", perUnitNum := 81, perUnitDen := 50, minAbvBp := 1299, maxAbvBp := 100000, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per litre)" },
   { good := .wine, name := "Акциз: виноградные вина, в том числе игристые (п. 5)", perUnitNum := 71, perUnitDen := 50, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per litre)" },
   { good := .wine, name := "Акциз: сидры, кроме плодовых (п. 6.3)", sub := "cider", perUnitNum := 77, perUnitDen := 100, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per litre)" },
   { good := .beer, name := "Акциз: пиво 0,5-7 % (п. 7.2)", perUnitNum := 1, perUnitDen := 2, minAbvBp := 49, maxAbvBp := 699, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per litre)" },
   { good := .beer, name := "Акциз: пиво 7 % и более (п. 7.3)", perUnitNum := 53, perUnitDen := 50, minAbvBp := 699, maxAbvBp := 100000, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per litre)" },
   { good := .beer, name := "Акциз: пивные коктейли и напитки на основе пива (п. 7.4)", sub := "beerCocktail", perUnitNum := 1, perUnitDen := 2, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per litre)" },
   { good := .tobaccoOther, name := "Акциз: табак трубочный, курительный, нюхательный (п. 10.1.1)", perKgNum := 19429, perKgDen := 100, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per kg)" },
   { good := .tobaccoOther, name := "Акциз: табак для кальяна (п. 10.1.2)", sub := "hookah", perKgNum := 19429, perKgDen := 100, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per kg)" },
   { good := .tobaccoOther, name := "Акциз: табак для нагреваемых изделий (п. 10.2)", sub := "heated", perKgNum := 37001, perKgDen := 100, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per kg)" },
   { good := .tobaccoOther, name := "Акциз: сигары (п. 10.3)", sub := "cigar", perUnitNum := 1313, perUnitDen := 100, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per piece)" },
   { good := .tobaccoOther, name := "Акциз: сигариллы (п. 10.4)", sub := "cigarillo", perUnitNum := 3743, perUnitDen := 20000, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per 1000 pieces)" },
   { good := .cigarettes, name := "Акциз: сигареты с фильтром, группа I (п. 10.5.1)", perUnitNum := 11959, perUnitDen := 100000, minUnitPrice := -1, maxUnitPrice := 26499, priceQty := 1000000, priceDen := 100, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per 1000 sticks)" },
   { good := .cigarettes, name := "Акциз: сигареты с фильтром, группа II (п. 10.5.2)", perUnitNum := 4091, perUnitDen := 25000, minUnitPrice := 26499, maxUnitPrice := -1, priceQty := 1000000, priceDen := 100, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per 1000 sticks)" },
   { good := .cigarettes, name := "Акциз: сигареты без фильтра, папиросы (п. 10.6)", sub := "unfiltered", perUnitNum := 11959, perUnitDen := 100000, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per 1000 sticks)" },
   { good := .tobaccoOther, name := "Акциз: жидкость для электронных систем курения (п. 11)", sub := "eLiquid", perUnitNum := 850, perUnitDen := 1, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per ml)" },
   { good := .tobaccoOther, name := "Акциз: никотинсодержащая продукция (п. 12)", sub := "nicotineProduct", perKgNum := 10251, perKgDen := 100, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per kg)" },
   { good := .tobaccoOther, name := "Акциз: никотинсодержащие смеси для кальяна (п. 13)", sub := "nicotineHookah", perKgNum := 21, perKgDen := 2, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per kg)" },
   { good := .petrol, name := "Акциз: бензин, кроме класса 5 (п. 16.1)", perKgNum := 101989, perKgDen := 25000, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per tonne)" },
   { good := .petrol, name := "Акциз: бензин класса 5 (п. 16.2)", sub := "class5", perKgNum := 63301, perKgDen := 25000, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per tonne)" },
   { good := .diesel, name := "Акциз: дизельное топливо, кроме класса 5 (п. 17.1)", perKgNum := 98813, perKgDen := 50000, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per tonne)" },
   { good := .diesel, name := "Акциз: дизельное топливо класса 5 (п. 17.2)", sub := "class5", perKgNum := 19539, perKgDen := 12500, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per tonne)" }]

def rules26 : List ExciseRule :=
  [{ good := .spirits, name := "Акциз: алкогольная продукция 7 % и более (п. 2)", perUnitNum := 2627, perUnitDen := 100, minAbvBp := 699, maxAbvBp := 100000, onPureAlcohol := true, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per litre of 100% alcohol)" },
   { good := .spirits, name := "Акциз: спиртосодержащая продукция 7 % и более (п. 8.1)", sub := "spiritContaining", perUnitNum := 869, perUnitDen := 25, minAbvBp := 699, maxAbvBp := 100000, onPureAlcohol := true, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per litre of 100% alcohol)" },
   { good := .spirits, name := "Акциз: слабоалкогольные натуральные напитки (п. 6.1)", sub := "lowAlcoholNatural", perUnitNum := 993, perUnitDen := 50, minAbvBp := 119, maxAbvBp := 699, onPureAlcohol := true, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per litre of 100% alcohol)" },
   { good := .spirits, name := "Акциз: прочие слабоалкогольные напитки (п. 6.2)", perUnitNum := 869, perUnitDen := 25, minAbvBp := 119, maxAbvBp := 699, onPureAlcohol := true, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per litre of 100% alcohol)" },
   { good := .wine, name := "Акциз: крепленые плодовые вина (п. 3)", sub := "fortifiedFruitWine", perUnitNum := 484, perUnitDen := 25, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per litre of finished product)" },
   { good := .wine, name := "Акциз: плодовые вина менее 13 % и сидры плодовые (п. 4.1)", sub := "fruitWine", perUnitNum := 13, perUnitDen := 50, minAbvBp := -1, maxAbvBp := 1299, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per litre)" },
   { good := .wine, name := "Акциз: плодовые вина 13 % и более (п. 4.2)", sub := "fruitWine", perUnitNum := 173, perUnitDen := 100, minAbvBp := 1299, maxAbvBp := 100000, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per litre)" },
   { good := .wine, name := "Акциз: виноградные вина, в том числе игристые (п. 5)", perUnitNum := 38, perUnitDen := 25, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per litre)" },
   { good := .wine, name := "Акциз: сидры, кроме плодовых (п. 6.3)", sub := "cider", perUnitNum := 41, perUnitDen := 50, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per litre)" },
   { good := .beer, name := "Акциз: пиво 0,5-7 % (п. 7.2)", perUnitNum := 27, perUnitDen := 50, minAbvBp := 49, maxAbvBp := 699, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per litre)" },
   { good := .beer, name := "Акциз: пиво 7 % и более (п. 7.3)", perUnitNum := 113, perUnitDen := 100, minAbvBp := 699, maxAbvBp := 100000, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per litre)" },
   { good := .beer, name := "Акциз: пивные коктейли и напитки на основе пива (п. 7.4)", sub := "beerCocktail", perUnitNum := 27, perUnitDen := 50, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per litre)" },
   { good := .nonAlcoholic, name := "Акциз: безалкогольные энергетические напитки (п. 9)", sub := "energyDrinks", perUnitNum := 1, perUnitDen := 2, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per litre)" },
   { good := .tobaccoOther, name := "Акциз: табак трубочный, курительный, нюхательный (п. 10.1.1)", perKgNum := 20789, perKgDen := 100, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per kg)" },
   { good := .tobaccoOther, name := "Акциз: табак для кальяна (п. 10.1.2)", sub := "hookah", perKgNum := 20789, perKgDen := 100, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per kg)" },
   { good := .tobaccoOther, name := "Акциз: табак для нагреваемых изделий (п. 10.2)", sub := "heated", perKgNum := 38111, perKgDen := 100, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per kg)" },
   { good := .tobaccoOther, name := "Акциз: сигары (п. 10.3)", sub := "cigar", perUnitNum := 281, perUnitDen := 20, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per piece)" },
   { good := .tobaccoOther, name := "Акциз: сигариллы (п. 10.4)", sub := "cigarillo", perUnitNum := 801, perUnitDen := 4000, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per 1000 pieces)" },
   { good := .cigarettes, name := "Акциз: сигареты с фильтром, группа I (п. 10.5.1)", perUnitNum := 6697, perUnitDen := 50000, minUnitPrice := -1, maxUnitPrice := 31499, priceQty := 1000000, priceDen := 100, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per 1000 sticks)" },
   { good := .cigarettes, name := "Акциз: сигареты с фильтром, группа II (п. 10.5.2)", perUnitNum := 17509, perUnitDen := 100000, minUnitPrice := 31499, maxUnitPrice := -1, priceQty := 1000000, priceDen := 100, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per 1000 sticks)" },
   { good := .cigarettes, name := "Акциз: сигареты без фильтра, папиросы (п. 10.6)", sub := "unfiltered", perUnitNum := 6697, perUnitDen := 50000, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per 1000 sticks)" },
   { good := .tobaccoOther, name := "Акциз: жидкость для электронных систем курения (п. 11)", sub := "eLiquid", perUnitNum := 1020, perUnitDen := 1, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per ml)" },
   { good := .tobaccoOther, name := "Акциз: никотинсодержащая продукция (п. 12)", sub := "nicotineProduct", perKgNum := 12301, perKgDen := 100, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per kg)" },
   { good := .tobaccoOther, name := "Акциз: никотинсодержащие смеси для кальяна (п. 13)", sub := "nicotineHookah", perKgNum := 281, perKgDen := 25, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per kg)" },
   { good := .tobaccoOther, name := "Акциз: электронные устройства для курения (п. 14)", sub := "eDevice", perUnitNum := 81, perUnitDen := 25, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (plus 1.02 per ml of liquid)" },
   { good := .tobaccoOther, name := "Акциз: системы для потребления табака (п. 15)", sub := "tobaccoSystem", perUnitNum := 81, perUnitDen := 25, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per device)" },
   { good := .petrol, name := "Акциз: бензин, кроме класса 5 (п. 16.1)", perKgNum := 84039, perKgDen := 20000, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per tonne)" },
   { good := .petrol, name := "Акциз: бензин класса 5 (п. 16.2)", sub := "class5", perKgNum := 326, perKgDen := 125, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per tonne)" },
   { good := .diesel, name := "Акциз: дизельное топливо, кроме класса 5 (п. 17.1)", perKgNum := 40711, perKgDen := 20000, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per tonne)" },
   { good := .diesel, name := "Акциз: дизельное топливо класса 5 (п. 17.2)", sub := "class5", perKgNum := 161001, perKgDen := 100000, statute := "Налоговый кодекс, Tax Code art. 155, Prilozhenie 1 (restated by Law 127-Z of 30.12.2025, art. 2 item 178) (BYN per tonne)" }]

/-- A line with neither an amount nor a quantity buys nothing. -/
def empty (s : Spend) : Bool := decide (s.amount ≤ 0) && decide (s.quantity ≤ 0)

/-- The input a rule reads that the line does not give (`none`: computed). -/
def lacks (e : ExciseRule) (s : Spend) (x : SpendX) : Option String :=
  if (e.perUnitNum != 0 || e.minNum != 0 || (e.perKgNum != 0 && e.mgPerUnit != 0)) && decide (s.quantity ≤ 0) then some "quantity"
  else if e.onPureAlcohol && decide (s.abvBp ≤ 0) then some "abvBp"
  else if e.perKgNum != 0 && e.mgPerUnit == 0 && decide (x.massG < 0) then some "massG"
  else none

/-- Sub-categories with rules of their own: a rule without a sub does not take their lines. -/
def excl : List (Good × String) := [(.spirits, "spiritContaining"), (.spirits, "lowAlcoholNatural"), (.wine, "fortifiedFruitWine"), (.wine, "fruitWine"), (.wine, "cider"), (.beer, "beerCocktail"), (.nonAlcoholic, "energyDrinks"), (.tobaccoOther, "hookah"), (.tobaccoOther, "heated"), (.tobaccoOther, "cigar"), (.tobaccoOther, "cigarillo"), (.tobaccoOther, "eLiquid"), (.tobaccoOther, "nicotineProduct"), (.tobaccoOther, "nicotineHookah"), (.tobaccoOther, "eDevice"), (.tobaccoOther, "tobaccoSystem"), (.cigarettes, "unfiltered"), (.petrol, "class5"), (.diesel, "class5")]

def sel (rules : List ExciseRule) (g : CanonGlobal) (s : Spend) (x : SpendX) : List ExciseRule :=
  (rules.filter fun e => e.appliesTo g.year s x && !empty s && (e.sub != "" || !(excl.contains (s.good, x.sub))))

/-- A line of such a sub-category that no rule takes (its strength is not in the table): listed, never charged. -/
def unmatched (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  (consumptionX g).zipIdx.filterMap fun ((s, x), i) =>
    if excl.contains (s.good, x.sub) && !empty s && (sel rules g s x).isEmpty then
      some ("5121 Акцизы (Налоговый кодекс ст. 155, приложение 1): not computed: " ++ "\"consumption\"[" ++ toString i ++ "] (" ++ x.sub ++ ", " ++ toString s.abvBp ++ " bp vol): strength not in the table")
    else none

def charges (rules : List ExciseRule) (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s, x) =>
    ((sel rules g s x).filter fun e => (lacks e s x).isNone).map (·.toCharge g.year s x)

def lacking (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  ((consumptionX g).zipIdx.flatMap fun ((s, x), i) =>
    (sel rules g s x).filterMap fun e =>
      (lacks e s x).map fun k => "5121 " ++ e.name ++ ": not computed: input absent (\"consumption\"[" ++ toString i ++ "].\"" ++ k ++ "\")").eraseDups

def notesOf25 (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  lacking rules g ++ unmatched rules g

def notesOf26 (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  lacking rules g ++ unmatched rules g

/-- Official Pravo Tax Code held on 2025-06-14, arts148,151.1.5,152,155,156,
Annex1 items7.1,10.5.1-2. https://pravo.by/document/?guid=3871&p0=Hk0900071
The qualified price group is the declared statutory maximum-price group, not cash paid.
documentedExport declares actual export and all article152 evidence, with the
article151.1.5 non-EAEU barter exclusion already resolved. Documentary deadlines
and later corrections are not calculated. This supplement uses the known May-June window. -/
def qualifiedCharges25 (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s,x) =>
    let day := (x.date.drop 8).toString.toNat?.getD 0
    let dated := g.year == 2025 && x.date.length == 10 && day > 0 &&
      ((x.date.startsWith "2025-05-" && day <= 31) ||
       (x.date.startsWith "2025-06-" && day <= 30))
    let base := ((sel rules25 g s x).filter fun e => (lacks e s x).isNone).map (·.toCharge g.year s x)
    if !dated || s.quantity <= 0 then base else
    if x.sub == "documentedExport" &&
        (s.good == .beer || s.good == .wine || s.good == .spirits || s.good == .cigarettes) then
      [charge .excise "Excise: documented export" s.quantity id (fun _ => 0)
        (event := "documented export") (bearer := .consumer)
        (statute := "TaxCode151.1.5,152: actual export with complete required evidence; no non-EAEU barter exclusion")]
    else if s.good == .beer && s.abvBp > 0 && s.abvBp <= 50 && x.sub == "" then
      [charge .excise "Excise: beer at most 0.5 percent" s.quantity id (fun _ => 0)
        (event := "release for consumption") (bearer := .consumer)
        (statute := "TaxCode155 Annex1 item7.1: beer through0.5percent zero")]
    else if s.good == .cigarettes &&
        (x.sub == "filterPriceGroupI" || x.sub == "filterPriceGroupII") then
      let n : Int := if x.sub == "filterPriceGroupI" then 11959 else 16364
      [charge .excise "Excise: declared filter-cigarette price group" s.quantity id
        (fun q => divR .down (q*n) 100000000)
        (event := "release for consumption") (bearer := .consumer)
        (statute := "TaxCode155/156 Annex1 items10.5.1-2:119.59/163.64BYNper1000; group established from declared maximum price")]
    else base

def family25 : Family := { name := name, covers := [.excise], run := fun _ g _ => qualifiedCharges25 g }
def family26 : Family := { name := name, covers := [.excise], run := fun _ g _ => charges rules26 g }
def notes25 (g : CanonGlobal) : List String := notesOf25 rules25 g
def notes26 (g : CanonGlobal) : List String := notesOf26 rules26 g

#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":799}]}") == [1961]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"spiritContaining\",\"abvBp\":799}]}") == [2595]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"lowAlcoholNatural\",\"abvBp\":699}]}") == [1297]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":699}]}") == [2271]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"wine\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"fortifiedFruitWine\"}]}") == [18090]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"wine\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"fruitWine\",\"abvBp\":1299}]}") == [240]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"wine\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"fruitWine\",\"abvBp\":1399}]}") == [1620]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"wine\",\"amount\":1000000,\"quantity\":1000000}]}") == [1420]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"wine\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"cider\"}]}") == [770]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":699}]}") == [500]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":799}]}") == [1060]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"beerCocktail\"}]}") == [500]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"nonAlcoholic\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"energyDrinks\"}]}") == []
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000,\"massG\":10000}]}") == [1942]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"hookah\",\"massG\":10000}]}") == [1942]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"heated\",\"massG\":10000}]}") == [3700]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"cigar\"}]}") == [13130]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"cigarillo\"}]}") == [187]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":200,\"quantity\":1000000}]}") == [119]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":250,\"quantity\":1000000}]}") == [119]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":1000000,\"quantity\":1000000}]}") == [163]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"unfiltered\"}]}") == [119]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"eLiquid\"}]}") == [850000]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"nicotineProduct\",\"massG\":10000}]}") == [1025]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"nicotineHookah\",\"massG\":10000}]}") == [105]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"eDevice\"}]}") == []
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"tobaccoSystem\"}]}") == []
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":1000000,\"quantity\":1000000,\"massG\":10000}]}") == [40]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"class5\",\"massG\":10000}]}") == [25]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"diesel\",\"amount\":1000000,\"quantity\":1000000,\"massG\":10000}]}") == [19]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"diesel\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"class5\",\"massG\":10000}]}") == [15]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":0,\"abvBp\":799}]}") == []
#guard (notes25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":0,\"abvBp\":799}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":0,\"quantity\":0}]}") == []
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":799}]}") == [2098]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"spiritContaining\",\"abvBp\":799}]}") == [2777]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"lowAlcoholNatural\",\"abvBp\":699}]}") == [1388]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":699}]}") == [2429]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"wine\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"fortifiedFruitWine\"}]}") == [19360]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"wine\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"fruitWine\",\"abvBp\":1299}]}") == [260]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"wine\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"fruitWine\",\"abvBp\":1399}]}") == [1730]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"wine\",\"amount\":1000000,\"quantity\":1000000}]}") == [1520]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"wine\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"cider\"}]}") == [820]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":699}]}") == [540]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":799}]}") == [1130]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"beerCocktail\"}]}") == [540]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"nonAlcoholic\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"energyDrinks\"}]}") == [500]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000,\"massG\":10000}]}") == [2078]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"hookah\",\"massG\":10000}]}") == [2078]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"heated\",\"massG\":10000}]}") == [3811]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"cigar\"}]}") == [14050]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"cigarillo\"}]}") == [200]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":200,\"quantity\":1000000}]}") == [133]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":250,\"quantity\":1000000}]}") == [133]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":1000000,\"quantity\":1000000}]}") == [175]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"unfiltered\"}]}") == [133]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"eLiquid\"}]}") == [1020000]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"nicotineProduct\",\"massG\":10000}]}") == [1230]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"nicotineHookah\",\"massG\":10000}]}") == [112]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"eDevice\"}]}") == [3240]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"tobaccoSystem\"}]}") == [3240]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":1000000,\"quantity\":1000000,\"massG\":10000}]}") == [42]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"class5\",\"massG\":10000}]}") == [26]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"diesel\",\"amount\":1000000,\"quantity\":1000000,\"massG\":10000}]}") == [20]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"diesel\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"class5\",\"massG\":10000}]}") == [16]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":0,\"abvBp\":799}]}") == []
#guard (notes26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":0,\"abvBp\":799}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":0,\"quantity\":0}]}") == []
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []

end ByGlobal.X1Excise2
