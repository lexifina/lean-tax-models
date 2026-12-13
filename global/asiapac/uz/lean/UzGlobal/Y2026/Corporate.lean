import UzGlobal.Corporate

/-!
# Uzbekistan 2026: profit tax and tax on non-residents' income (1200)

Source: Tax Code of the Republic of Uzbekistan (ZRU-599), consolidated official Uzbek text (`https://lex.uz/docs/4674902`,
`UZ_80d1a2534cc18454.txt`) and LexUz Russian text (`https://lex.uz/ru/docs/4674893`, `lex_tc_ru_current.txt`) as amended
by Law O'RQ-1108 / ЗРУ-1108 of 25.12.2025, effective 1 January 2026:
* **art. 337 (1)** (as replaced by Law O'RQ-1108 of 25.12.2025, from 2026-01-01): row 8 (10 % reduced rate for e-commerce)
  repealed; e-commerce taxpayers fall under row 12 ("Qolgan soliq toʻlovchilar, bundan 1 — 11-bandlarda koʻrsatilganlar
  mustasno — 15" / "Остальные налогоплательщики, за исключением указанных в пунктах 1 — 11 — 15"). Row 1 banks 20 %,
  row 2 mobile communication / polyethylene granules 20 %, row 11 dividends 5 % unchanged.
* **art. 343**, **art. 345**, **art. 353**, **art. 382**: unchanged in 2026.
-/

namespace UzGlobal.Y2026.Corporate
open TaxKernel TaxKernel.Global

def rateOf26 (co : Company) : Int :=
  if co.flags.contains "bank" then 2000
  else if co.flags.contains "mobile" then 2000
  else 1500

def cit26 (co : Company) : CorpRegime :=
  { name := "Налог на прибыль",
    sched := Schedule.flat (rateOf26 co),
    participationBp := 10000,
    participationMinBp := 0 }

def citStatute26 : String := "Налоговый кодекс ст. 337 ч. 1 (в ред. ЗРУ-1108 от 25.12.2025, с 01.01.2026: банки 20 %, мобильная связь 20 %, остальные включая электронную торговлю 15 %); ст. 333; ст. 343"

def divStatute26 : String := "Налоговый кодекс ст. 337 ч. 1 п. 11 (в ред. ЗРУ-1108 от 25.12.2025: дивиденды 5 %), ст. 343 ч. 1-2, ст. 345 ч. 2"

def families26 : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       [(cit26 g.company).citCharge g.company citStatute26]
       ++ UzGlobal.Corporate.divCharges g.company divStatute26
       ++ UzGlobal.Corporate.wht.charges g.company }]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (cit26 { profit := 1000000, flags := ["ecommerce"] }).citTax { profit := 1000000, flags := ["ecommerce"] } == 150000
#guard (UzGlobal.Corporate.cit { profit := 1000000, flags := ["ecommerce"] }).citTax { profit := 1000000, flags := ["ecommerce"] } == 100000

/- Dividends received from a legal entity, Tax Code art. 343 part 1 (version ЎРҚ-1014, in force 1 Jan 2026;
law/uz_taxcode_lex_4674902_ru_20261211.txt): dividends paid to an Uzbek tax resident are taxed at source «ва бундай
даромадларни олувчи томонидан солиқ базасини аниқлашда чегириб ташланади» — deducted in full, no stake minimum.
Dividends received 1 234 567: deducted 100 % = 1 234 567. -/
-- provenance: statute (Tax Code art. 343 part 1, full deduction of dividends received)
#guard (cit26 {}).participationExempt { dividendsReceived := 1234567 } == 1234567

end UzGlobal.Y2026.Corporate
