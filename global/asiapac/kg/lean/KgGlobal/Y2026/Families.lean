import KgGlobal.Model

/-!
# Kyrgyzstan 2026: dividends of individuals (1100), excise on cigarettes (5121)

. Tax Code of 18 January 2022, kyrgyzstan-law consolidated edition 44293
(29.10.2025) and Law No. 262 of 31.12.2025 (in force 1.1.2026):
* **art. 191(6)(4-1)** (Law No. 243 of 29.10.2025, replacing (4)): dividends of domestic organisations are exempt for
  citizens of the Kyrgyz Republic whatever their residence and for resident non-citizens. A household line is taken as
  resident: its domestic dividends are a cited zero (10 % remains for non-resident non-citizens, not a household case).
* **art. 336(1) row 12 1)**: filter cigarettes 3 000 som per 1 000 for 2025, **3 250** for 1.1-31.12.2026 (3 500 from
  2027); vodka 300, wine 100, beer 30 som per litre unchanged.
-/

namespace KgGlobal.Y2026.Families
open TaxKernel TaxKernel.Global

def capital26 : Family :=
  { name := "1100 capital income (final/schedular)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.incomes.zipIdx.filter fun (i, _) => i.kind == .dividend && !i.foreign).map fun (i, k) =>
        charge .pit "Подоходный налог с дивидендов (освобождены)" i.amount pos (fun _ => 0) (event := s!"income {k + 1}") (level := .central)
          (statute := "Tax Code 2022 art. 191 ч. 7 п. 4-1 as replaced by Law No. 243 of 29.10.2025: dividends of domestic organisations exempt for KG citizens (any residence) and resident non-citizens")) }

def ev26 : String := "; 2026: unchanged (Tax Code art. 336(1), kyrgyzstan-law ed. 44293 and Law No. 262)"

def excise26 : Excise :=
  { KgGlobal.Consumption.excise with
    rates := KgGlobal.Consumption.excise.rates.map fun r => if r.good == .cigarettes then
      { r with perUnitNum := 3250, statute := "Tax Code 2022 art. 336(1) row 12 1) (1 000 штук: 3 250 сомов for 1.1-31.12.2026)" }
    else { r with statute := r.statute ++ ev26 } }

/-- the 2025 family `f` with its VAT and sales-tax charges kept (cited for 2026) and its excise charges replaced -/
def consumption26Of (f : Family) : Family :=
  { f with run := fun a g p =>
      ((f.run a g p).filter fun ch => !ch.tax.startsWith "Акциз").map (fun ch => { ch with statute := ch.statute ++ "; 2026: НК КР ст. 254 12 %, ст. 366(1), 368 unchanged (consolidated text of 2026-11-03, kyrgyzstan-law)" })
      ++ excise26.charges g.consumption }

-- 20 cigarettes: 65 som in 2026, 60 in 2025; a litre of beer 30 both years
#guard excise26.duty { good := .cigarettes, amount := 150, quantity := 20000 } == 65
#guard KgGlobal.Consumption.excise.duty { good := .cigarettes, amount := 150, quantity := 20000 } == 60
#guard excise26.duty { good := .beer, amount := 100, quantity := 1000 } == KgGlobal.Consumption.excise.duty { good := .beer, amount := 100, quantity := 1000 }
-- domestic dividends of 100 000: 0 in 2026 (exempt); 0 in the 2025 model too since the 2025 fix (art. 191 ч. 7 п. 4)
#guard (capital26.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .dividend, amount := 100000 }] } []).map (·.due) == [0]
#guard (KgGlobal.Capital.fam0.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .dividend, amount := 100000 }] } []).map (·.due) == [0]

end KgGlobal.Y2026.Families
