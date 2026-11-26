import PgGlobal.Model

/-!
# Papua New Guinea 2026: company income tax and the non-resident tax (1200)

PwC Worldwide Tax Summaries PNG (reviewed 23.9.2026, after the Income Tax Act 2025 took effect on 1.1.2026) and the 2026
National Budget Vol. 1 ch. 5 (the complete list of 2026 revenue measures):
* resident companies and PEs: 30 % under ITA 2025, as in 2025 (entry 2);
* ITA 2025 s. 14 non-resident tax (final, Schedule 1 Part 1) replaces the separate withholding taxes (entry 3):
  dividends 15 % (2025: 17 %), interest 15 %, royalties 10 % (30 % to associates), technical fees (administrative,
  management, technical, professional, consultancy) 15 % (management fees 2025: 17 %).
Not modelled (listed): royalties to associates (30 %), the new kinds (insurance premiums 3 %, entertainment fees 10 %,
annuities and natural resource amounts 15 %), the 15 % branch profits tax on PEs' notional remittances, non-resident
company and resource project rates.
-/

namespace PgGlobal.Y2026.Corporate
open TaxKernel TaxKernel.Global PgGlobal.Corporate

def ev : String := "PwC WTS PNG reviewed 23.9.2026; 2026 National Budget Vol. 1 ch. 5 (B)"

def cit26 : CorpRegime := { cit with sched := Schedule.flat 3000 }

def citStatute26 : String := "Income Tax Act 2025 (from 1.1.2026): resident companies and PEs 30 % (" ++ ev ++ ")"

def wht26 : Wht :=
  { name := "Withholding tax on payments to non-residents", rules := [
      { kind := .dividend, rateBp := 1500, statute := "Income Tax Act 2025 s. 14, Schedule 1 Part 1: non-resident tax on dividends 15 % (" ++ ev ++ ")" },
      { kind := .interest, rateBp := 1500, statute := "Income Tax Act 2025 s. 14, Schedule 1 Part 1: interest 15 % (" ++ ev ++ ")" },
      { kind := .royalty, rateBp := 1000, statute := "Income Tax Act 2025 s. 14, Schedule 1 Part 1: royalties 10 % (30 % to associates, not distinguished) (" ++ ev ++ ")" },
      { kind := .services, rateBp := 1500, statute := "Income Tax Act 2025 s. 14, Schedule 1 Part 1: technical fees (administrative, management, technical, professional, consultancy) 15 % (" ++ ev ++ ")" }] }

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       [cit26.citCharge g.company citStatute26]
       ++ wht26.charges g.company }]

def unsupported26 (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["ITA 2025: royalties to associates (30 %), insurance premiums (3 %), entertainment fees (10 %), annuities and natural resource amounts (15 %) paid to non-residents, the 15 % branch profits tax on PE remittances, non-resident company and resource project rates not modelled"]

#guard cit26.citTax { profit := 1000000 } == 300000
#guard cit.citTax { profit := 1000000 } == 300000
-- dividends and technical fees 15 % in 2026 (2025: 17 %); interest and royalties unchanged
#guard wht26.amount { kind := .dividend, amount := 1000 } == 150
#guard wht.amount { kind := .dividend, amount := 1000 } == 170
#guard wht26.amount { kind := .services, amount := 1000 } == 150
#guard wht.amount { kind := .services, amount := 1000 } == 170
#guard wht26.amount { kind := .interest, amount := 1000 } == 150
#guard wht26.amount { kind := .royalty, amount := 1000 } == 100
#guard families.length == 1

end PgGlobal.Y2026.Corporate
