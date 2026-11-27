import AzTax.Basic

/-! # Azerbaijan 2026: income tax on wages in the non-oil private sector (Tax Code art. 101.1-1 as replaced in 2025)

Law 297-VIIQD of 9 December 2025 replaces Tax Code art. 101.1-1 (azerbaijan-law `code/46948/madde-101.md` at
885cfb86c102; research pit): for 2026 the monthly wage of an employee of a non-oil, non-state
employer is taxed "2500 manatadək | 3 faiz | 2500 manatdan 8000 manatadək | 75 manat + ... 10 faizi", and 625 manat +
14 % above 8 000 (2025: 0 % to 8 000, 14 % above). 2027 (5 %) and 2028+ (7 %) on the first 2 500 are out of the 2026
model. Table 1 (state and oil-gas sector, art. 101.1) and the other rates are not touched by the law. The employee social,
unemployment and medical insurance premiums were not re-read for 2026: the 2025 rates are kept and flagged. -/

namespace AzGlobal.Y2026.Pit
open TaxKernel

/-- art. 101.1-1.1 (2026): 3 % to 2 500, 10 % to 8 000, 14 % above. -/
def table2 : Schedule := Schedule.ofList [(0, 300), (2500, 1000), (8000, 1400)]
#guard table2.ticks 2500 = 75 * BP
#guard table2.ticks 8000 = 625 * BP

def monthTax (pub : Bool) (m : Int) : Int :=
  if pub then AzTax.r AzTax.table1 (m - AzTax.smallExempt m) else AzTax.r table2 (m - AzTax.smallExempt m)

/- 1 000 manat a month, private sector: 2026 24 after the 200 main-workplace exemption; 2025 0. 10 000 a month: 2026 625 + 280 = 905; 2025 280. -/
#guard monthTax false 1000 = 24 ∧ AzTax.monthTax false 1000 = 0
#guard monthTax false 10000 = 905 ∧ AzTax.monthTax false 10000 = 280
#guard monthTax false 8000 = 625 ∧ AzTax.monthTax false 8000 = 0
/- The state sector is unchanged. -/
#guard monthTax true 2501 = AzTax.monthTax true 2501

/-- Law 725-IQ art. 15-10.1.2-1 (Law 297-VIIQD, from 1.1.2026): non-oil private sector medical 2 % to 2 500 manat a month,
0,5 % above (the state and oil-gas sector keeps 15-10.1.2). -/
def medical26 : Schedule := Schedule.ofList [(0, 200), (2500, 50)]
def monthSoc26 (pub : Bool) (m : Int) : Int :=
  (if pub then AzTax.r AzTax.socPublic m else AzTax.r AzTax.socPrivate m) + AzTax.r AzTax.unemp m + AzTax.r (if pub then AzTax.medical else medical26) m
/-- Held official Tax Code art.124.1 (24 August 2026 edition, read 26 November):
10% applies to an individual's private dwelling let to a natural person, excluding
hotels and accommodation in hotel-type premises. The household declares
rentTenant="individual" and rentPropertyKind="privateDwelling" for this scope.
Other or missing facts retain the 2025 14% calculation with an explicit qualification. -/
def privateDwellingRent26 (c : Canon) : Bool :=
  (c.str? "rentTenant") == some "individual" && (c.str? "rentPropertyKind") == some "privateDwelling"

def rentRate26 (c : Canon) : Int :=
  if privateDwellingRent26 c then 1000 else AzTax.nonEntRate
-- 3 000 a month, non-oil private: medical 2026 50 + 2.5 = 52.5 -> 53 (2025 60); public sector unchanged
#guard monthSoc26 false 3000 + 7 = AzTax.monthSoc false 3000
#guard monthSoc26 false 2500 = AzTax.monthSoc false 2500
#guard monthSoc26 true 9000 = AzTax.monthSoc true 9000

def out26 (c : Canon) : Out :=
  let pub := (c.str? "sector") == some "public"
  let rows := c.adults.map fun a =>
    let wageTax := AzTax.annualWageTax pub table2 a.wages
    let soc := AzTax.annualEmployeeSocial pub (if pub then AzTax.medical else medical26) a.wages
    (wageTax + AzTax.pct AzTax.entRate (pos a.selfEmployment), soc)
  let earnTax := sumInts (rows.map (·.1))
  let soc := sumInts (rows.map (·.2))
  let divTax := AzTax.pct AzTax.divRate (pos c.dividends)
  let intTax := AzTax.pct AzTax.intRate (pos (c.interest - AzTax.depositExemptYear))
  let rentTax := AzTax.pct (rentRate26 c) (pos c.rentalIncome)
  let cgTax := AzTax.pct AzTax.nonEntRate (pos c.capitalGains)
  Out.make c "AZ" "AZN" (earnTax + divTax + intTax + rentTax + cgTax) (employeeSocial := soc)
    (detail := [Out.d "earningsTax" earnTax, Out.d "employeePremiums" soc, Out.d "dividendTax" divTax,
      Out.d "interestTax" intTax, Out.d "rentTax" rentTax, Out.d "capitalGainsTax" cgTax,
      Out.dStr "sector" (if pub then "public (state or oil-gas): TC 101.1 table 1, 250-IQ 14.3.2" else "private non-oil (default): TC 101.1-1 table 2 as replaced by Law 297-VIIQD (2026: 3/10/14 %), 250-IQ 14.4")])
    (unsupported := ["wages assumed paid evenly over 12 months at one main workplace (the tables are monthly; 101.1-2 taxes each workplace separately)",
       "self-employed: 20 % on the given profit (101.3); exemptions 102.1.30 and the social premium on entrepreneurs (250-IQ 14.5.1, a share of the minimum wage, not read) not modelled",
       "interest assumed manat deposits at one bank (102.1.22-3: 2 400 a year exempt); 18-month deposits (102.1.22-4) not modelled",
       "capital gains taxed as non-entrepreneurial income at 14 % (101.2); 102.1.27 (50 % of gains on shares held 3+ years) not modelled",
       "pensions assumed state pensions: exempt (102.1.4)",
       "2026: employee social (250-IQ 14.4 employee column, unchanged) and unemployment premiums at the 2025 rates; medical 2 % to 2 500 a month in the non-oil private sector (725-IQ 15-10.1.2-1); held official art.124.1 rent10% only with household rentTenant=individual and rentPropertyKind=privateDwelling (natural-person landlord and tenant, excluding hotel/hotel-type accommodation); other or missing facts use14% carried forward, 2026 unverified for scope/market valuation; 297-VIIQD commencement retained from existing2026 key, primary commencement instrument unread"])

def k26 : Country :=
  { AzTax.country with
    name := "Azerbaijan 2026 (income tax + employee premiums)", year := "2026", compute := out26
    computeWith := fun _ c => out26 c }

def evidence : String :=
  "employee medical 2 % band to 2 500 a month in the non-oil private sector (Law 725-IQ art. 15-10.1.2-1) and residential letting to individuals 10 % (art. 124.1), both from Law 297-VIIQD (A). Tax Code art. 101.1-1 as replaced by Law 297-VIIQD (9.12.2025), azerbaijan-law code/46948/madde-101.md @ 885cfb86c102: 2026 private non-oil wages 3 % to AZN 2 500 a month, 75 + 10 % to 8 000, 625 + 14 % above; employee premiums (social, unemployment, medical) not re-read for 2026 (2025 rates kept)"

/- 12 000 a year in the private sector: 2026 tax 12 x 24 = 288 after the main-workplace exemption (2025: 0); premiums unchanged 12 x 111. -/
def h1 : Canon := { id := "z", adults := [{ wages := 12000 }] }
/-: 36 000 a year (3 000 a month): premiums 12 x 7.5 lower in 2026 (annual whole-AZN output); rent 10 000: 1 000 in 2026, 1 400 in 2025 -/
def h2 : Canon := { id := "z", adults := [{ wages := 36000 }] }
#guard (k26.computeWith [] h2).employeeSocial + 90 = (AzTax.country.computeWith [] h2).employeeSocial
def h3 : Canon :=
  { id := "z"
    adults := [{ wages := 0 }]
    rentalIncome := 10000
    raw := Lean.Json.mkObj [("rentTenant", Lean.Json.str "individual"), ("rentPropertyKind", Lean.Json.str "privateDwelling")] }
#guard (k26.computeWith [] h3).incomeTax = 1000 ∧ (AzTax.country.computeWith [] h3).incomeTax = 1400
#guard (k26.computeWith [] h1).incomeTax = 288 ∧ (AzTax.country.computeWith [] h1).incomeTax = 0
#guard (k26.computeWith [] h1).employeeSocial = 12 * 111

end AzGlobal.Y2026.Pit
