import MeTax.Params
import TaxKernel.Keys

/-!
# Montenegro 2025: monthly personal-income tax on gross pay, municipal surtax, employee contributions

Pay is taxed month by month on the gross amount (član 10, 15); 12 equal months; tax rounded half-up to the cent
(reading). The municipal surtax (prirez) is 13 % of the tax (Žabljak). Employee contributions: pension 10 % and
unemployment 0,5 % of gross pay; the minimum monthly base (lowest wage of the general collective agreement) and the
highest annual pension base (član 14) were not reached and are not applied.
Other incomes (član 12 stav 2 tač. 3-8: interest, dividends, capital gains, rent) at 15 % (rent: gross; the statutory
expense rules for rent not read, listed). Self-employment: the annual self-employment tariff on the amount given.
-/

namespace MeTax
open TaxKernel

def months : List Int := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
def monthOf (annual : Int) (m : Int) : Int := annual * m / 12 - annual * (m - 1) / 12

def taxMonthC (gC : Int) : Int := divR .halfUp (monthlySchedule.ticks (pos gC)) BP
def wageTaxC (w : Int) : Int := if w ≤ 0 then 0 else sumInts (months.map fun m => taxMonthC (monthOf (w * 100) m))
def contribC (w : Int) : Int :=
  if w ≤ 0 then 0 else
  sumInts (months.map fun m =>
    let g := monthOf (w * 100) m
    divR .halfUp (g * pensionEmployee) BP + divR .halfUp (g * unemploymentEmployee) BP)

def toEur (c : Int) : Int := divR .halfUp c 100

def out (c : HouseholdLine) : Out :=
  let ws := c.adults.map (·.wages)
  let wageT := sumInts (ws.map wageTaxC)
  -- 2 Dec 2026 (X-9d307d08, X-c3fe9194; key adults[].meSelfEmploymentClass): Zakon o porezu na dohodak
  -- fizičkih lica čl. 16 st. 4, čl. 48a st. 1: income from services done occasionally (not a registered trade) is
  -- taxed "po stopi od 15% na poresku osnovicu koja predstavlja razliku između ostvarenih prihoda i rashoda"; the
  -- class "occasional" states it; absent, the annual tariff of the registered trade applies as before.
  let rawAdults := ((c.raw.getObjVal? TaxKernel.K.«adults».name).bind Lean.Json.getArr?).toOption.getD #[]
  let occasional (i : Nat) : Bool :=
    ((rawAdults.toList.getD i Lean.Json.null).getObjValAs? String "meSelfEmploymentClass").toOption == some "occasional"
  -- 2 Dec 2026: Zakon o izmjenama i dopunama Zakona o porezu na dohodak fizičkih lica (Sl. list CG 160/2025, applied
  -- from 1 Jan 2026) čl. 10 st. 1 tač. 3: the tax «iznosi 15% od poreske osnovice za prihode iz člana 12 stav 2 tačka 2
  -- al. 2 i 3», that is «dopunske preduzetničke djelatnosti» and «povremene samostalne djelatnosti»; čl. 16 st. 4: the
  -- supplementary kind is «prihod koji preduzetnik ostvari od privredne djelatnosti kao dopunske». The class
  -- "supplementary" states it (2026 on); absent, the annual tariff of the primary trade applies as before.
  let year2026 := ((c.raw.getObjValAs? Nat "year").toOption.getD 0) ≥ 2026
  let supplementary (i : Nat) : Bool := year2026 &&
    ((rawAdults.toList.getD i Lean.Json.null).getObjValAs? String "meSelfEmploymentClass").toOption == some "supplementary"
  let selfT := sumInts ((c.adults.zip (List.range c.adults.length)).map fun (a, i) =>
    if occasional i || supplementary i then pos a.selfEmployment * 15 else divR .halfUp (annualSelfSchedule.ticks (pos a.selfEmployment * 100)) BP)
  -- 2 Dec 2026: Zakon o porezu na dohodak fizičkih lica čl. 35 st. 2 (Sl. list CG
  -- 86/2009 čl. 9: "riječ "40%" zamjenjuje se riječju "30%""): "Ukoliko se rashodi ... ne dokumentuju, priznaju se
  -- standardni rashodi u visini 30% ostvarenih prihoda od imovine": rent is taxed on 70 % of the gross (no documented
  -- expenses are in the inputs; tourist letting is not distinguished).
  let otherT := divR .halfUp (((pos c.interest + pos c.dividends + pos c.capitalGains) * 100 + pos c.rentalIncome * 70) * otherRate) BP
  let taxC := wageT + selfT + otherT
  let surC := divR .halfUp (taxC * surtaxRate) BP
  let unsup :=
    ["contributions: the minimum monthly base and the highest annual pension base (Zakon o doprinosima čl. 9, 14) were not reached; not applied"] ++
    (if c.rentalIncome != 0 then ["rentalIncome: taxed at 15 % of the gross rent; the expense rules for rent income were not read"] else []) ++
    (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: annual tariff of član 10 (1) 2 on the amount given as taxable income; contributions of the self-employed not modelled"] else []) ++
    (if c.adults.any (·.pension != 0) then ["pension: treatment of pensions not modelled"] else []) ++
    (if c.interest != 0 then ["interest: taxed at 15 %; interest on government securities is not capital income from 2025-11-19 (133/2025) and is not distinguished"] else [])
  Out.make c "ME" "EUR" (toEur taxC) (localIncomeTax := toEur surC) (employeeSocial := toEur (sumInts (ws.map contribC)))
    (detail := [Out.d "wageTax" (toEur wageT), Out.d "selfEmploymentTax" (toEur selfT), Out.d "otherIncomeTax" (toEur otherT),
                Out.d "taxableIncome" (sumInts ws),
                Out.dStr "note" "monthly 0 % to 700, 9 % to 1 000, 15 % above, on gross pay (čl. 10, 15); surtax 13 % of the tax (Žabljak default); employee pension 10 % + unemployment 0,5 %"])
    (unsupported := unsup)

def country : Country :=
  { code := "ME", name := "Montenegro (porez na dohodak fizičkih lica, prirez Žabljak, doprinosi)", currency := "EUR",
    year := "2025", compute := out }

end MeTax

-- B6 statute tests: begin (euros, 2026 households without pay; expected values by arithmetic from the anchored rate (MeTax/Anchors.lean) and the quoted Zakon o porezu na dohodak fizičkih lica articles; not the model's output)
/- Član 10 stav 1 tačka 3: 15 % on the other incomes (capital, capital gains, property). Interest 10 000: 1 500; dividends
   10 000 + gains 10 000: 3 000; rent 10 000 with the 30 % normed costs: 15 % x 7 000 = 1 050. -/
-- provenance: statute (član 10 stav 1 tačka 3 15 %, via anchor anchor_MeTax_otherRate)
#guard (MeTax.out { id := "m", year := 2026, interest := 10000 }).incomeTax == 1500
#guard (MeTax.out { id := "m", year := 2026, dividends := 10000, capitalGains := 10000 }).incomeTax == 3000
#guard (MeTax.out { id := "m", year := 2026, rentalIncome := 10000 }).incomeTax == 1050
-- B6 statute tests: end

-- O3C literal pins: begin
/- Wages 12 345 EUR in 2026: 12 equal months of 1 028,75 EUR (102 875 c).
   Employee contributions (Zakon o doprinosima čl. 15 as amended by Sl. list CG 94/2024 čl. 1: pension "na teret
   osiguranika 10,0%"; unemployment 0,5 %): pension 102 875 x 10 % = 10 287,5 -> 10 288 c, x 12 = 123 456 c;
   unemployment 102 875 x 0,5 % = 514,375 -> 514 c, x 12 = 6 168 c; total 129 624 c -> 1 296 EUR.
   Wage tax (čl. 10 st. 1 tač. 1): 9 % x 300 = 27,00 + 15 % x 28,75 = 4,3125 -> 31,31 EUR/month, x 12 = 375,72 -> 376 EUR.
   Surtax 13 % (Žabljak): 37 572 c x 13 % = 4 884,36 -> 4 884 c -> 49 EUR. -/
-- provenance: statute (Sl. list CG 94/2024 čl. 1 10,0 %; Zakon o porezu na dohodak čl. 10 st. 1 tač. 1 (160/2025); arithmetic above)
#guard (MeTax.out { id := "m", year := 2026, adults := [{ wages := 12345 }] }).employeeSocial == 1296
#guard (MeTax.out { id := "m", year := 2026, adults := [{ wages := 12345 }] }).incomeTax == 376
#guard (MeTax.out { id := "m", year := 2026, adults := [{ wages := 12345 }] }).localIncomeTax == 49
-- O3C literal pins: end
