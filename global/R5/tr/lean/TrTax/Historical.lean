import TrTax.Basic
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
Türkiye wage income tax and employee social insurance for 2022–2024.

Figures are in TL in the tables and kuruş inside the calculation. The 2022/2023 tariffs are from GİB records 6673
and 6666 returned by the official first-party endpoint
https://gib.gov.tr/api/gibportal/mevzuat/teblig/list (captured 2026-11-27; complete response SHA-256
90672347cde39d8513be7163d509e44c5dbef279bf8dfb6b7b3ef7fd10706287). The 2024 tariff is GİB General Income Tax
Communiqué 324, art. 3(3), effective for 2024, official PDF
https://cdn.gib.gov.tr/api/gibportal-file/file/getFileResources?objectKey=arsiv/fileadmin/mevzuatek/gvteblig324.pdf
(2023-12-30; held PDF SHA-256 c73876b97a2380530afbc9ad0ad6a43dcee5301ce7ac41781bba61d984df471c).

The five effective-period gross minimum wages are the Ministry of Labour's official monthly calculation sheets, linked
from https://www.csgb.gov.tr/poco-pages/asgari-ucret/ (captured 2026-11-27). Hashes and exact published Turkish lines
are in household/nc2/FIXES.md. Law 5510 arts. 80–82 and Law 4447 arts. 46, 49 are the held Mevzuat Bilgi Sistemi
consolidations named and hashed in that file.

The calculation is limited to an ordinary single-employer adult employee. The annual wage input is allocated in equal
monthly instalments because the HouseholdLine input has no monthly wage schedule; 2022 and 2023 minimum-wage values still vary
by their official effective periods. Art. 23(18)'s single highest-employer condition cannot be selected from the
inputs. Stamp duty, non-wage personal income, special insured classes, part-time day counts, actual month-by-month
earnings and employer contributions are outside this historical PIT line and are identified as grade C in the
dated plan.
-/

namespace TrTax.Historical
open TrTax TaxKernel

/- Law 5510 art. 81(a), applicable to ordinary employees in 2022–2024: “Bunun %9'u sigortalı hissesi”. -/
def rateMYO : Int := 900
/- Law 5510 art. 81(f), applicable in 2022–2024: “Bu primin %5’i sigortalı”. -/
def rateGSS : Int := 500
/- Law 4447 art. 49 (amended by Law 5754 art. 90 in 2008): “% 1 sigortalı”, unchanged in 2022–2024. -/
def rateUnemployment : Int := 100
def employeeRate : Int := rateMYO + rateGSS + rateUnemployment

/- Year in force: 2022. GİB 317's complete wage schedule operative words:
“32.000 TL'ye kadar % 15”; “70.000 TL'nin 32.000 TL'si için 4.800 TL, fazlası % 20”; “170.000 TL'nin
70.000 TL'si için 12.400 TL (ücret gelirlerinde 250.000 TL'nin 70.000 TL'si için 12.400 TL), fazlası % 27”;
“880.000 TL'nin 170.000 TL'si için 39.400 TL (ücret gelirlerinde 880.000 TL'nin 250.000 TL'si için 61.000 TL),
fazlası % 35”; “880.000 TL'den fazlasının 880.000 TL'si için 287.900 TL (ücret gelirlerinde 880.000 TL'den
fazlasının 880.000 TL'si için 281.500 TL), fazlası % 40.” -/
def wageTariffTL (year : Nat) : Schedule :=
  if year == 2022 then Schedule.ofList [(0, 1500), (32000, 2000), (70000, 2700), (250000, 3500), (880000, 4000)]
  /- Year in force: 2023. GİB 323 art. 3(3): “70.000 TL'ye kadar % 15”; “150.000 TL'nin 70.000 TL'si için
  10.500 TL, fazlası % 20”; “370.000 TL'nin 150.000 TL'si için 26.500 TL (ücret gelirlerinde 550.000 TL'nin
  150.000 TL'si için 26.500 TL), fazlası % 27”; “1.900.000 TL'nin 370.000 TL'si için 85.900 TL (ücret
  gelirlerinde 1.900.000 TL'nin 550.000 TL'si için 134.500 TL), fazlası % 35”; “1.900.000 TL'den fazlasının
  1.900.000 TL'si için 621.400 TL (ücret gelirlerinde 1.900.000 TL'den fazlasının 1.900.000 TL'si için
  607.000 TL), fazlası % 40.” -/
  else if year == 2023 then Schedule.ofList [(0, 1500), (70000, 2000), (150000, 2700), (550000, 3500), (1900000, 4000)]
  /- Year in force: 2024. GİB 324 art. 3(3): “110.000 TL'ye kadar % 15”; “230.000 TL'nin 110.000 TL'si için
  16.500 TL, fazlası % 20”; “580.000 TL'nin 230.000 TL'si için 40.500 TL (ücret gelirlerinde 870.000 TL'nin
  230.000 TL'si için 40.500 TL), fazlası % 27”; “3.000.000 TL'nin 580.000 TL'si için 135.000 TL (ücret
  gelirlerinde 3.000.000 TL'nin 870.000 TL'si için 213.300 TL), fazlası % 35”; “3.000.000 TL'den fazlasının
  3.000.000 TL'si için 982.000 TL (ücret gelirlerinde 3.000.000 TL'den fazlasının 3.000.000 TL'si için
  958.800 TL), fazlası % 40.” -/
  else Schedule.ofList [(0, 1500), (110000, 2000), (230000, 2700), (870000, 3500), (3000000, 4000)]

def wageTariffK (year : Nat) : Schedule := (wageTariffTL year).mapLo (· * KR)
def wageT (year : Nat) (baseK : Int) : Int := (wageTariffK year).ticks baseK / BP

/- Each amount below is in force for the stated year and six-month period from the official CSGB calculation sheet:
2022-01-01–2022-06-30 “ASGARİ ÜCRET 5.004,00”; 2022-07-01–2022-12-31 “ASGARİ ÜCRET 6.471,00”;
2023-01-01–2023-06-30 “ASGARİ ÜCRET 10.008,00”; 2023-07-01–2023-12-31 “ASGARİ ÜCRET 13,414.50”;
2024-01-01–2024-12-31 “ASGARİ ÜCRET 20.002,50”. Amounts below are kuruş. Official URLs and each PDF hash are
in household/nc2/FIXES.md. -/
def minWageK (year : Nat) (month : Int) : Int :=
  if year == 2022 then if month ≤ 6 then 500400 else 647100
  else if year == 2023 then if month ≤ 6 then 1000800 else 1341450
  else 2000250

/- Law 5510 art. 82 in force 2022–2024 sets the lower daily base to one-thirtieth of the age-applicable minimum wage
and the ordinary upper daily base to 7.5 times that amount. It says: “Günlük kazançları alt sınırın altında ise bu
kazanç ile alt sınır arasındaki farka ait sigorta primleri ... tümünü işveren öder.” Law No. 6761 of 16 November 2016 art. 8 made the
multiple 7.5 from 2017-01-01; Law 7566 art. 24 changed it to 9 only from 2026-01-01. This historical ceiling is
therefore 7.5 times that month's official minimum wage in each 2022–2024 effective period. -/
def ceilingK (year : Nat) (month : Int) : Int := minWageK year month * 15 / 2
def premium (year : Nat) (month grossK : Int) : Int :=
  divR .halfUp (min grossK (ceilingK year month) * employeeRate) BP

def monthNum (i : Nat) : Int := Int.ofNat (i + 1)

def sumMonths (n : Nat) (f : Nat → Int) : Int :=
  (List.range n).foldl (fun total i => total + f i) 0

def cumulativeWageBase (year : Nat) (annualWageK annualHousingK : Int) (n : Nat) : Int :=
  sumMonths n (fun i =>
    let m := monthNum i
    let cash := monthOf annualWageK m
    let housing := monthOf annualHousingK m
    cash + housing - premium year m cash)

def cumulativeMinimumBase (year : Nat) (n : Nat) : Int :=
  sumMonths n (fun i =>
    let m := monthNum i
    let minimum := minWageK year m
    minimum - premium year m minimum)

def monthFig (year : Nat) (annualWageK annualHousingK m : Int) : Month :=
  let cash := monthOf annualWageK m
  let housing := monthOf annualHousingK m
  let gross := cash + housing
  let prem := premium year m cash
  let n := Int.toNat m
  let cum := cumulativeWageBase year annualWageK annualHousingK n
  let prev := cumulativeWageBase year annualWageK annualHousingK (Int.toNat (m - 1))
  let minimumTax := wageT year (cumulativeMinimumBase year n) -
    wageT year (cumulativeMinimumBase year (Int.toNat (m - 1)))
  let ownTax := wageT year cum - wageT year prev
  { gross := gross, prem := prem, base := gross - prem, cum := cum,
    taxGross := ownTax, exempt := min ownTax minimumTax, stamp := 0 }

def months : List Int := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

def wageYear (year : Nat) (wageTL housingTL : Int := 0) : WageYear :=
  if wageTL ≤ 0 && housingTL ≤ 0 then ⟨0, 0, 0, 0, 0, 0⟩ else
  let wageK := pos wageTL * KR
  let housingK := pos housingTL * KR
  let ms := months.map (fun month => monthFig year wageK housingK month)
  { premiums := sumInts (ms.map (·.prem)),
    base := sumInts (ms.map (·.base)),
    taxGross := sumInts (ms.map (·.taxGross)),
    exempt := sumInts (ms.map (·.exempt)),
    tax := sumInts (ms.map fun x => pos (x.taxGross - x.exempt)),
    stamp := 0 }

def housingValues (c : HouseholdLine) : List Int :=
  (TaxKernel.K.«adults».arr c.raw).toList.map (fun adult => pos (TaxKernel.K.«employerHousingValue».int adult))

def unsupported (c : HouseholdLine) : List String :=
  ["2022-2024 wage PIT: stamp duty on wage receipts is not modelled (grade C)",
   "2022-2024 wage PIT: the GVK art. 23(18) exemption is computed for the single-employer canonical input; the highest-wage-employer allocation for multiple employers is unavailable",
   "2022-2024 wage PIT: annual wage is allocated in equal monthly instalments because monthly earnings are not an input",
   "2022-2024 employeeSocial: actual monthly wage and the 7.5-times monthly minimum-wage ceiling are modelled for one ordinary insured employment; multi-employer refund and special insured classes are unavailable"] ++
  (if (housingValues c).any (· > 0) then
    ["2022-2024 employerHousingValue: supplied in-kind amount is treated as wage by the existing interface; GVK art. 23(9), in force for these years, exempts specified accommodation including ‘mülkiyeti işverene ait brüt alanı 100 m2'yi aşmayan konutlar’. Employer ownership, accommodation area, and worker class are not inputs, so exemption eligibility and the employee-premium treatment of housing are not modelled."] else []) ++
  (if c.rentalIncome != 0 then ["2022-2024 personal tax on rental income is not modelled (grade C)"] else []) ++
  (if c.adults.any (·.selfEmployment != 0) then ["2022-2024 personal tax and social premiums on self-employment income are not modelled (grade C)"] else []) ++
  (if c.interest != 0 || c.dividends != 0 || c.capitalGains != 0 then ["2022-2024 personal tax on investment income and gains is not modelled (grade C)"] else []) ++
  (if c.adults.any (·.pension != 0) then ["2022-2024 pension income treatment is not modelled (grade C)"] else []) ++
  (if c.charitable != 0 || c.pensionContributions != 0 then ["2022-2024 personal deductions beyond employee social premiums are not modelled (grade C)"] else [])

def out (year : Nat) (c : HouseholdLine) : Out :=
  let hs := housingValues c
  let wys := c.adults.zipIdx.map fun (a, i) => wageYear year a.wages (hs.getD i 0)
  let tax := sumInts (wys.map (·.tax))
  let premiums := sumInts (wys.map (·.premiums))
  Out.make c "TR" "TRY" (toTL tax)
    (employeeSocial := toTL premiums)
    (detail := [Out.d "wageTaxBase" (toTL (sumInts (wys.map (·.base)))),
      Out.d "wageTaxBeforeExemption" (toTL (sumInts (wys.map (·.taxGross)))),
      Out.d "minimumWageExemption" (toTL (sumInts (wys.map (·.exempt)))),
      Out.d "employeeSocial" (toTL premiums), Out.d "wageTax" (toTL tax),
      Out.dStr "note" "historical adult wage schedule; non-wage PIT and payroll stamp duty are grade C"])
    (unsupported := unsupported c)

/- GİB 317 (2022) printed wage cumulative tax: 4,800 TL at 32,000; 12,400 TL at 70,000;
61,000 TL at 250,000; 281,500 TL at 880,000. GİB 323 (2023): 10,500 / 26,500 / 134,500 / 607,000 TL at
70,000 / 150,000 / 550,000 / 1,900,000 TL. GİB 324 art. 3(3) (2024): 16,500 / 40,500 / 213,300 / 958,800 TL at
110,000 / 230,000 / 870,000 / 3,000,000 TL. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (wageTariffTL 2022).ticks 32000 / BP = 4800
#guard (wageTariffTL 2022).ticks 70000 / BP = 12400
#guard (wageTariffTL 2022).ticks 250000 / BP = 61000
#guard (wageTariffTL 2022).ticks 880000 / BP = 281500
#guard (wageTariffTL 2023).ticks 70000 / BP = 10500
#guard (wageTariffTL 2023).ticks 150000 / BP = 26500
#guard (wageTariffTL 2023).ticks 550000 / BP = 134500
#guard (wageTariffTL 2023).ticks 1900000 / BP = 607000
#guard (wageTariffTL 2024).ticks 110000 / BP = 16500
#guard (wageTariffTL 2024).ticks 230000 / BP = 40500
#guard (wageTariffTL 2024).ticks 870000 / BP = 213300
#guard (wageTariffTL 2024).ticks 3000000 / BP = 958800
#guard employeeRate = 1500
#guard minWageK 2022 1 = 500400 ∧ minWageK 2022 7 = 647100
#guard minWageK 2023 1 = 1000800 ∧ minWageK 2023 7 = 1341450
#guard minWageK 2024 1 = 2000250 ∧ minWageK 2024 12 = 2000250

end TrTax.Historical
