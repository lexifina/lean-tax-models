import TaxKernel.World

-- Copied from the vendored 1.x `RsTax/Params.lean` by y2026/tools/pit_copy.py (namespace RsTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Serbia 2025: parameters, each with its dated source (whole dinars)

Sources (Global law, corpus `serbia/national/acts`, dated versions, publisher Службени гласник / Правно-информациони
систем РС; copies in `../src/`):
* Закон о порезу на доходак грађана (ЗПДГ, `zakon/2001/24-1`) read as in force on 2025-07-01; every article cited
  carries its last change. Art. 15а was set by 94/2024 from 2025-01-01 and next changed by 109/2025 from 2026-01-01
  (provision_history), so its amount holds for all twelve months of 2025.
* Закон о доприносима за обавезно социјално осигурање (`zakon/2004/84-37`) read as in force on 2025-07-01.
-/

namespace RsTax26
open TaxKernel

/-- ЗПДГ чл. 16: "Зарада ... опорезује се по стопи од 10%." -/
def wageRate : Int := 1000
/-- ЗПДГ чл. 15а ст. 2 (94/2024, from 2025-01-01): the base is the wage "умaњeнa зa изнoс oд 28.423 динара мeсeчнo зa
лицe кoje рaди сa пуним рaдним врeмeнoм". -/
-- Y2026 (ownrs, A): ZPDG čl. 15a st. 2, 4, 5 as amended by Zakon o izmenama i dopunama ZPDG (Sl. glasnik RS 109/2025, parlament.gov.rs 2172-25-LAT..pdf, art. 1 & 7, effective 2026-01-01): "u članu 15a st. 2, 4. i 5. reči: „28.423 dinara” zamenjuju se rečima: „34.221 dinara”."
def monthlyNonTaxable : Int := 34221

-- Y2026 (ownrs, A): ЗПДГ чл. 21а ст. 1 т. 2 & ст. 2 monthly voluntary pension salary-tax exemption cap:
-- * Jan 2026: 8.449 RSD/mo (Notice 05 br. 43-499/2025 of 23.01.2025, eff. 01.02.2025–31.01.2026)
-- * Feb–Dec 2026: 8.677 RSD/mo (Notice 05 br. 43-441/2026 of 22.01.2026, eff. 01.02.2026, `purs_neoporezivi_2026.html`, SHA-256 `3f2d8e74...`)
def pensionExemptJan : Int := 8449
def pensionExemptFebDec : Int := 8677

/-- ЗПДГ чл. 38: "Стопа пореза на приходе од самосталне делатности износи 10%." -/
def selfRate : Int := 1000
/-- ЗПДГ чл. 64 (capital income: interest, dividends) and чл. 77 (capital gains): 15 %. -/
def capitalRate : Int := 1500
/-- ЗПДГ чл. 65г: rent 20 %; чл. 65в: the base is the gross rent "умањен за нормиране трошкове у висини од 25%". -/
def rentRate : Int := 2000
def rentCosts : Int := 2500

/-- Закон о доприносима чл. 44 ст. 2-3 (138/2022, from 2023-01-01): the employee's share "14% за лица из члана 7 ...
5,15% [здравствено] ... 0,75%" (unemployment, paid from the base). -/
def pioEmployee : Int := 1400
def healthEmployee : Int := 515
def unemploymentEmployee : Int := 75

-- Y2026: Закон о доприносима за обавезно социјално осигурање чл. 36-37, 41-42; "Сл. гласник РС", бр. 112/2025
-- (PIO Фонд https://www.pio.rs/sr/osnovice-za-uplatu-doprinosa, fetched 2026-11-26):
-- "Најнижа месечна основица доприноса, која је у примени од 01.01.2026. до 31.12.2026. године, износи 51.297 динара."
-- "Највиша месечна основица доприноса, која је у примени од 01.01.2026. до 31.12.2026. године, износи 732.820 динара."
def minMonthlyBase : Int := 51297
def maxMonthlyBase : Int := 732820

/-- ЗПДГ чл. 89: the annual citizens' income tax: 10 % up to six average annual salaries, 15 % above (bands as
multiples of the average annual salary `A`); чл. 87 ст. 1: only income above 3 × `A` is taxed; чл. 88: personal
deductions 40 % of `A` (taxpayer) and 15 % of `A` per dependant, together at most 50 % of the income. `A` is the 2025
average annual salary published by the statistical office: NOT reached (unsupported). -/
def annualRates : List (Int × Int) := [(0, 1000), (6, 1500)]

-- Y2026: Дечији додатак (Закон о финансијској подршци породици са децом, "Сл. гласник РС" 113/17 ... 79/24,
-- чл. 2, 5, 26, 28, 30–33; https://www.minbpd.gov.rs/wp-content/uploads/2023/08/zakon-o-finansijskoj-podrsci-porodici-sa-decom.docx,
-- sha256 450869ef2827e8dee122d2c4db562789df921249cf6369dafa0f76164d0ac03d).
-- All thresholds (цензуси) and monthly benefit amounts (износи) are stored in para (1/100 RSD) across three 2026 sub-periods:
--
-- 1) Jan–Mar 2026 (3 months): Решење министра од 19.01.2026, бр. 000119673 2026 13420 004 001 012 001
--    (https://www.minbpd.gov.rs/wp-content/uploads/2026/02/resenje-cenzusi-i-iznosi-dd-od-1.-januara-2026.pdf,
--    sha256 949072ec3b81206ab5fa5ad3e76dede7064e3642c418025c673d09bac7cb7ee5):
--    "цензус од 13.247,48 динара" (+20%: "15.896,92 динара", +30%: "17.221,73 динара");
--    "Дечији додатак ... износи 4.415,83 динара" (+30% једнородитељске: "5.740,56 динара").
def ddCenzusJan26 : Int := 1324748
def ddCenzusSp20Jan26 : Int := 1589692
def ddCenzusSp30Jan26 : Int := 1722173
def ddAmountJan26 : Int := 441583
def ddAmountSp30Jan26 : Int := 574056

-- 2) Apr–Jun 2026 (3 months): Уредба о номиналним износима и начину усклађивања цензуса и износа дечијег додатка
--    ("Сл. гласник РС" 30/2026 од 27.03.2026, 05 бр. 110-2958/2026, примена од 01.04.2026;
--    https://www.minbpd.gov.rs/wp-content/uploads/2026/03/Uredba-cenzusi-i-iznosi-dd-Sl.gl_.RS-30-26.docx,
--    sha256 01416a23152998efd6e7ead09a548712fbd43f2ff92494c88e55f78f5444dc32):
--    Чл. 2: "не прелази цензус од 18.000,00 динара" (+30% чл. 28(1)(1)-(5): "23.400,00 динара",
--    +20% чл. 28(1)(6)-(10): "21.600,00 динара").
--    Чл. 4: "Дечији додатак за дете за које је остварено право износи 4.415,83 динара"
--    (+30% једнородитељске из чл. 33(2): "5.740,56 динара").
def ddCenzusApr26 : Int := 1800000
def ddCenzusSp20Apr26 : Int := 2160000
def ddCenzusSp30Apr26 : Int := 2340000
def ddAmountApr26 : Int := 441583
def ddAmountSp30Apr26 : Int := 574056

-- 3) Jul–Dec 2026 (6 months): Решење министра од 20.07.2026, бр. 003375184 2026 13420 004 001 012 001
--    (https://www.minbpd.gov.rs/wp-content/uploads/2026/07/resenje-cenzusi-i-iznosi-dd-od-1.-jula-2026.pdf,
--    sha256 e8ff8b448f7a324250ae480e5811325bbad0600d31c87af9fa38437468cea3f9):
--    "цензус од 18.468,00 динара" (+20%: "22.161,60 динара", +30%: "24.008,40 динара");
--    "Дечији додатак ... износи 4.530,64 динара" (+30% једнородитељске: "5.889,83 динара").
def ddCenzusJul26 : Int := 1846800
def ddCenzusSp20Jul26 : Int := 2216160
def ddCenzusSp30Jul26 : Int := 2400840
def ddAmountJul26 : Int := 453064
def ddAmountSp30Jul26 : Int := 588983

end RsTax26
