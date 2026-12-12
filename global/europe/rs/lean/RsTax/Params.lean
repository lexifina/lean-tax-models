import TaxKernel.World

/-!
# Serbia 2025: parameters, each with its dated source (whole dinars)

Sources (Global law, corpus `serbia/national/acts`, dated versions, publisher Службени гласник / Правно-информациони
систем РС; copies in `../src/`):
* Закон о порезу на доходак грађана (ЗПДГ, `zakon/2001/24-1`) read as in force on 2025-07-01; every article cited
  carries its last change. Art. 15а was set by 94/2024 from 2025-01-01 and next changed by 109/2025 from 2026-01-01
  (provision_history), so its amount holds for all twelve months of 2025.
* Закон о доприносима за обавезно социјално осигурање (`zakon/2004/84-37`) read as in force on 2025-07-01.
-/

namespace RsTax
open TaxKernel

/-- ЗПДГ чл. 16: "Зарада ... опорезује се по стопи од 10%." -/
def wageRate : Int := 1000
/-- ЗПДГ чл. 15а ст. 2 (94/2024, from 2025-01-01): the base is the wage "умaњeнa зa изнoс oд 28.423 динара мeсeчнo зa
лицe кoje рaди сa пуним рaдним врeмeнoм". -/
def monthlyNonTaxable : Int := 28423

/-- ЗПДГ чл. 21а ст. 1 т. 2 & ст. 2: voluntary pension fund contributions withheld by the employer from wages are
exempt from salary tax up to the CPI-indexed monthly cap (applied from 1 Feb each year per чл. 12а ст. 3):
* Jan 2025: 8.101 RSD/mo (Notice 05 br. 43-537/2024 of 25.01.2024, eff. 01.02.2024, `purs_neoporezivi_2024_wb.html`, SHA-256 `dfba896f...`)
* Feb–Dec 2025: 8.449 RSD/mo (Notice 05 br. 43-499/2025 of 23.01.2025, eff. 01.02.2025, `purs_neoporezivi_2025_wb20250210.html`). -/
def pensionExemptJan : Int := 8101
def pensionExemptFebDec : Int := 8449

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

/-- Закон о доприносима за обавезно социјално осигурање чл. 36-37, 41-42; објављено у "Сл. гласнику РС", бр. 99/2024
(PIO Фонд https://www.pio.rs/sr/osnovice-za-uplatu-doprinosa, an archived copy 2025-02-04):
"Најнижа месечна основица доприноса, која је у примени од 01.01.2025. до 31.12.2025. године, износи 45.950 динара."
"Највиша месечна основица доприноса, која је у примени од 01.01.2025. до 31.12.2025. године, износи 656.425 динара." -/
def minMonthlyBase : Int := 45950
def maxMonthlyBase : Int := 656425

/-- ЗПДГ чл. 87-89: annual citizens' income tax (годишњи порез на доходак грађана).
Official 2025 average annual salary `A` published by RZS and cited in the Serbian Tax Administration (Пореска управа)
official guide *Годишњи порез на доходак грађана* (April 2026, `purs.gov.rs/upload/media/2026/4/1/760671/...pdf`, p. 3,
SHA-256 `d026917a...`) and Notice 4608519 of 2026-04-01:
"Према податку Републичког завода за статистику просечна годишња зарада по запосленом у Републици за 2025. годину
износи 1.813.032 динара."
(3 × A = 5.439.096; 6 × A = 10.878.192; 40 % × A = 725.213; 15 % × A = 271.955.) -/
def avgAnnualSalary : Int := 1813032
def annualRates : List (Int × Int) := [(0, 1000), (6, 1500)]

end RsTax
