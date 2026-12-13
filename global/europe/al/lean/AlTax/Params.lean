import TaxKernel.World
import TaxKernel.WellFormed

/-!
# Albania 2025: parameters, each with its dated source (whole lekë)

Sources (Global law, corpus `albania/national/acts`, publisher Qendra e Botimeve Zyrtare; copies in `../src/`):
* Ligj 29/2023 "Për tatimin mbi të ardhurat" (`ligj/2023/29`), read as in force on 2025-07-01. Every article used
  here is in its 2023 wording (last change 2023-05-17) except neni 69 (Ligj 9/2025, in force 2025-03-13, transitional
  rules for businesses) and nene 65 and 72 (Akti normativ 7/2023). Official text: https://qbz.gov.al/eli/ligj/2023/03/30/29
* Ligj 7703/1993 "Për sigurimet shoqërore" (consolidated text of 2023-07-21), neni 10.
* Ligj 10383/2011 as amended by Ligj 126/2013 (health insurance contribution).
* VKM 113/2023 (minimum wage 40 000 lekë) as quoted by VKM 434/2023 pika 4, and repealed by VKM 776/2025 pika 5
  only "nga data 1 janar 2026"; VKM 434/2023 pika 4 (b) (maximum wage for contributions 176 416 lekë).
-/

namespace AlTax
open TaxKernel

/-! ## Personal income tax on employment (Ligj 29/2023) -/

/-- Neni 24 (1): "0 - 2 040 000 lekë 13%; Mbi 2 040 000 lekë 23%" (annual tax base of employment income). -/
def empSchedule : Schedule := Schedule.ofList [(0, 1300), (2040000, 2300)]

-- provenance: property (well-formedness of the parameter record)
theorem empSchedule_valid : TaxKernel.Schedule.wf empSchedule = true := by decide

/-- Neni 22 (1) (a)-(c): the personal deduction depends on the annual income: "600 000 lekësh nëse të ardhurat
vjetore janë deri 600 000 lekë", "420 000 lekësh ... mbi 600 000 lekë deri në 720 000 lekë", "360 000 lekësh ... mbi
720 000 lekë". -/
def personalDeduction (annualIncome : Int) : Int :=
  if annualIncome ≤ 600000 then 600000 else if annualIncome ≤ 720000 then 420000 else 360000

/-- Neni 22 (1) (ç): "një shumë kompensimi për çdo fëmijë në ngarkim të tij më pak se 18 vjeç prej 48 000 lekësh";
neni 23 (1): claimed by the family member with the higher annual taxable income. -/
def childDeduction : Int := 48000
def childAgeLimit : Nat := 18

/-- Neni 24 (2): business income of individual traders and the self-employed, 15 % to 14 000 000, 23 % above. -/
def busSchedule : Schedule := Schedule.ofList [(0, 1500), (14000000, 2300)]

-- provenance: property (well-formedness of the parameter record)
theorem busSchedule_valid : TaxKernel.Schedule.wf busSchedule = true := by decide

/-- Neni 69 (1) (dh) (Ligj 9/2025): individual traders, the self-employed and entities "me të ardhura bruto deri 14
milionë lekë në vit, norma e tatimit mbi të ardhurat 0% do të aplikohet deri më 31 dhjetor 2029". -/
def busZeroLimit : Int := 14000000

/-- Neni 24 (3): "të ardhurat nga dividentët 8%; çdo zë tjetër i të ardhurave nga investimi 15%" (interest, rent of
immovable property and capital gains are investment income under neni 15 (1)). -/
def dividendRate : Int := 800
def investmentRate : Int := 1500

/-! ## Employee contributions -/

/-- Ligj 7703 neni 10 (b): "për personin e punësuar 9.5 për qind e pagesës së tij totale (bruto)". -/
def ssEmployee : Int := 950
/-- Ligj 10383/2011 neni 7 (1), 8 (1)-(2), consolidation 21.7.2023: "paga bruto e personit të siguruar",
"3,4 për qind", "50 për qind ... nga i punësuari". Udhëzimi 23/2014 pika 3.1.7: health has no maximum. -/
def healthEmployee : Int := 170
/-- Minimum monthly wage 2025: "pagës minimale në shkallë vendi, prej 40 000 lekësh, e përcaktuar sipas vendimit nr.
113, datë 1.3.2023" (VKM 434/2023 pika 4 (a)); VKM 776/2025 (50 000 lekë) takes effect only from 1 January 2026. -/
def minWage : Int := 40000
/-- Maximum monthly contribution wage for 2025 (Ligj 7703 neni 10):
Administrata Tatimore notice, published 14.01.2026: "nga 176,416 lekë, që ishte deri më 31.12.2025".
https://tatime.gov.al/nga-1-janari-2026-rritet-paga-minimale-dhe-maksimale
Held: exchange/law/AL/AL_limits_2026.html.
SHA256 b364ef488e3c96842e8179531e3f584b19749cbcef50eac9e9db36946e3308e7. -/
def maxWage : Int := 176416

/-- VKM 776/2025 pika 1: "të jetë 50 000 (pesëdhjetë mijë) lekë";
final clause: "i fillon efektet financiare nga data 1 janar 2026". -/
def minWage2026 : Int := 50000
/-- Maximum monthly contribution wage from 1 January 2026 (Ligj 7703 neni 10):
Administrata Tatimore notice, published 14.01.2026: "duke shkuar në 186,416 lekë në muaj";
"Për efekt të llogaritjes dhe pagesës së kontributeve të sigurimeve shoqërore".
https://tatime.gov.al/nga-1-janari-2026-rritet-paga-minimale-dhe-maksimale
Held: exchange/law/AL/AL_limits_2026.html.
SHA256 b364ef488e3c96842e8179531e3f584b19749cbcef50eac9e9db36946e3308e7. -/
def maxWage2026 : Int := 186416

def minWageFor (year : Nat) : Int := if year == 2026 then minWage2026 else minWage
def maxWageFor (year : Nat) : Int := if year == 2026 then maxWage2026 else maxWage

end AlTax

-- B3 band statute tests: begin (expected values: marginal-band arithmetic on the band starts and rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/al_29-2023_neni-024_gl_20261212.md: "# Neni 24 Norma tatimore 1. Të ardhurat e tatueshme nga punësimi tatohen me normat progresive të mëposhtme: Baza tatimore vjetore Norma tatimore 0 - 2 040 000 lekë 13% Mbi 2 040 000 lekë 23% 2. Të ardhurat net", quoted; bands as printed: from 0: 13 %; from 2,040,000: 23 %): exact ticks (rate x amount) at each band start - 1, the start, + 1 and 10 % above the top start
#guard AlTax.empSchedule.ticks 2039999 == 2651998700
#guard AlTax.empSchedule.ticks 2040000 == 2652000000
#guard AlTax.empSchedule.ticks 2040001 == 2652002300
#guard AlTax.empSchedule.ticks 2244000 == 3121200000
-- provenance: statute (law/al_29-2023_neni-024_gl_20261212.md: "punësimi tatohen me normat progresive të mëposhtme: Baza tatimore vjetore Norma tatimore 0 - 2 040 000 lekë 13% Mbi 2 040 000 lekë 23% 2. Të ardhurat neto të tatueshme (fitimi i tatueshëm) nga biznesi për individët tregtarë dhe të vetëpunësuarit tatohen me normat progresive të mëposhtme: Baza tatimore vjetore Norma tatimore 0 - 14 000 000 lekë 15% Mbi 14 000 000 lekë 23% 3. Të ardhurat n", quoted; bands as printed: from 0: 15 %; from 14,000,000: 23 %): exact ticks (rate x amount) at each band start - 1, the start, + 1 and 10 % above the top start
#guard AlTax.busSchedule.ticks 13999999 == 20999998500
#guard AlTax.busSchedule.ticks 14000000 == 21000000000
#guard AlTax.busSchedule.ticks 14000001 == 21000002300
#guard AlTax.busSchedule.ticks 15400000 == 24220000000
-- B3 band statute tests: end

-- O3b literal pins: begin
-- provenance: statute (law/al_tatime_paga_min_max_2026_20261127.txt, Administrata Tatimore notice: "duke kaluar nga 40,000 lekë në 50,000 lekë në muaj ... duke shkuar në 186,416 lekë në muaj nga 176,416 lekë, që ishte deri më 31.12.2025"): 2025 minimum and maximum monthly contribution wage
#guard AlTax.minWage == 40000 && AlTax.maxWage == 176416
#guard AlTax.minWageFor 2025 == 40000 && AlTax.minWageFor 2026 == 50000
-- O3b literal pins: end
