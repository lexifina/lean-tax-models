import FiGlobal.Model
import FiGlobal.Y2026.Pit.Legacy
import TaxKernel.Keys

/-! # Finland 2026: the PIT line (the 1.x model copied by y2026/tools/pit_copy.py; 2026 patched in `Y2026/Pit/Years.lean`
(`yp2026`, `ypFor 2026`), `Assess`/`Household` 2026 branches by build/b2/fi_patch26.py)

`origLine` is the 1.x line (`FiGlobal.countryFor`); `copyLine` the copy with the year the line gives (for every year but
2026 byte-identical to `origLine`); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace FiGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => ((FiGlobal.countryFor args).computeWith args c).toJson

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => ((FiTax26.country (args.contains "--euromod")).computeWith args c).toJson

/-- The line as of tax year 2026. A company line without a household has no PIT line (`HouseholdLine.raw` = `null`): it is
passed on unchanged (fix reviewer 2026-11-22, y2026/build/at26fix: `setObjVal!` panicked on it; the panic's value was
that same `null`, so no output changes). -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! TaxKernel.K.«year».name (toJson (2026 : Int))
  | _ => j
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard at2026 Json.null == Json.null
#guard (at2026 (Json.mkObj [("id", "a")])).getObjValD TaxKernel.K.«year».name == toJson (2026 : Int)

def pitLine26 (args : List String) (j : Json) : Json := copyLine args (at2026 j)

/-! Guards (PATTERN.md section 7): one employee aged 40 by annual wages (Helsinki 5,30 %), 2026 against 2025. -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("municipalRateBp", (530 : Nat)), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
def pp (w : Nat) : Json := Json.mkObj [("id", "a"), ("municipalRateBp", (530 : Nat)), ("adults", Json.arr #[Json.mkObj [("age", (70 : Nat)), ("pension", w)]])]
def det (j : Json) (k : String) : String := ((j.getObjValD TaxKernel.K.«detail».name).getObjValD k).compress
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [30000, 50000, 80000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [1714, 7983, 19371]
#guard [30000, 50000, 80000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [2167, 8663, 20205]
-- 50 000: net earned 49 250; TyEL 7,30 % 3 650 + unemployment 0,89 % 445 + paivaraha 0,88 % 440 = 4 535; taxable 44 715
-- (perusvahennys 4 265 tapered to 0); state 2 780,80 + 2 014,00 + 2 268,75 + 1 534,49 = 8 598,04; tyotulovahennys
-- 3 430 - 2 % x (49 250 - 35 000) = 3 145
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard det (pitLine26 [] (hh 50000)) "taxBeforeCreditsCents" == "859804" && det (pitLine26 [] (hh 50000)) "workCreditCents" == "314500"
-- the taper stops at 50 550 in 2026: 80 000 keeps 3 430 - 2 % x 15 550 = 3 119 (2025: 3 225 - 2,22 % / 3,44 % taper)
#guard det (pitLine26 [] (hh 80000)) "workCreditCents" == "311900"
-- +105 per child (TVL 125 § 4 mom): 20 000 of wages, one child: min(3 600, 3 430 + 105)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard FiTax26.workCreditY FiTax26.yp2026 { wages := FiTax26.eur 20000, kids := 1 } == 353500
-- elaketulon lisavero threshold 47 000 -> 60 000: pension 80 000 (no elaketulovahennys at that income): 5,85 % x 20 000
#guard FiTax26.pensionSurtax26 { pension := FiTax26.eur 80000, age := 70 } == 117000
#guard FiTax26.pensionSurtax { pension := FiTax26.eur 80000, age := 70 } == 193050
-- elaketulovahennys full amount 11 080 (kansanelake 787,07 x 12 x 1,173, up to 10 euros); 2025: 11 030
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard FiTax26.pensionDed26Full == 1108000 && FiTax26.pensionDeductionFull == 1103000
#guard [30000, 80000].map (fun w => jsonIncomeTax (pitLine26 [] (pp w))) == [5055, 27086]
#guard [30000, 80000].map (fun w => jsonIncomeTax (origLine [] (pp w))) == [5170, 26685]


/-! ## B12 exact checks (2026; hand arithmetic, cents, half up to the cent; not the model's output)
Law: Asteikkolaki 1140/2025 1 § (law/asteikko_2025_1140.xml, sha 8603aa94): "22 000 2 780,8 19 32 600 4 794,8 30,25
40 100 7 063,55 33,25 52 100 11 053,55 37,5", from 0: 12,64. TVL as amended by 1141/2025 (law/tvl_muutos_2025_1141.xml,
sha f72779d3): 106 § "4 265 euron", "pienennetään 18 prosentilla yli menevän tulon määrästä"; 125 § "18 prosenttia",
"enimmäismäärä on kuitenkin 3 430 euroa", "pienenee 2 prosentilla puhtaan ansiotulon 35 000 euroa ylittävältä osalta
puhtaan ansiotulon 50 550 euroon saakka", "korotetaan 105 eurolla jokaisesta alaikäisestä lapsesta"; 124 § "5,85
prosenttia ... ylittää 60 000 euroa". TVL 95 § "750 euroa"; 100 § "51 prosentilla", "22 500 euroa ... 19,6 prosentilla"
(law/tvl_cons_fin20251141.xml, sha 3b73dc2a). VNA 1026/2025 (law/vna_2025_1026.xml, sha 551ef4a2): "1,10 prosenttia",
"1,49 prosenttia", "0,88 prosenttia". Vero 2026 page (law/fi_vero_social_insurance_contributions_2026_en_20261127.txt):
TyEL "7.30%", unemployment "0.89%", daily allowance 0.00 % "for income of less than €17,255". Yle 484/2012 2 §
(law/yleverolaki_484_2012_20261119.txt): "2,5 procent ... överstiger 15 150 euro", "inte överstiga 160 euro".
Employee aged 40, wages 47 123,45: TyEL 7,30 % = 3 440,01; unemployment 0,89 % = 419,40; paivaraha 0,88 % = 414,69;
contributions 4 274,10; net earned 47 123,45 - 750 = 46 373,45; taxable 46 373,45 - 4 274,10 = 42 099,35 (basic
deduction 0); state 2 780,80 + 2 014,00 + 2 268,75 + 33,25 % x 1 999,35 (664,78) = 7 728,33; municipal 5,30 % =
2 231,27; sairaanhoitomaksu 1,10 % = 463,09 (no 0,39 % part: taxable below the paivaraha base); work credit
3 430 - 2 % x 11 373,45 (227,47) = 3 202,53; with two children, sole guardian: 3 430 + 4 x 105 - 227,47 = 3 622,53. -/
-- provenance: statute (Asteikkolaki 1140/2025 1 §; TVL 95, 106, 125 § as amended by 1141/2025; VNA 1026/2025; Vero 2026 rates, via anchor B12 FI)
#guard FiTax26.tyelY FiTax26.yp2026 { wages := 4712345 } == 344001
#guard FiTax26.unemploymentY FiTax26.yp2026 { wages := 4712345 } == 41940
#guard FiTax26.dailyY FiTax26.yp2026 { wages := 4712345 } == 41469
#guard FiTax26.contributionsY FiTax26.yp2026 { wages := 4712345 } == 427410
#guard FiTax26.taxableY FiTax26.yp2026 { wages := 4712345 } == 4209935
#guard FiTax26.yp2026.sched.tax Rule.unitHalfUp 4209935 == 772833
#guard FiTax26.municipalTax { municipal := 530 } 4209935 == 223127
#guard FiTax26.medicalY FiTax26.yp2026 { wages := 4712345 } 4209935 == 46309
#guard FiTax26.workCreditY FiTax26.yp2026 { wages := 4712345 } == 320253
#guard FiTax26.workCreditY FiTax26.yp2026 { wages := 4712345, kids := 2, sole := true } == 362253
-- top band 37,5 %: taxable 61 234,57 = 11 053,55 + 37,5 % x 9 134,57 (3 425,46) = 14 479,01
#guard FiTax26.yp2026.sched.tax Rule.unitHalfUp 6123457 == 1447901
-- 106 §: basic deduction at 12 345,67: 4 265 - 18 % x 8 080,67 (1 454,52, the model rounds the reduction down) = 2 810,48
#guard FiTax26.basicDedY FiTax26.yp2026 1234567 == 281048
-- paivaraha: nothing at 17 254,99 of wages; 0,88 % x 17 300 = 152,24
#guard FiTax26.dailyY FiTax26.yp2026 { wages := 1725499 } == 0
#guard FiTax26.dailyY FiTax26.yp2026 { wages := 1730000 } == 15224
-- Yle 2,5 % above 15 150 of net earned income: wages 20 123,45 -> 19 373,45; 2,5 % x 4 223,45 = 105,59; cap 160
#guard FiTax26.yleY FiTax26.yp2026 { wages := 2012345 } == 10559
#guard FiTax26.yleY FiTax26.yp2026 { wages := 4712345 } == 16000
-- 100 §: pensioner aged 70, pension 31 234,56: 11 080 - (51 % x 11 420 = 5 824,20 + 19,6 % x 8 734,56 = 1 711,97)
-- = 3 543,83; before the basic deduction 27 690,73; 106 §: 4 265 - 18 % x 23 425,73 (4 216,63, rounded down) = 48,37;
-- taxable 27 642,36; sairaanhoitomaksu 1,10 % (304,07) + 0,39 % on all of it, no paivaraha base (107,81) = 411,88
#guard FiTax26.pensionDed26 { pension := 3123456, age := 70 } == 354383
#guard FiTax26.taxableY FiTax26.yp2026 { pension := 3123456, age := 70 } == 2764236
#guard FiTax26.medicalY FiTax26.yp2026 { pension := 3123456, age := 70 } 2764236 == 41188
-- 124 §: pension 71 234,56 (no pension deduction): 5,85 % x 11 234,56 = 657,22
#guard FiTax26.pensionSurtax26 { pension := 7123456, age := 70 } == 65722

end FiGlobal.Y2026
