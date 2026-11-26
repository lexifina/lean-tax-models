import IlGlobal.Model
import IlGlobal.Y2026.Pit.Basic

/-! # Israel 2026: income tax and employee national / health insurance; employer national insurance (2200)

The 1.x parameters carry no year: the 1.x model is copied to `Y2026/Pit` (namespace `IlTax26`, `pit_copy.py`) and the
2026 amounts patched there (each marked `-- Y2026`; pit and entry 2):
* NII tables from 1 January 2026: the s. 2 average wage for contributions 13,769 (2025: 12,536), so the reduced-rate
  band (60 %) is 8,261 a month (7,522); basic amount 3 = 10,382 (10,139), ceiling 5 x 10,382 = 51,910 a month;
  child allowance 173 / 219 (169 / 214).
* National Health Insurance Law s. 14 (b) (1): 5.17 % above the band (5.16 % was January 2025 only).
* Tax schedule (sixth session, `il_patch26b.py`, correction): the Economic Efficiency Law 2026 (ס״ח 3511)
  s. 5 widens s. 121 from 1.1.2026: 20 % to 228,000, 31 % to 301,200 (other income 31 % to 301,200); 10 % / 14 % bands,
  47 % from 560,280, credit point 2,904 and surtax threshold 721,560 unchanged (frozen, s. 120ב (ה), B).
* Capital income and gains: the 2025 family stacks on the 2025 PIT; `capital26` stacks on `k26`. NI rates (לוח י׳, temporary order for 2025-2026) unchanged.
-/

namespace IlGlobal.Y2026
open TaxKernel TaxKernel.Global R5Common

def k26 : Country := { IlTax26.country with year := "2026" }

def evidence : String :=
  "ITO s. 121 bands from 1.1.2026 by the Economic Efficiency Law 2026 s. 5 (ס״ח 3511; 20 % to 228,000, 31 % to 301,200; A); credit point and surtax threshold frozen (s. 120ב (ה); B); NII 2026: reduced band 8,261, ceiling 5 x 10,382, child allowance 173 / 219, health 5.17 % all year (A); 1.x copy IlTax26 +"

def ilBand26 : Int := 8261 * 12
def ilCeil26 : Int := 5 * 10382 * 12

def social26 : Family :=
  { IlGlobal.social with
    run := fun _ g _ =>
      bandOn "דמי ביטוח לאומי – מעסיק (עד מדרגת הגבייה המופחתת)"
        "NI Law s. 337, 340, לוח י׳ (temporary 2025-2026): 5.55 − 1.04 = 4.51 % up to 8,261 a month from 2026-01-01 (s. 334(a); NII table: 60 % of 13,769)" 451 0 ilBand26 g
      ++ bandOn "דמי ביטוח לאומי – מעסיק (מעל מדרגת הגבייה המופחתת)"
        "NI Law לוח י׳ (temporary 2025-2026): 14.60 − 7.00 = 7.60 % above 8,261 a month, to 5 × 10,382 a month from 2026-01-01 (לוח י״א; NII table)" 760 ilBand26 ilCeil26 g }

def socialFamilies26 : List Family := [social26]

/- Employer, wages 120,000: 4.51 % x 99,132 = 4,470 and 7.60 % x 20,868 = 1,585 in 2026; 2025: 4,070 + 2,259. -/
#guard ilBand26 == 99132 && ilCeil26 == 622920
#guard (social26.run [] { id := "t", household := { id := "t", adults := [{ wages := 120000 }] } } []).map (·.due) == [4470, 1585]
#guard (IlGlobal.social.run [] { id := "t", household := { id := "t", adults := [{ wages := 120000 }] } } []).map (·.due) == [4070, 2259]

/- Employee: below the 2025 band (5,000 a month) nothing moves; between the bands (8,000 a month) the 2026 band takes
more at the low rates; above the 2025 ceiling (60,000 a month) the higher 2026 ceiling takes more. -/
def hLo : Canon := { id := "a", adults := [{ age := 40, wages := 60000 }] }
def hMid : Canon := { id := "a", adults := [{ age := 40, wages := 96000 }] }
def hHi : Canon := { id := "a", adults := [{ age := 40, wages := 720000 }] }
#guard (k26.computeWith [] hLo).employeeSocial = (IlTax.country.computeWith [] hLo).employeeSocial
#guard (k26.computeWith [] hLo).incomeTax = (IlTax.country.computeWith [] hLo).incomeTax
#guard (k26.computeWith [] hMid).employeeSocial < (IlTax.country.computeWith [] hMid).employeeSocial
#guard (k26.computeWith [] hHi).employeeSocial > (IlTax.country.computeWith [] hHi).employeeSocial

-- sixth session: the 2026 bands (Economic Efficiency Law 2026 s. 5); before credits
-- 228,000 exertion: 8,412 + 5,124 + 20 % x 107,280 = 34,992 (2025: 8,412 + 5,124 + 14,616 + 31 % x 34,200 = 38,754)
#guard IlTax26.exertionScale.tax Rule.unitHalfUp 228000 == 34992
#guard IlTax.exertionScale.tax Rule.unitHalfUp 228000 == 38754
-- 301,200: 31 % band to its top in 2026 (34,992 + 22,692); other income 31 % x 301,200 = 93,372
#guard IlTax26.exertionScale.tax Rule.unitHalfUp 301200 == 57684
#guard IlTax26.otherScale.tax Rule.unitHalfUp 301200 == 93372
#guard IlTax.otherScale.tax Rule.unitHalfUp 301200 > 93372
-- unchanged below 193,800 and above 560,280 by the same amount in both years' marginal rate (47 %)
#guard IlTax26.exertionScale.tax Rule.unitHalfUp 193800 == IlTax.exertionScale.tax Rule.unitHalfUp 193800
#guard IlTax26.exertionScale.tax Rule.unitHalfUp 700000 - IlTax26.exertionScale.tax Rule.unitHalfUp 600000 == 47000

/-- Capital income and gains stacked on the 2026 PIT (the 2025 family captured the 2025 PIT). -/
def pit26Of (args : List String) (c : Canon) : Int := jsonIncomeTax (k26.computeWith args c).toJson
def capital26 : Family :=
  stackedCapital pit26Of "Income tax on capital income and gains (routed)" "Income Tax Ordinance s. 91, 125B as applied by the 1.x model (25 %); 2026: stacked on the 2026 income tax (s. 121 bands of the Economic Efficiency Law 2026)"

end IlGlobal.Y2026
