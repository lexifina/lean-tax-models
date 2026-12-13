import IlGlobal.Model
import IlGlobal.Y2026.Pit.Basic
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Israel 2026: income tax and employee national / health insurance; employer national insurance (2200)

NI Law s. 334(a), 2026 reduced band: "מדרגת גבייה מופחתת" is indexed to the CPI in 2026-2028;
NII employee rates page (effective 2026-01-01): "7,703 ש"ח". The 2025 band is 7,522.
Source: https://www.btl.gov.il/Insurance/Rates/Pages/%d7%9c%d7%a2%d7%95%d7%91%d7%93%d7%99%d7%9d%20%d7%a9%d7%9b%d7%99%d7%a8%d7%99%d7%9d.aspx
Fetched 2026-11-26, SHA-256 db60958b1d712c6cbed053f6995d1591204a8845cfaf47559419ecd2a6c0fe1f.

The 1.x parameters carry no year: the 1.x model is copied to `Y2026/Pit` (namespace `IlTax26`, `pit_copy.py`) and the
2026 amounts patched there (`build/b3/il_patch26.py`, then the IL owner's `apply_band26.py` for the reduced band; research il.json pit and entry 2, A):
* NII tables from 1 January 2026: the s. 2 average wage for contributions is 13,769 (2025: 12,536); the
  reduced band is independently CPI-indexed under s. 334(a): 7,703 a month (7,522 in 2025). Basic amount 3 is
  10,382 (10,139), and the ceiling is 5 x 10,382 = 51,910 a month;
  child allowance 173 / 219 (169 / 214).
* National Health Insurance Law s. 14 (b) (1): 5.17 % above the band (5.16 % was January 2025 only).
* Tax schedule (sixth session, `il_patch26b.py`, research D2 correction, A): the Economic Efficiency Law 2026 (ס״ח 3511)
  s. 5 widens s. 121 from 1.1.2026: 20 % to 228,000, 31 % to 301,200 (other income 31 % to 301,200); 10 % / 14 % bands,
  47 % from 560,280, credit point 2,904 and surtax threshold 721,560 unchanged (frozen, s. 120ב (ה), B).
* Capital income and gains: the 2025 family stacks on the 2025 PIT; `capital26` stacks on `k26`. NI rates (לוח י׳, temporary order for 2025-2026) unchanged.
Builder 3. -/

namespace IlGlobal.Y2026
open TaxKernel TaxKernel.Global R5Common

def k26 : Country := { IlTax26.country with year := "2026" }

def evidence : String :=
  "ITO s. 121 bands from 1.1.2026 by the Economic Efficiency Law 2026 s. 5 (ס״ח 3511; 20 % to 228,000, 31 % to 301,200; A); credit point and surtax threshold frozen (s. 120ב (ה); B); NII 2026: reduced band 7,703, ceiling 5 x 10,382, child allowance 173 / 219, health 5.17 % all year (A); 1.x copy IlTax26 + build/b3/il_patch26.py + owners/IL/apply_band26.py"

def ilBand26 : Int := 7703 * 12
def ilCeil26 : Int := 5 * 10382 * 12

def social26 : Family :=
  { IlGlobal.social with
    run := fun _ g _ =>
      bandOn "דמי ביטוח לאומי – מעסיק (עד מדרגת הגבייה המופחתת)"
        "NI Law s. 337, 340, לוח י׳ (temporary 2025-2026): 5.55 − 1.04 = 4.51 % up to 7,703 a month from 2026-01-01 (s. 334(a); NII 2026 employee rates table)" 451 0 ilBand26 g
      ++ bandOn "דמי ביטוח לאומי – מעסיק (מעל מדרגת הגבייה המופחתת)"
        "NI Law לוח י׳ (temporary 2025-2026): 14.60 − 7.00 = 7.60 % above 7,703 a month, to 5 × 10,382 a month from 2026-01-01 (לוח י״א; NII table)" 760 ilBand26 ilCeil26 g }

/-- National Health Insurance Law 1994 s. 14 (e) (1)-(2), (4) (consolidated text and National Insurance Institute rates from
1 Jan 2026, btl.gov.il, read 3 Dec 2026): a person paid an old-age pension pays a fixed health insurance contribution,
deducted from the pension: 237 a month (single), 123 with income supplement (s. 14 (e) (1)), 340 for a couple (spouse
increment, or both spouses paid an old-age pension: charged once for the couple); and under (e) (4) none on other income.
Adults with ilOldAgePensionReceived true; ilIncomeSupplement true for (e) (1). The exemption of (e) (4) on wages and the
employee rates of a recipient who works are not applied here. -/
def nhiPensioner26 : Family :=
  { name := "2100 health insurance deducted from an old-age pension (NHI s. 14 (e))", covers := [.sscEmployee],
    run := fun _ g _ =>
      if g.entity == .company || g.year != 2026 then [] else
      let raws := (TaxKernel.K.«adults».arr g.household.raw).toList
      let recips := raws.zipIdx.filter fun (r, _) => TaxKernel.K.«ilOldAgePensionReceived».bool r false
      let couple := g.household.married && (recips.length == 2 || recips.any (fun (r, _) => TaxKernel.K.«ilSpouseIncrement».bool r false))
      (if couple then recips.take 1 else recips).map fun (r, i) =>
        let monthly : Int := if TaxKernel.K.«ilIncomeSupplement».bool r false then 123 else if couple then 340 else 237
        flatCharge .sscEmployee "דמי ביטוח בריאות מקצבת אזרח ותיק" (12 * monthly) (event := s!"adult {i + 1}")
          (level := .social) (statute := "National Health Insurance Law s. 14 (e) (1)-(2): fixed contribution deducted from the old-age pension; NII amounts from 1 Jan 2026: 237 single / 340 couple / 123 with income supplement a month") }

def socialFamilies26 : List Family := [social26, nhiPensioner26]

/- Employer, wages 120,000: 4.51 % x 92,436 = 4,168 and 7.60 % x 27,564 = 2,094 in 2026; 2025: 4,070 + 2,259. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ilBand26 == 92436 && ilCeil26 == 622920
#guard (social26.run [] { id := "t", household := { id := "t", adults := [{ wages := 120000 }] } } []).map (·.due) == [4168, 2094]
#guard (IlGlobal.social.run [] { id := "t", household := { id := "t", adults := [{ wages := 120000 }] } } []).map (·.due) == [4070, 2259]

/- Employee: below the 2025 band (5,000 a month) nothing moves; at 8,000 a month the 2026 band still takes more at the low rates than 2025; above the 2025 ceiling (60,000 a month) the higher 2026 ceiling takes more. -/
def hLo : HouseholdLine := { id := "a", adults := [{ age := 40, wages := 60000 }] }
def hMid : HouseholdLine := { id := "a", adults := [{ age := 40, wages := 96000 }] }
def hHi : HouseholdLine := { id := "a", adults := [{ age := 40, wages := 720000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hLo).employeeSocial = (IlTax.country.computeWith [] hLo).employeeSocial
#guard (k26.computeWith [] hLo).incomeTax = (IlTax.country.computeWith [] hLo).incomeTax
#guard (k26.computeWith [] hMid).employeeSocial < (IlTax.country.computeWith [] hMid).employeeSocial
#guard (k26.computeWith [] hHi).employeeSocial > (IlTax.country.computeWith [] hHi).employeeSocial

-- sixth session: the 2026 bands (Economic Efficiency Law 2026 s. 5); before credits
-- 228,000 exertion: 8,412 + 5,124 + 20 % x 107,280 = 34,992 (2025: 8,412 + 5,124 + 14,616 + 31 % x 34,200 = 38,754)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard IlTax26.exertionScale.tax Rule.unitHalfUp 228000 == 34992
#guard IlTax.exertionScale.tax Rule.unitHalfUp 228000 == 38754
-- 301,200: 31 % band to its top in 2026 (34,992 + 22,692); other income 31 % x 301,200 = 93,372
#guard IlTax26.exertionScale.tax Rule.unitHalfUp 301200 == 57684
#guard IlTax26.otherScale.tax Rule.unitHalfUp 301200 == 93372
#guard IlTax.otherScale.tax Rule.unitHalfUp 301200 > 93372
-- unchanged below 193,800 and above 560,280 by the same amount in both years' marginal rate (47 %)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard IlTax26.exertionScale.tax Rule.unitHalfUp 193800 == IlTax.exertionScale.tax Rule.unitHalfUp 193800
#guard IlTax26.exertionScale.tax Rule.unitHalfUp 700000 - IlTax26.exertionScale.tax Rule.unitHalfUp 600000 == 47000

/-- Capital income and gains stacked on the 2026 PIT (the 2025 family captured the 2025 PIT). -/
def pit26Of (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (k26.computeWith args c).toJson
/-- ITO s. 88: the real gain is the capital gain less the inflationary amount (the original price times the CPI rise from
acquisition to sale, `indexBp` = CPI at sale / CPI at acquisition); s. 91 (d): the inflationary amount accrued from 1994 is
exempt. A gain smaller than its inflationary amount is all inflationary (no real loss); a loss is kept as given. -/
def realGainIl (d : Disposal) : Int :=
  if d.indexBp > BP && d.gain > 0 then pos (d.gain - divR .down (pos d.cost * (d.indexBp - BP)) BP) else d.gain

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard realGainIl { kind := .listedShares, proceeds := 150000, cost := 100000, indexBp := 12000 } == 30000
#guard realGainIl { kind := .listedShares, proceeds := 110000, cost := 100000, indexBp := 12000 } == 0
#guard realGainIl { kind := .listedShares, proceeds := 150000, cost := 100000 } == 50000

def capital26 : Family :=
  { name := "Income tax on capital income and gains (routed)", covers := [],
    run := fun args g _ =>
      if g.entity == .company then [] else
      let a0 := routedAdd g
      let a := { a0 with capitalGains := pos (isum (g.disposals.map realGainIl)) }
      if a.capitalGains = 0 ∧ a.interest = 0 ∧ a.dividends = 0 ∧ a.rentalIncome = 0 then [] else
      [charge .pit "Income tax on capital income and gains (routed)" (a.capitalGains + a.interest + a.dividends + a.rentalIncome) id
        (fun _ => stackedTax (pit26Of args) g.household a) (event := "capital income (routed)")
        (statute := "Income Tax Ordinance s. 91, 125B as applied by the 1.x model (25 %); 2026: stacked on the 2026 income tax (s. 121 bands of the Economic Efficiency Law 2026); s. 88, 91 (d): a disposal giving the CPI factor is taxed on its real gain only")] }

end IlGlobal.Y2026

-- B6 statute tests: begin (shekels, 2026; expected values from the anchored NII amounts (IlGlobal/Anchors.lean); not the model's output)
/- National Health Insurance Law 1994 s. 14 (e) (1)-(2), NII amounts from 1 January 2026: a couple both paid an old-age
   pension pays 340 a month once: 4 080 a year; a single pensioner 237 a month: 2 844; with income supplement 123: 1 476.
   No pay, so the other 2026 social families charge nothing. -/
-- provenance: statute (NHI Law s. 14 (e) (1)-(2), via anchor anchor_IlGlobal_Y2026_nhiPensioner26)
#guard ((IlGlobal.Y2026.socialFamilies26.flatMap fun f => f.run [] { id := "t", year := 2026, household := { id := "t", married := true, adults := [{ age := 70 }, { age := 70 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("ilOldAgePensionReceived", Lean.Json.bool true)], Lean.Json.mkObj [("ilOldAgePensionReceived", Lean.Json.bool true)]])] } } []).map (·.due)).foldl (· + ·) 0 == 4080
#guard ((IlGlobal.Y2026.socialFamilies26.flatMap fun f => f.run [] { id := "t", year := 2026, household := { id := "t", adults := [{ age := 70 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("ilOldAgePensionReceived", Lean.Json.bool true)]])] } } []).map (·.due)).foldl (· + ·) 0 == 2844
#guard ((IlGlobal.Y2026.socialFamilies26.flatMap fun f => f.run [] { id := "t", year := 2026, household := { id := "t", adults := [{ age := 70 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("ilOldAgePensionReceived", Lean.Json.bool true), ("ilIncomeSupplement", Lean.Json.bool true)]])] } } []).map (·.due)).foldl (· + ·) 0 == 1476
-- B6 statute tests: end
