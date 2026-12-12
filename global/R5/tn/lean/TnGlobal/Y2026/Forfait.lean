import TnGlobal.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Tunisia 2026: the optional estimated income tax of small traders (Code IRPP/IS art. 44 ter, LF 2026 art. 91)

Source: Loi n° 2025-17 du 12 décembre 2025 portant loi de finances pour l'année 2026, JORT n° 148, art. 91 (Arabic official
text, held exchange/law/TN/tn_lf2026_115725_adj31.pdf): a paragraph added to art. 44 ter: those whose annual
turnover does not exceed 100.000 dinars, who make no imports, are not in wholesale trade, BNC or intermediation, and were
not moved to the real regime after an audit "يمكنهم دفع ضريبة تقديرية اختيارية سنويا" by category of the declared turnover:
"4000 دينار للصنف الأول الذي أنجز رقم معاملات في حدود 50000 دينار" and "5000 دينار للصنف الثاني الذي أنجز رقم معاملات بين
50001 إلى 100000 دينار"; those established in rural areas and villages pay half; the tax is liberatory for the declared
turnover. As written a turnover above 50.000 and below 50.001 dinars falls in neither category: no forfait (note).

Inputs (household): `tnForfaitOptionnel` (the election), `tnForfaitTurnover` (dinars, may carry millimes), `tnRural`,
and the exclusions `tnImports`, `tnWholesale`, `tnBnc`, `tnRealRegimeAfterAudit`. The business income under the forfait is
liberatory: it is not entered as `selfEmployment`. Absent: every line unchanged.
-/

namespace TnGlobal.Y2026.Forfait
open TaxKernel TaxKernel.Global

/-- The household object of the line. -/
def hj (g : CanonGlobal) : Lean.Json := g.household.raw

/-- A number in millimes (thousandths of a dinar), exact for up to three decimals. -/
def millimes (j : Lean.Json) (k : String) : Int :=
  match j.getObjVal? k with
  | .ok (.num n) =>
    let d : Int := (10 : Int) ^ n.exponent
    (2 * n.mantissa * 1000 + d) / (2 * d)
  | _ => 0

def elected (g : CanonGlobal) : Bool := g.entity != .company && TaxKernel.K.«tnForfaitOptionnel».bool (hj g)

def excluded (g : CanonGlobal) : Bool :=
  let j := hj g
  TaxKernel.K.«tnImports».bool j || TaxKernel.K.«tnWholesale».bool j || TaxKernel.K.«tnBnc».bool j || TaxKernel.K.«tnRealRegimeAfterAudit».bool j

/-- The forfait in dinars (0: no category). -/
def amount (g : CanonGlobal) : Int :=
  let t := millimes (hj g) "tnForfaitTurnover"
  let full : Int := if t ≤ 50000000 then 4000 else if 50001000 ≤ t && t ≤ 100000000 then 5000 else 0
  if TaxKernel.K.«tnRural».bool (hj g) then full / 2 else full

def family : Family :=
  { name := "1100 impôt forfaitaire optionnel (art. 44 ter, LF 2026 art. 91)", covers := [.pit],
    run := fun _ g _ => if !elected g || excluded g || amount g == 0 then [] else
      [flatCharge .pit "Impôt forfaitaire optionnel (art. 44 ter)" (amount g) (bearer := .entity)
        (statute := "Code IRPP/IS art. 44 ter as completed by LF 2026 (loi 2025-17) art. 91: 4.000 dinars up to 50.000 of turnover, 5.000 from 50.001 to 100.000, half in rural areas; liberatory")
        (base := millimes (hj g) "tnForfaitTurnover" / 1000)] }

def unsupported (g : CanonGlobal) : List String :=
  if !elected g then [] else
  if excluded g then ["1100 art. 44 ter forfait not applied: imports, wholesale, BNC or intermediation, or the real regime after an audit (LF 2026 art. 91)"]
  else if amount g == 0 then ["1100 art. 44 ter forfait not applied: the turnover is above 100.000 dinars or between 50.000 and 50.001 dinars, which neither category covers as written (LF 2026 art. 91)"]
  else ["1100 art. 44 ter forfait: the business income under it is liberatory and is not entered as selfEmployment"]

end TnGlobal.Y2026.Forfait
