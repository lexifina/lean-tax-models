import RuGlobal.Sub
import TaxKernel.Global2

/-! Federal Russia: explicit product exclusions from reduced consumer VAT.
Code164(2)(3): «за исключением ... рекламного или эротического характера».
Source/version/hash/condition register: owners/RU/PRINTED_MATTER_VAT_SOURCE.md.
The subcategory states the statutory product character; advertising presence alone
is insufficient. Existing basket rounding and all other classifications are retained. -/
namespace RuGlobal.PrintedMatterVat
open TaxKernel TaxKernel.Global

def excluded (g : CanonGlobal) (sx : Spend × SpendX) : Bool :=
  (g.year == 2025 || g.year == 2026) &&
  (sx.1.good == .books || sx.1.good == .newspapers) &&
  (RuGlobal.RuSub.ofText sx.2.sub == RuGlobal.RuSub.«advertising» || RuGlobal.RuSub.ofText sx.2.sub == RuGlobal.RuSub.«erotic»)

def delta (v : Vat) (g : CanonGlobal) : Int :=
  isum ((consumptionX g).map fun sx =>
    if excluded g sx then v.embedded { sx.1 with good := .other } - v.embedded sx.1 else 0)

def basketCharge (v : Vat) (g : CanonGlobal) (statute : String) : Charge :=
  let original := v.basketCharge g.consumption statute
  let extra := delta v g
  if extra == 0 then original else
  { original with
    gross := original.gross + extra
    due := original.due + extra
    statute := original.statute ++ "; НК РФ ст.164(2)(3),(3): explicitly advertising or erotic printed publications use the ordinary standard rate; existing per-record basket presentation retained" }

def notes (v : Vat) (g : CanonGlobal) : List String :=
  if delta v g == 0 then [] else
  ["5111 printed publications: explicit sub=advertising or erotic is the statutory product character, not mere advertising presence. The consumer basket uses the year's ordinary standard rate for these records. Other reduced-rate eligibility, supplier status, business supplies and invoice/period rounding are not newly certified."]

end RuGlobal.PrintedMatterVat
