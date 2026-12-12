import ClGlobal.Consumption
import ClGlobal.Y2026.PitLine
import TaxKernel.WellFormed

/-!
# CL 2026: impuestos específicos y adicionales (5121) and IVA (5111) (builder 5, errata reviewer L cl 2, 4, 5)

DL 825 arts. 42-43 and Ley 18.502 identical in the LeyChile versions 2025-07-01 and 2026-11-22 (reviewer L, A). The
specific fuel taxes are in UTM "según su valor vigente al momento de la determinación del impuesto": the 2026 UTM of
SII (Jan 69.751 .. Dec 72.802, `ClTax26.utm`, read for the 2026 PIT) day-weighted over 2026 as the 2025 family does:
Σ days × UTM = 25.968.637. Tabaco (DL 828, entry 3; reviewer R7, A; builder B8): arts. 4, 5 unchanged since Ley 20.899 (8.2.2016); the cigarette
specific part (0,0010304240 UTM) at the same 2026 day-weighted UTM (errata cl 3: 25.968.637). The IVA family is
rebuilt only so that the fuel base nets the 2026 specific tax (IVA itself unchanged, as the 2026 `.same` evidence).
-/

namespace ClGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global ClGlobal AmerCommon ClGlobal.Consumption

def days26 : List Int := [31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
def utmDays26 : Int := isum ((days26.zip ClTax26.utm).map fun (d, u) => d * u)

def ev26 : String := "; 2026: DL 825 arts. 42-43 and Ley 18.502 identical in the LeyChile versions 2025-07-01 and 2026-11-22 (errata reviewer L cl 2, 4, 5)"
def gasolina26 : ExLine :=
  { gasolina with num := 6 * utmDays26, statute := "Ley 18.502 art. 6 (6 UTM/m3 at the UTM of the month of sale; undated: 2026 day-weighted SII UTM; fixed component only)" ++ ev26 }
def diesel26 : ExLine :=
  { diesel with num := 15 * utmDays26, statute := "Ley 18.502 art. 6 (1,5 UTM/m3 per the SII guide; UTM of the month of sale, undated: 2026 day-weighted SII UTM; fixed component only)" ++ ev26 }
def lines26 : List ExLine :=
  [gasolina26, diesel26] ++ (lines.drop 2).map fun l => { l with statute := l.statute ++ ev26 }

def ivaBasket26 (sp : List Spend) : List Spend :=
  sp.map fun s => if s.good == .petrol then { s with amount := s.amount - gasolina26.specific s }
    else if s.good == .diesel then { s with amount := s.amount - diesel26.specific s } else s
def ivaStatute26 : String := ivaStatute ++ "; 2026: SII indirect-taxes page (Nov 2026): IVA 19 % since 1.10.2003 (official, B: DL 825 not diffed)"

def vatF26 : Family :=
  { vatF with
    run := fun _ g _ =>
      (if g.consumption.isEmpty then [] else
        [{ iva.basketCharge (ivaBasket26 g.consumption) ivaStatute26 with base := isum (g.consumption.map (·.amount)) }])
      ++ (if g.entity == .company && !g.company.sales.isEmpty then [iva.businessCharge g.company ("DL 825 art. 14, 20, 23" ++ ivaStatute26.drop ivaStatute.length)] else []) }

def evTab26 : String := "; 2026: DL 828 (idNorma 6372) LeyChile version 2026-11-22 \"Ultima Version\", in force since 8.2.2016 (Ley 20.899), no 2024-26 amendment; SII 2026 UTM (reviewer R7, A)"
def tabaco26 : Excise :=
  { rates := tabaco.rates.map fun r =>
      if r.good == .cigarettes then
        { r with perUnitNum := utmDays26 * 10304240,
                 statute := "DL 828 art. 4 (0,0010304240 UTM per cigarette at the UTM of the month, undated: 2026 day-weighted + 30 % of the retail price)" ++ evTab26 }
      else { r with statute := r.statute ++ evTab26 } }

-- provenance: property (well-formedness of the parameter record)
theorem tabaco26_valid : TaxKernel.Global.Excise.wf tabaco26 = true := by decide

def exciseF26 : Family :=
  { exciseF with run := fun _ g _ => exciseCharges lines26 g.consumption ++ tabaco26.charges g.consumption }

/-- Tabaco is computed for 2026 since builder B8 (CL 3): no 2026 note. -/
def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard utmDays26 == 25968637
#guard lines26.length == lines.length
-- 1.000 cigarettes sold at 300.000: specific 1.000 x 0,0010304240 x 25.968.637 / 365 = 73311 (2025: 70735), + 30 % = 90.000
#guard (tabaco26.rates.head?.map (·.duty { good := .cigarettes, amount := 300000, quantity := 1000000 })) == some 163311
#guard (tabaco.rates.head?.map (·.duty { good := .cigarettes, amount := 300000, quantity := 1000000 })) == some 160735
-- tabaco elaborado 59,7 % unchanged
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (tabaco26.rates.map (·.duty { good := .tobaccoOther, amount := 100000 })) == (tabaco.rates.map (·.duty { good := .tobaccoOther, amount := 100000 }))
#guard (exciseF26.run [] { id := "h", household := { id := "h" }, consumption := [{ good := .cigarettes, amount := 300000, quantity := 1000000 }] } []).map (·.due) == [163311]
-- 1.000 litres of petrol: 6 × 25.968.637 / 365 = 426.881,70 -> 426.881 (2025: 411.884)
#guard gasolina26.specific { good := .petrol, amount := 1500000, quantity := 1000000 } == 426881
#guard gasolina.specific { good := .petrol, amount := 1500000, quantity := 1000000 } == 411884
-- 1.000 litres of diesel: 1,5 × 25.968.637 / 365 = 106.720,43 -> 106.720 (2025: 102.971)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard diesel26.specific { good := .diesel, amount := 1000000, quantity := 1000000 } == 106720
#guard diesel.specific { good := .diesel, amount := 1000000, quantity := 1000000 } == 102971

end ClGlobal.Y2026.Consumption
