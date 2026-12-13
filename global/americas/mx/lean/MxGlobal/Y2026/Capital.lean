import MxGlobal.Capital
import MxGlobal.Y2026.PitLine

/-!
# Mexico 2026: 1100 capital income and gains on the 2026 PIT (builder 5, errata H3 mx 0 and 1)

The 2025 families stack on the 2025 1.x model (`pitOf`, `MxTax.tarifa152Y`). For 2026 the LISR articles are unchanged
(LISR not reformed between DOF 01-04-2024 and DOF 13-11-2026, whose decree is in force from 1.1.2027 (Cámara de Diputados reform list; errata H3 mx, research mx 1, 2, 6, 7)), but the
art. 152 tarifa they apply is the 2026 one (Anexo 8 RMF 2026, the 2026 PIT copy `MxTax26`, B): the stacked family
(entry 0) and art. 120 (entry 1) are rebuilt on `pitOf26` and `MxTax26`; the 10 % of art. 129 (entry 2) is `.same`.
-/

namespace MxGlobal.Y2026.Capital
open TaxKernel TaxKernel.Global AmerCommon MxGlobal MxGlobal.Capital

/-- The 2026 income tax of a household (for stacking). -/
def pitOf26 (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (MxGlobal.Y2026.pitLine26 args c.raw)

def capF26 : Family :=
  { stackFamily pitOf26 "2026 PIT (MxTax26: LISR arts. 96/152 tarifas 2026, Anexo 8 RMF 2026, B) on household interest, dividends, rentalIncome, capitalGains (stackedTax)" with name := capF.name }

/-- Art. 120 fr. III a) with the 2026 tarifa of art. 152 (`MxTax26`, tax year 2026). -/
def nonAccCents26 (c' : HouseholdLine) (p : Nat) (n : Int) : Int :=
  let pin := (MxTax26.personsOf { c' with year := 2026 }).getD p default
  let o := MxTax26.personTax pin
  let b := o.acumulables - o.ppr
  if b ≤ 0 then 0 else divR .halfUp (MxTax26.cts n * MxTax26.tarifaTicks (MxTax26.tarifa152Y pin.wage.yr) b) (BP * b)

def reF26raw : Family :=
  { name := "1100 ISR enajenación de inmuebles (LISR arts. 120, 121, 124)", covers := [.pit],
    run := fun args g _ =>
      let ps := reParts g
      if g.entity == .company || ps.isEmpty || !regimeOk g.household then [] else
      let c := g.household
      let c' := StackField.selfEmployment.addAll c (ps.map fun (p, a, _) => (p, a))
      [flatCharge .pit "ISR enajenación de inmuebles: parte acumulable (art. 120 fr. I-II)" (pitOf26 args c' - pitOf26 args c)
         (base := isum (ps.map (·.2.1))) (event := "real estate sales") (statute := "LISR (DOF 11-12-2013, última reforma DOF 01-04-2024) art. 120 fr. I-II: \"La ganancia se dividirá entre el número de años transcurridos entre la fecha de adquisición y la de enajenación, sin exceder de 20 años\"; the result \"se sumará a los demás ingresos acumulables del año\"; art. 121 (deducciones; inmuebles: costo actualizado cuando menos 10 % del monto de la enajenación), art. 124 fr. I-II (terreno 20 %, construcción menos 3 % anual, mínimo 20 %); tarifa art. 152 (1.x model)")]
      ++ ps.map fun (p, _, n) =>
        flatCharge .pit "ISR enajenación de inmuebles: parte no acumulable (art. 120 fr. III a)" (MxTax.cffPesos (nonAccCents26 c' p n))
          (base := n) (event := s!"person {p + 1}") (statute := "LISR art. 120 fr. III and inciso a): \"La parte de la ganancia no acumulable se multiplicará por la tasa\" = the art. 152 tarifa on all ingresos acumulables of the year less the deductions other than art. 151 fr. I-III, divided by that amount") }

def reF26 : Family :=
  { reF26raw with run := fun a g p => (reF26raw.run a g p).map fun ch =>
      { ch with statute := ch.statute ++ "; 2026: LISR not reformed between DOF 01-04-2024 and DOF 13-11-2026, whose decree is in force from 1.1.2027 (Cámara de Diputados reform list; errata H3 mx, research mx 1, 2, 6, 7); the art. 152 tarifa 2026 (Anexo 8 RMF 2026, B) through the 2026 PIT" } }

/-- Guard household parsed from JSON (the 2026 PIT reads the line's JSON): one adult aged 40, wages `w`. -/
def hj (w : Nat) : HouseholdLine := match parseCanon (MxGlobal.Y2026.hh w) with | .ok c => c | .error _ => default
def gj (w : Nat) : CanonGlobal := { gx with household := hj w }
def gi (w : Nat) : CanonGlobal := { gj w with disposals := [], incomes := [{ kind := .interest, amount := 300000 }] }
-- Art. 120 on the 2025 guard building (gain 2,240,000, 10 years): annual base 224,000.
-- DOF 28-12-2025 Anexo 8 C.II: "210,403.70 424,353.97 22,282.14 21.36".
-- 22,282.14 + 21.36 % x (224,000 - 210,403.70) = 25,186.30968 -> 25,186;
-- fr. III a): 25,186.30968 / 224,000 x 2,016,000 = 226,676.78712 -> 226,677.
-- Original source, hash and independent decimal derivation: owners/MX/ANNUAL_TARIFF_INPUT_C29.json.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (reF26.run [] (gj 0) []).map (·.due) == [25186, 226677]
#guard (reF.run [] (gj 0) []).map (·.due) == [27830, 250474]
#guard (reF26.run [] (gj 400000) []).map (·.due) == [52045, 370463]
#guard (reF.run [] (gj 400000) []).map (·.due) == [54507, 388525]
-- 300,000 of interest stacked on the 2026 PIT: 41,420 without wages, 71,597 over 400,000 of wages (2025: 44,064, 77,307)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (capF26.run [] (gi 0) []).map (·.due) == [41420]
#guard (capF.run [] (gi 0) []).map (·.due) == [44064]
#guard (capF26.run [] (gi 400000) []).map (·.due) == [71597]
#guard (capF.run [] (gi 400000) []).map (·.due) == [77307]
#guard (capF26.run [] { id := "g", household := hj 0 } []).length == 0
#guard capF26.name == capF.name && reF26.name == reF.name

end MxGlobal.Y2026.Capital
