import TaxKernel.Global2

/-!
# LI 2: Verbrauchssteuern (Schweizer Recht, Zollvertrag) (5121), generated (2026-11-23)

Kind `per_unit`, input `basket`.
2025: Motor fuels: Zollvertrag Art. 1, 4; MinöStG Art. 3, 12e, 13; SR 641.613 Art. 1, 3, Stand am 1. Januar 2021. https://fedlex.data.admin.ch/eli/cc/2020/576/20210101
2026: Motor fuels: Zollvertrag Art. 1, 4; MinöStG Art. 3, 12e, 13; SR 641.613 Art. 1, 3, Stand am 1. Januar 2021. https://fedlex.data.admin.ch/eli/cc/2020/576/20210101
Parameters:
* mineral oil tax + surcharge, petrol: {'per': '0.7682'} (2025) -> {'per': '0.7682'} (2026); SR 641.613 Art. 1 Abs. 1, Zolltarif 2710.1211: die Mineralölsteuer: Fr. 453.— je 1000 Liter bei 15 °C; der Mineralölsteuerzuschlag: Fr. 315.20 je 1000 Liter bei 15 °C.
* mineral oil tax + surcharge, diesel: {'per': '0.7957'} (2025) -> {'per': '0.7957'} (2026); SR 641.613 Art. 1 Abs. 2, Zolltarif 2710.1912, 2710.1919 und 2710.2010: die Mineralölsteuer: Fr. 481.10 je 1000 Liter bei 15 °C; der Mineralölsteuerzuschlag: Fr. 314.60 je 1000 Liter bei 15 °C.
* tobacco tax, cigarettes: {'per': '0.11832', 'adv': '25', 'min': '0.2121'} (2025) -> {'per': '0.11832', 'adv': '25', 'min': '0.2121'} (2026); TStG Anhang 1
* alcohol tax, spirits: {'per': '29'} (2025) -> {'per': '29'} (2026); AlkG Art. 22; AlkV Art. 21

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace LiGlobal.F2Excise2
open TaxKernel TaxKernel.Global

def name : String := "5121 Verbrauchssteuern (Schweizer Recht, Zollvertrag) (F2)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def rules25 : List ExciseRule :=
  [{ good := .petrol, name := "mineral oil tax + surcharge, petrol", perUnitNum := 3841, perUnitDen := 5000, statute := "SR 641.613 Art. 1 Abs. 1, Zolltarif 2710.1211: die Mineralölsteuer: Fr. 453.— je 1000 Liter bei 15 °C; der Mineralölsteuerzuschlag: Fr. 315.20 je 1000 Liter bei 15 °C." },
   { good := .diesel, name := "mineral oil tax + surcharge, diesel", perUnitNum := 7957, perUnitDen := 10000, statute := "SR 641.613 Art. 1 Abs. 2, Zolltarif 2710.1912, 2710.1919 und 2710.2010: die Mineralölsteuer: Fr. 481.10 je 1000 Liter bei 15 °C; der Mineralölsteuerzuschlag: Fr. 314.60 je 1000 Liter bei 15 °C." },
   { good := .cigarettes, name := "tobacco tax, cigarettes", perUnitNum := 1479, perUnitDen := 12500, adValoremBp := 2500, minNum := 2121, minDen := 10000, valueBase := .retail, statute := "tobacco tax, cigarettes (Swiss MinöStG / TStG / AlkG under the 1923 customs treaty)" },
   { good := .spirits, name := "alcohol tax, spirits", perUnitNum := 29, perUnitDen := 1, onPureAlcohol := true, statute := "alcohol tax, spirits (Swiss MinöStG / TStG / AlkG under the 1923 customs treaty)" }]

def rules26 : List ExciseRule :=
  [{ good := .petrol, name := "mineral oil tax + surcharge, petrol", perUnitNum := 3841, perUnitDen := 5000, statute := "SR 641.613 Art. 1 Abs. 1, Zolltarif 2710.1211: die Mineralölsteuer: Fr. 453.— je 1000 Liter bei 15 °C; der Mineralölsteuerzuschlag: Fr. 315.20 je 1000 Liter bei 15 °C." },
   { good := .diesel, name := "mineral oil tax + surcharge, diesel", perUnitNum := 7957, perUnitDen := 10000, statute := "SR 641.613 Art. 1 Abs. 2, Zolltarif 2710.1912, 2710.1919 und 2710.2010: die Mineralölsteuer: Fr. 481.10 je 1000 Liter bei 15 °C; der Mineralölsteuerzuschlag: Fr. 314.60 je 1000 Liter bei 15 °C." },
   { good := .cigarettes, name := "tobacco tax, cigarettes", perUnitNum := 1479, perUnitDen := 12500, adValoremBp := 2500, minNum := 2121, minDen := 10000, valueBase := .retail, statute := "tobacco tax, cigarettes (Swiss MinöStG / TStG / AlkG under the 1923 customs treaty)" },
   { good := .spirits, name := "alcohol tax, spirits", perUnitNum := 29, perUnitDen := 1, onPureAlcohol := true, statute := "alcohol tax, spirits (Swiss MinöStG / TStG / AlkG under the 1923 customs treaty)" }]

/-- A line with neither an amount nor a quantity buys nothing. -/
def empty (s : Spend) : Bool := decide (s.amount ≤ 0) && decide (s.quantity ≤ 0)

/-- The input a rule reads that the line does not give (`none`: computed). -/
def lacks (e : ExciseRule) (s : Spend) (x : SpendX) : Option String :=
  if (e.perUnitNum != 0 || e.minNum != 0 || (e.perKgNum != 0 && e.mgPerUnit != 0)) && decide (s.quantity ≤ 0) then some "quantity"
  else if e.onPureAlcohol && decide (s.abvBp ≤ 0) then some "abvBp"
  else if e.perKgNum != 0 && e.mgPerUnit == 0 && decide (x.massG < 0) then some "massG"
  else none

/-- Sub-categories with rules of their own: a rule without a sub does not take their lines. -/
def excl : List (Good × String) := []

def sel (rules : List ExciseRule) (g : CanonGlobal) (s : Spend) (x : SpendX) : List ExciseRule :=
  (rules.filter fun e => e.appliesTo g.year s x && !empty s && (e.sub != "" || !(excl.contains (s.good, x.sub))))

/-- A line of such a sub-category that no rule takes (its strength is not in the table): listed, never charged. -/
def unmatched (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  (consumptionX g).zipIdx.filterMap fun ((s, x), i) =>
    if excl.contains (s.good, x.sub) && !empty s && (sel rules g s x).isEmpty then
      some ("5121 Verbrauchssteuern (Schweizer Recht, Zollvertrag): not computed: " ++ "\"consumption\"[" ++ toString i ++ "] (" ++ x.sub ++ ", " ++ toString s.abvBp ++ " bp vol): strength not in the table")
    else none

def charges (rules : List ExciseRule) (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s, x) =>
    ((sel rules g s x).filter fun e => (lacks e s x).isNone).map (·.toCharge g.year s x)

def lacking (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  ((consumptionX g).zipIdx.flatMap fun ((s, x), i) =>
    (sel rules g s x).filterMap fun e =>
      (lacks e s x).map fun k => "5121 " ++ e.name ++ ": not computed: input absent (\"consumption\"[" ++ toString i ++ "].\"" ++ k ++ "\")").eraseDups

def notesOf25 (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  lacking rules g ++ unmatched rules g
  ++ (if g.consumption.any (fun s => s.good == .beer) then ["5121 Verbrauchssteuern (Schweizer Recht, Zollvertrag): beer: CHF 16.88 / 25.32 / 33.76 per hl by original-gravity category (degrees Plato): not computed"] else [])

def notesOf26 (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  lacking rules g ++ unmatched rules g
  ++ (if g.consumption.any (fun s => s.good == .beer) then ["5121 Verbrauchssteuern (Schweizer Recht, Zollvertrag): beer: CHF 16.88 / 25.32 / 33.76 per hl by original-gravity category (degrees Plato): not computed"] else [])

def family25 : Family := { name := name, covers := [.excise], run := fun _ g _ => charges rules25 g }
def family26 : Family := { name := name, covers := [.excise], run := fun _ g _ => charges rules26 g }
def notes25 (g : CanonGlobal) : List String := notesOf25 rules25 g
def notes26 (g : CanonGlobal) : List String := notesOf26 rules26 g

#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":1000000,\"quantity\":1000000}]}") == [768]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"diesel\",\"amount\":1000000,\"quantity\":1000000}]}") == [795]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":1000000,\"quantity\":1000000}]}") == [250118]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":4000}]}") == [11600]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":1000000,\"quantity\":0}]}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":1000000,\"quantity\":0}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":0,\"quantity\":0}]}") == []
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":1000000,\"quantity\":1000000}]}") == [768]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"diesel\",\"amount\":1000000,\"quantity\":1000000}]}") == [795]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":1000000,\"quantity\":1000000}]}") == [250118]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":4000}]}") == [11600]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":1000000,\"quantity\":0}]}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":1000000,\"quantity\":0}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":0,\"quantity\":0}]}") == []
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []

end LiGlobal.F2Excise2
