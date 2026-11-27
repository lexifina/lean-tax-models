import TaxKernel.Global2

/-!
# NI 3: Impuesto Selectivo al Consumo (5121), generated (2026-11-23)

Kind `per_unit`, input `basket`. Spec: Alcohol: MHCP AM 007-2024 and 011-2025. Other components: (2026-11-23): PwC WWTS Nicaragua corporate other taxes, reviewed 16.7.2025 (copy of 15.12.2025) and 4.8.2026.
2025: AM 007-2024, segundo: La cuota de C$62.00 (sesenta y dos córdobas netos) por cada litro de alcohol será aplicada a partir del 1 de enero de 2025. Tobacco:; ad valorem rates not computed.
2026: AM 011-2025, segundo: La cuota de C$64.00 (sesenta y cuatro córdobas netos) por cada litro de alcohol será aplicada a partir del 1 de enero de 2026. Tobacco:; ad valorem rates not computed.
Parameters:
* ISC specific charge on alcoholic beverages, wine and beer (NIO per absolute litre of alcohol): 62 (2025) -> 64 (2026, from 2026-01-01); Ley 822 art. 151; MHCP
* ISC specific charge on alcoholic beverages, wine and beer (NIO per absolute litre of alcohol) [wine]: 62 (2025) -> 64 (2026, from 2026-01-01); Ley 822 art. 151; MHCP
* ISC specific charge on alcoholic beverages, wine and beer (NIO per absolute litre of alcohol) [beer]: 62 (2025) -> 64 (2026, from 2026-01-01); Ley 822 art. 151; MHCP
* ISC specific charge on cigarettes (NIO per thousand): 3842 (2025) -> 3842 (2026); Ley 822 (Ley de Concertación Tributaria), additional specific ISC charges of Ley 987
* ISC specific charge on cigars and rolling tobacco (NIO per kg): 2562 (2025) -> 2562 (2026); Ley 822 (Ley de Concertación Tributaria), additional specific ISC charges of Ley 987

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace NiGlobal.F2Excise3
open TaxKernel TaxKernel.Global

def name : String := "5121 Impuesto Selectivo al Consumo (F2)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def rules25 : List ExciseRule :=
  [{ good := .spirits, name := "ISC cargo específico: bebidas alcohólicas", perUnitNum := 62, perUnitDen := 1, onPureAlcohol := true, statute := "Ley 822 art. 151; MHCP AM 007-2024, segundo: La cuota de C$62.00 (sesenta y dos córdobas netos) por cada litro de alcohol será aplicada a partir del 1 de enero de 2025." },
   { good := .wine, name := "ISC cargo específico: vinos", perUnitNum := 62, perUnitDen := 1, onPureAlcohol := true, statute := "Ley 822 art. 151; MHCP AM 007-2024, segundo: La cuota de C$62.00 (sesenta y dos córdobas netos) por cada litro de alcohol será aplicada a partir del 1 de enero de 2025." },
   { good := .beer, name := "ISC cargo específico: cervezas", perUnitNum := 62, perUnitDen := 1, onPureAlcohol := true, statute := "Ley 822 art. 151; MHCP AM 007-2024, segundo: La cuota de C$62.00 (sesenta y dos córdobas netos) por cada litro de alcohol será aplicada a partir del 1 de enero de 2025." },
   { good := .cigarettes, name := "ISC cargo específico: cigarrillos", perUnitNum := 1921, perUnitDen := 500, statute := "Ley 822 (Ley de Concertación Tributaria), additional specific ISC charges of Ley 987: NIO 3842 per thousand cigarettes (2025; PwC WWTS Nicaragua corporate other taxes, reviewed 16.7.2025 (copy of 15.12.2025) and 4.8.2026)" },
   { good := .tobaccoOther, name := "ISC cargo específico: puros y tabaco", perKgNum := 2562, perKgDen := 1, statute := "Ley 822 (Ley de Concertación Tributaria), additional specific ISC charges of Ley 987: NIO 2562 per kg (2025; PwC WWTS Nicaragua corporate other taxes, reviewed 16.7.2025 (copy of 15.12.2025) and 4.8.2026)" }]

def rules26 : List ExciseRule :=
  [{ good := .spirits, name := "ISC cargo específico: bebidas alcohólicas", perUnitNum := 64, perUnitDen := 1, onPureAlcohol := true, statute := "Ley 822 art. 151; MHCP AM 011-2025, segundo: La cuota de C$64.00 (sesenta y cuatro córdobas netos) por cada litro de alcohol será aplicada a partir del 1 de enero de 2026." },
   { good := .wine, name := "ISC cargo específico: vinos", perUnitNum := 64, perUnitDen := 1, onPureAlcohol := true, statute := "Ley 822 art. 151; MHCP AM 011-2025, segundo: La cuota de C$64.00 (sesenta y cuatro córdobas netos) por cada litro de alcohol será aplicada a partir del 1 de enero de 2026." },
   { good := .beer, name := "ISC cargo específico: cervezas", perUnitNum := 64, perUnitDen := 1, onPureAlcohol := true, statute := "Ley 822 art. 151; MHCP AM 011-2025, segundo: La cuota de C$64.00 (sesenta y cuatro córdobas netos) por cada litro de alcohol será aplicada a partir del 1 de enero de 2026." },
   { good := .cigarettes, name := "ISC cargo específico: cigarrillos", perUnitNum := 1921, perUnitDen := 500, statute := "Ley 822 (Ley de Concertación Tributaria), additional specific ISC charges of Ley 987: NIO 3842 per thousand cigarettes (2025; PwC WWTS Nicaragua corporate other taxes, reviewed 16.7.2025 (copy of 15.12.2025) and 4.8.2026)" },
   { good := .tobaccoOther, name := "ISC cargo específico: puros y tabaco", perKgNum := 2562, perKgDen := 1, statute := "Ley 822 (Ley de Concertación Tributaria), additional specific ISC charges of Ley 987: NIO 2562 per kg (2025; PwC WWTS Nicaragua corporate other taxes, reviewed 16.7.2025 (copy of 15.12.2025) and 4.8.2026)" }]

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
      some ("5121 Impuesto Selectivo al Consumo: not computed: " ++ "\"consumption\"[" ++ toString i ++ "] (" ++ x.sub ++ ", " ++ toString s.abvBp ++ " bp vol): strength not in the table")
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
  ++ (if g.consumption.any (fun s => s.good == .spirits || s.good == .wine || s.good == .beer || s.good == .nonAlcoholic) then ["5121 Impuesto Selectivo al Consumo: The ad valorem ISC is not computed (Ley 822 arts. 150–151, tariff annexes); specific charges are separate."] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes || s.good == .tobaccoOther) then ["5121 Impuesto Selectivo al Consumo: Tobacco IECT: the annual amount used has not been verified for this year (Ley 822 arts. 187–191)."] else [])
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel) then ["5121 Impuesto Selectivo al Consumo: The separate fuel duty (IECC, Ley 822 art. 195) is not computed."] else [])

def notesOf26 (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  lacking rules g ++ unmatched rules g
  ++ (if g.consumption.any (fun s => s.good == .spirits || s.good == .wine || s.good == .beer || s.good == .nonAlcoholic) then ["5121 Impuesto Selectivo al Consumo: The ad valorem ISC is not computed (Ley 822 arts. 150–151, tariff annexes); specific charges are separate."] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes || s.good == .tobaccoOther) then ["5121 Impuesto Selectivo al Consumo: Tobacco IECT: the annual amount used has not been verified for this year (Ley 822 arts. 187–191)."] else [])
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel) then ["5121 Impuesto Selectivo al Consumo: The separate fuel duty (IECC, Ley 822 art. 195) is not computed."] else [])

def family25 : Family := { name := name, covers := [.excise], run := fun _ g _ => charges rules25 g }
def family26 : Family := { name := name, covers := [.excise], run := fun _ g _ => charges rules26 g }
def notes25 (g : CanonGlobal) : List String := notesOf25 rules25 g
def notes26 (g : CanonGlobal) : List String := notesOf26 rules26 g

#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":4000}]}") == [24800]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"wine\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":1200}]}") == [7440]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":500}]}") == [3100]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":1000000,\"quantity\":1000000}]}") == [3842]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000,\"massG\":10000}]}") == [25620]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":0,\"abvBp\":4000}]}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":0,\"abvBp\":4000}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":0,\"quantity\":0}]}") == []
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":4000}]}") == [25600]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"wine\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":1200}]}") == [7680]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":500}]}") == [3200]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":1000000,\"quantity\":1000000}]}") == [3842]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000,\"massG\":10000}]}") == [25620]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":0,\"abvBp\":4000}]}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":0,\"abvBp\":4000}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":0,\"quantity\":0}]}") == []
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []

end NiGlobal.F2Excise3
