import TaxKernel.Global2

/-!
# MD 2: Accize (Codul fiscal Titlul IV) (5121), generated (2026-11-23)

Kind `table_by_class`, input `basket`. Codul fiscal consolidated text of 20.11.2026, Titlul IV anexa 1 printing the 2024, 2025 and 2026 columns.
2025: Codul fiscal Titlul IV anexa 1, 2025 column (consolidated text of 20.11.2026, screened article by article for the amendments in force 2025-2027): beer 3,05 lei/l; spirits 132,27 lei/l of absolute alcohol; cigarettes with filter 1081,43 lei per 1 000 + 13 %, at least 1450,48 lei; heated tobacco 1384,55 lei per 1 000; e-liquids 3094,50 lei/l; fine-cut tobacco 1680,70 lei/kg; petrol 8837,49 and diesel 3718,64 lei/t; LPG 4144 lei/t; cider 1,80 lei/l
2026: Codul fiscal Titlul IV anexa 1, 2026 column (calendar of Legea 212/2023; consolidated text of 20.11.2026): cigarettes 1189,57 lei per 1 000 + 13 %, at least 1595,53 lei; heated tobacco 1453,78; e-liquids 3558,68 lei/l; fine-cut tobacco 1848 lei/kg; petrol 9456,12 and diesel 3978,95 lei/t; cider 2,00 lei/l; beer, spirits and LPG unchanged
Parameters:
* beer (2203) per litre: 3,05 (2025) -> 3,05 (2026); Codul fiscal Titlul IV anexa nr. 1
* spirits and ethyl alcohol (2207, 2208) per litre of absolute alcohol: 132,27 (2025) -> 132,27 (2026); Codul fiscal Titlul IV anexa nr. 1
* cigarettes with filter (240220) per 1 000 + ad valorem, minimum: {'per': '1081,43', 'adv': '13', 'min': '1450,48'} (2025) -> {'per': '1189,57', 'adv': '13', 'min': '1595,53'} (2026, from 2026-01-01); Codul fiscal Titlul IV anexa nr. 1 poz. 240220
* heated-tobacco sticks (ex. 2404) per 1 000: 1384,55 (2025) -> 1453,78 (2026, from 2026-01-01); Codul fiscal Titlul IV anexa nr. 1 poz. ex. 2404
* e-cigarette liquids (ex. 2404, 240412000) per litre: 3094,50 (2025) -> 3558,68 (2026, from 2026-01-01); Codul fiscal Titlul IV anexa nr. 1
* fine-cut tobacco for rolling (ex. 240319) per kg: 1680,70 (2025) -> 1848 (2026, from 2026-01-01); Codul fiscal Titlul IV anexa nr. 1
* petrol and light oils (271012110-271019290) per tonne: 8837,49 (2025) -> 9456,12 (2026, from 2026-01-01); Codul fiscal Titlul IV anexa nr. 1
* diesel (271019310-271019480, 271020110-271020190) per tonne: 3718,64 (2025) -> 3978,95 (2026, from 2026-01-01); Codul fiscal Titlul IV anexa nr. 1
* LPG (propane, butane) per tonne: 4144 (2025) -> 4144 (2026); Codul fiscal Titlul IV anexa nr. 1
* cider of apples and pears per litre: 1,80 (2025) -> 2,00 (2026, from 2026-01-01); Codul fiscal Titlul IV anexa nr. 1

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace MdGlobal.F1Excise2
open TaxKernel TaxKernel.Global

def name : String := "5121 Accize (Codul fiscal Titlul IV) (F1)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def rules25 : List ExciseRule :=
  [{ good := .beer, name := "Accize (bere)", perUnitNum := 61, perUnitDen := 20, statute := "Codul fiscal Titlul IV anexa nr. 1: beer (2203) per litre, 2025 column (consolidated text of 20.11.2026)" },
   { good := .spirits, name := "Accize (alcool etilic)", perUnitNum := 13227, perUnitDen := 100, onPureAlcohol := true, statute := "Codul fiscal Titlul IV anexa nr. 1: spirits and ethyl alcohol (2207, 2208) per litre of absolute alcohol, 2025 column (consolidated text of 20.11.2026)" },
   { good := .cigarettes, name := "Accize (țigarete cu filtru)", perUnitNum := 108143, perUnitDen := 100000, adValoremBp := 1300, minNum := 18131, minDen := 12500, valueBase := .retail, statute := "Codul fiscal Titlul IV anexa nr. 1: cigarettes with filter (240220) per 1 000 + ad valorem, minimum, 2025 column (consolidated text of 20.11.2026)" },
   { good := .tobaccoOther, name := "Accize (tutun încălzit)", sub := "heatedTobacco", perUnitNum := 27691, perUnitDen := 20000, statute := "Codul fiscal Titlul IV anexa nr. 1: heated-tobacco sticks (ex. 2404) per 1 000, 2025 column (consolidated text of 20.11.2026)" },
   { good := .tobaccoOther, name := "Accize (lichide pentru țigarete electronice)", sub := "eLiquid", perUnitNum := 6189, perUnitDen := 2, statute := "Codul fiscal Titlul IV anexa nr. 1: e-cigarette liquids (ex. 2404, 240412000) per litre, 2025 column (consolidated text of 20.11.2026)" },
   { good := .tobaccoOther, name := "Accize (tutun pentru rulat)", sub := "fineCut", perKgNum := 16807, perKgDen := 10, statute := "Codul fiscal Titlul IV anexa nr. 1: fine-cut tobacco for rolling (ex. 240319) per kg, 2025 column (consolidated text of 20.11.2026)" },
   { good := .petrol, name := "Accize (benzină)", perKgNum := 883749, perKgDen := 100000, statute := "Codul fiscal Titlul IV anexa nr. 1: petrol and light oils (271012110-271019290) per tonne, 2025 column (consolidated text of 20.11.2026)" },
   { good := .diesel, name := "Accize (motorină)", perKgNum := 46483, perKgDen := 12500, statute := "Codul fiscal Titlul IV anexa nr. 1: diesel (271019310-271019480, 271020110-271020190) per tonne, 2025 column (consolidated text of 20.11.2026)" },
   { good := .gas, name := "Accize (gaz lichefiat)", sub := "lpg", perKgNum := 518, perKgDen := 125, statute := "Codul fiscal Titlul IV anexa nr. 1: LPG (propane, butane) per tonne, 2025 column (consolidated text of 20.11.2026)" },
   { good := .wine, name := "Accize (cidru)", sub := "cider", perUnitNum := 9, perUnitDen := 5, statute := "Codul fiscal Titlul IV anexa nr. 1: cider of apples and pears per litre, 2025 column (consolidated text of 20.11.2026)" }]

def rules26 : List ExciseRule :=
  [{ good := .beer, name := "Accize (bere)", perUnitNum := 61, perUnitDen := 20, statute := "Codul fiscal Titlul IV anexa nr. 1: beer (2203) per litre, 2025 column (consolidated text of 20.11.2026)" },
   { good := .spirits, name := "Accize (alcool etilic)", perUnitNum := 13227, perUnitDen := 100, onPureAlcohol := true, statute := "Codul fiscal Titlul IV anexa nr. 1: spirits and ethyl alcohol (2207, 2208) per litre of absolute alcohol, 2025 column (consolidated text of 20.11.2026)" },
   { good := .cigarettes, name := "Accize (țigarete cu filtru)", perUnitNum := 118957, perUnitDen := 100000, adValoremBp := 1300, minNum := 159553, minDen := 100000, valueBase := .retail, statute := "Codul fiscal Titlul IV anexa nr. 1: cigarettes with filter (240220) per 1 000 + ad valorem, minimum, 2026 column (Legea nr. 212 din 20.07.2023 (calendar 2024-2026); consolidated text of 20.11.2026)" },
   { good := .tobaccoOther, name := "Accize (tutun încălzit)", sub := "heatedTobacco", perUnitNum := 72689, perUnitDen := 50000, statute := "Codul fiscal Titlul IV anexa nr. 1: heated-tobacco sticks (ex. 2404) per 1 000, 2026 column (Legea nr. 212 din 20.07.2023 (calendar 2024-2026); consolidated text of 20.11.2026)" },
   { good := .tobaccoOther, name := "Accize (lichide pentru țigarete electronice)", sub := "eLiquid", perUnitNum := 88967, perUnitDen := 25, statute := "Codul fiscal Titlul IV anexa nr. 1: e-cigarette liquids (ex. 2404, 240412000) per litre, 2026 column (Legea nr. 212 din 20.07.2023 (calendar 2024-2026); consolidated text of 20.11.2026)" },
   { good := .tobaccoOther, name := "Accize (tutun pentru rulat)", sub := "fineCut", perKgNum := 1848, perKgDen := 1, statute := "Codul fiscal Titlul IV anexa nr. 1: fine-cut tobacco for rolling (ex. 240319) per kg, 2026 column (Legea nr. 212 din 20.07.2023 (calendar 2024-2026); consolidated text of 20.11.2026)" },
   { good := .petrol, name := "Accize (benzină)", perKgNum := 236403, perKgDen := 25000, statute := "Codul fiscal Titlul IV anexa nr. 1: petrol and light oils (271012110-271019290) per tonne, 2026 column (Legea nr. 212 din 20.07.2023 (calendar 2024-2026); consolidated text of 20.11.2026)" },
   { good := .diesel, name := "Accize (motorină)", perKgNum := 79579, perKgDen := 20000, statute := "Codul fiscal Titlul IV anexa nr. 1: diesel (271019310-271019480, 271020110-271020190) per tonne, 2026 column (Legea nr. 212 din 20.07.2023 (calendar 2024-2026); consolidated text of 20.11.2026)" },
   { good := .gas, name := "Accize (gaz lichefiat)", sub := "lpg", perKgNum := 518, perKgDen := 125, statute := "Codul fiscal Titlul IV anexa nr. 1: LPG (propane, butane) per tonne, 2025 column (consolidated text of 20.11.2026)" },
   { good := .wine, name := "Accize (cidru)", sub := "cider", perUnitNum := 2, perUnitDen := 1, statute := "Codul fiscal Titlul IV anexa nr. 1: cider of apples and pears per litre, 2026 column (Legea nr. 212 din 20.07.2023 (calendar 2024-2026); consolidated text of 20.11.2026)" }]

/-- A line with neither an amount nor a quantity buys nothing. -/
def empty (s : Spend) : Bool := decide (s.amount ≤ 0) && decide (s.quantity ≤ 0)

/-- The input a rule reads that the line does not give (`none`: computed). -/
def lacks (e : ExciseRule) (s : Spend) (x : SpendX) : Option String :=
  if (e.perUnitNum != 0 || e.minNum != 0 || (e.perKgNum != 0 && e.mgPerUnit != 0)) && decide (s.quantity ≤ 0) then some "quantity"
  else if e.onPureAlcohol && decide (s.abvBp ≤ 0) then some "abvBp"
  else if e.perKgNum != 0 && e.mgPerUnit == 0 && decide (x.massG < 0) then some "massG"
  else none

def charges (rules : List ExciseRule) (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s, x) =>
    (rules.filter fun e => e.appliesTo g.year s x && !empty s && (lacks e s x).isNone).map (·.toCharge g.year s x)

def lacking (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  ((consumptionX g).zipIdx.flatMap fun ((s, x), i) =>
    (rules.filter fun e => e.appliesTo g.year s x && !empty s).filterMap fun e =>
      (lacks e s x).map fun k => "5121 " ++ e.name ++ ": not computed: input absent (\"consumption\"[" ++ toString i ++ "].\"" ++ k ++ "\")").eraseDups

def notesOf (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  lacking rules g
  ++ (if g.consumption.any (fun s => s.good == .tobaccoOther) then ["5121 Accize (Codul fiscal Titlul IV): other tobacco is computed only with \"sub\" heatedTobacco, eLiquid or fineCut (cigars, pipe tobacco and other kinds not read)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .wine) then ["5121 Accize (Codul fiscal Titlul IV): only cider (\"sub\": \"cider\") is computed: the duty on wine (anexa 1) was not read"] else [])

def family25 : Family := { name := name, covers := [.excise], run := fun _ g _ => charges rules25 g }
def family26 : Family := { name := name, covers := [.excise], run := fun _ g _ => charges rules26 g }
def notes25 (g : CanonGlobal) : List String := notesOf rules25 g
def notes26 (g : CanonGlobal) : List String := notesOf rules26 g

#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"amount\":300,\"quantity\":10000,\"good\":\"beer\"}]}") == [30]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"amount\":200,\"quantity\":1000,\"abvBp\":4000,\"good\":\"spirits\"}]}") == [52]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"amount\":3000,\"quantity\":1000000,\"good\":\"cigarettes\"}]}") == [1471]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"amount\":2000,\"quantity\":1000000,\"good\":\"tobaccoOther\",\"sub\":\"heatedTobacco\"}]}") == [1384]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"amount\":10000,\"quantity\":1000,\"good\":\"tobaccoOther\",\"sub\":\"eLiquid\"}]}") == [3094]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"amount\":3000,\"quantity\":0,\"massG\":1000,\"good\":\"tobaccoOther\",\"sub\":\"fineCut\"}]}") == [1680]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"amount\":30000,\"quantity\":1340000,\"massG\":1000000,\"good\":\"petrol\"}]}") == [8837]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"amount\":28000,\"quantity\":1190000,\"massG\":1000000,\"good\":\"diesel\"}]}") == [3718]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"amount\":15000,\"quantity\":0,\"massG\":1000000,\"good\":\"gas\",\"sub\":\"lpg\"}]}") == [4144]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"amount\":400,\"quantity\":10000,\"good\":\"wine\",\"sub\":\"cider\"}]}") == [18]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"amount\":300,\"quantity\":0,\"good\":\"beer\"}]}") == []
#guard (notes25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"amount\":300,\"quantity\":0,\"good\":\"beer\"}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":0,\"quantity\":0}]}") == []
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"amount\":300,\"quantity\":10000,\"good\":\"beer\"}]}") == [30]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"amount\":200,\"quantity\":1000,\"abvBp\":4000,\"good\":\"spirits\"}]}") == [52]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"amount\":3000,\"quantity\":1000000,\"good\":\"cigarettes\"}]}") == [1595]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"amount\":2000,\"quantity\":1000000,\"good\":\"tobaccoOther\",\"sub\":\"heatedTobacco\"}]}") == [1453]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"amount\":10000,\"quantity\":1000,\"good\":\"tobaccoOther\",\"sub\":\"eLiquid\"}]}") == [3558]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"amount\":3000,\"quantity\":0,\"massG\":1000,\"good\":\"tobaccoOther\",\"sub\":\"fineCut\"}]}") == [1848]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"amount\":30000,\"quantity\":1340000,\"massG\":1000000,\"good\":\"petrol\"}]}") == [9456]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"amount\":28000,\"quantity\":1190000,\"massG\":1000000,\"good\":\"diesel\"}]}") == [3978]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"amount\":15000,\"quantity\":0,\"massG\":1000000,\"good\":\"gas\",\"sub\":\"lpg\"}]}") == [4144]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"amount\":400,\"quantity\":10000,\"good\":\"wine\",\"sub\":\"cider\"}]}") == [20]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"amount\":300,\"quantity\":0,\"good\":\"beer\"}]}") == []
#guard (notes26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"amount\":300,\"quantity\":0,\"good\":\"beer\"}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":0,\"quantity\":0}]}") == []
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []

end MdGlobal.F1Excise2
