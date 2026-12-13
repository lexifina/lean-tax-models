import GwGlobal.Model
import TaxKernel.WellFormed

/-!
# Guinea-Bissau 2026: IVA, the Imposto Profissional line and the IDPC after the OGE 2026 (builder B15)

Research `y2026/research/gw.json` entry 0 and pit (reviewer R17, grade B: the published copy of the Lei do Orçamento 2026,
Ministério das Finanças, December 2025, leaves the law number and date blank).
* OGE 2026 art. 11 amends the Código do IVA (Lei 4/2022): art. 18 n. 1 adds a 15 % rate for supplies of electricity and
  water; Anexo I (10 %) is rewritten: cereals, rice, flours, pasta, bread, meat, fish, milk and dairy, eggs, oils, fresh
  fruit and vegetables, seasonings, spring and mineral water, honey, salt, sugar, soap, soft drinks and juices, school
  materials, newspapers, passenger transport, restaurant, hotel and tourism services, and others. Basket classes: food,
  non-alcoholic drinks, newspapers, transport, restaurants and hotels at 10 % (food and transport are mixed classes:
  flagged); electricity and water 15 %; the 19 % standard rate and the exemptions unchanged.
* OGE 2026 art. 12 creates the imposto de democracia e participação cidadã (IDPC), levied with the Imposto Profissional
  on income subject to withholding, as fixed monthly amounts by income band (employees and self-employed: XOF 500 to
  41,667; 1,000 to 83,333; 2,000 to 208,333; 4,000 to 300,000; 6,000 to 400,500; 10,000 to 750,000; 15,000 to 1,100,000;
  17,000 to 1,500,000; 20,000 above; pensions 500 / 1,000 / 2,000 / 3,000 / 5,000 to 200,500 / 500,000 / 1,000,000 /
  1,500,000 / above); it replaces the Imposto de Democracia of Lei 1/2021 art. 14 (not modelled in 2025). Nationals abroad
  (XOF 1,000-4,000) are not in the input.
* The CIP art. 27 table the 1.x model applies is not amended (1 % to 20 %); OGE 2026 art. 13 widens CIP art. 1
  (allowances above stated amounts are employment income; no allowance input: listed), art. 14 adds art. 27-A
  (autonomous taxation of expenses: not modelled).
-/

namespace GwGlobal.Y2026
open TaxKernel TaxKernel.Global

def vatX26 : Vat :=
  { GwGlobal.vatX with
    reduced2 := 1500,
    classOf := fun gd => match gd with
      | .medicines | .health | .education | .gas | .financial | .insurance | .rent => .exempt
      | .electricity | .water => .reduced2
      | .food | .nonAlcoholic | .newspapers | .transport | .restaurants | .hotels => .reduced
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vatX26_valid : TaxKernel.Global.Vat.wf vatX26 = true := by decide

def vat26 : Family := R4.vatFamily vatX26 "Código do IVA (Lei n.º 4/2022) art. 18.º n.º 1 as amended by the Lei do Orçamento 2026 art. 11 (19 %; 15 % electricity and water; 10 % for the goods and services of Anexo I as rewritten), art. 15.º n.º 1 (isenções)"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vatX26.embedded { good := .electricity, amount := 11500 } == 1500
#guard GwGlobal.vatX.embedded { good := .electricity, amount := 11900 } == 1900
#guard vatX26.embedded { good := .food, amount := 11000 } == 1000
#guard GwGlobal.vatX.embedded { good := .food, amount := 11900 } == 1900
#guard vatX26.embedded { good := .clothing, amount := 11900 } == 1900
#guard vatX26.embedded { good := .rent, amount := 11900 } == 0

/-- OGE 2026 art. 12 n. 3: the monthly IDPC of employees and the self-employed by monthly income. -/
def idpcMonth (m : Int) : Int :=
  if m ≤ 41667 then 500 else if m ≤ 83333 then 1000 else if m ≤ 208333 then 2000 else if m ≤ 300000 then 4000
  else if m ≤ 400500 then 6000 else if m ≤ 750000 then 10000 else if m ≤ 1100000 then 15000
  else if m ≤ 1500000 then 17000 else 20000

/-- The monthly IDPC on pensions. -/
def idpcPensionMonth (m : Int) : Int :=
  if m ≤ 200500 then 500 else if m ≤ 500000 then 1000 else if m ≤ 1000000 then 2000 else if m ≤ 1500000 then 3000 else 5000

def idpcStatute : String := "Lei do Orçamento 2026 art. 12 n. 3-4: imposto de democracia e participação cidadã, fixed monthly amounts by income band, liquidated with the Imposto Profissional (replaces the Imposto de Democracia of Lei 1/2021 art. 14)"

/-- One charge per adult and income source (wages, self-employment, pension), 12 monthly amounts (income spread evenly). -/
def idpcF : Family :=
  { name := "1100 Imposto de democracia e participação cidadã (IDPC)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      (g.household.adults.zipIdx.flatMap fun (a, i) =>
        (if a.wages > 0 then [flatCharge .pit "Imposto de democracia e participação cidadã (IDPC)" (12 * idpcMonth (a.wages / 12))
            (event := s!"adult {i + 1} wages") (bearer := .withheld) (statute := idpcStatute) (base := a.wages)] else [])
        ++ (if a.selfEmployment > 0 then [flatCharge .pit "Imposto de democracia e participação cidadã (IDPC)" (12 * idpcMonth (a.selfEmployment / 12))
            (event := s!"adult {i + 1} self-employment") (statute := idpcStatute) (base := a.selfEmployment)] else [])
        ++ (if a.pension > 0 then [flatCharge .pit "Imposto de democracia e participação cidadã (IDPC)" (12 * idpcPensionMonth (a.pension / 12))
            (event := s!"adult {i + 1} pension") (bearer := .withheld) (statute := idpcStatute) (base := a.pension)] else [])) }

def gI (ws : List Adult) : CanonGlobal := { id := "t", household := { id := "t", adults := ws } }
-- monthly wage 250,000 (3,000,000 a year): 4,000 a month = 48,000; 40,000 a month: 6,000; band edges 41,667 / 41,668
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (idpcF.run [] (gI [{ wages := 3000000 }]) []).map (·.due) == [48000]
#guard (idpcF.run [] (gI [{ wages := 480000 }]) []).map (·.due) == [6000]
#guard idpcMonth 41667 == 500 && idpcMonth 41668 == 1000 && idpcMonth 1500001 == 20000
#guard (idpcF.run [] (gI [{ pension := 1200000 }]) []).map (·.due) == [6000]
#guard (idpcF.run [] (gI [{}]) []).isEmpty

/-- The 1.x Imposto Profissional unchanged (CIP art. 27 table), with its Imposto de Democracia note replaced. -/
def democNote1x : String := "Imposto de Democracia (Lei 1/2021 art. 14, levied with the IP): text not reached"
def out26 (c : HouseholdLine) : Out :=
  let o := GwTax.out c
  { o with unsupported := o.unsupported.map (fun u => if u == democNote1x then "Imposto de Democracia replaced from 2026 by the IDPC (Lei do Orçamento 2026 art. 12): computed as its own 1100 charge" else u)
      ++ ["Lei do Orçamento 2026 art. 13 (CIP art. 1: family, meal and housing allowances and per diems above stated amounts are employment income, capped at 15 % of gross monthly pay) and art. 14 (CIP art. 27-A autonomous taxation): no allowance input, not modelled"] }

def k26 : Country := { GwTax.country with compute := out26, computeWith := fun _ c => out26 c }

def pitEvidence26 : String :=
  "CIP (Decreto 23/83) art. 27 monthly table (1 % to 20 %) not amended by the Lei do Orçamento 2026 (Ministério das Finanças, December 2025; arts. 13-14 amend art. 1 and add art. 27-A only); the IDPC (art. 12) is computed as its own charge (research gw pit, reviewer R17, B; builder B15)"

def hh (w : Int) : HouseholdLine := { id := "t", adults := [{ wages := w }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [hh 0, hh 1200000, hh 6000000, hh 30000000].all fun c => (out26 c).incomeTax == (GwTax.out c).incomeTax

end GwGlobal.Y2026
