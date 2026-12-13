import SlGlobal.Consumption
import TaxKernel.WellFormed

/-!
# Sierra Leone 2026: GST (5111) and excise (5121) after the Finance Act 2026 (builder B15)

Research `y2026/research/sl.json` entries 0 and 1 (reviewer R17, grade A): Finance Act 2026 (Act No. 1 of 2026, in operation
1 January 2026), read in full; the NRA Tax Laws page lists only the Finance Acts 2025 and 2026 for 2025-26.
* GST Act 2009 s. 14 (3) (b) 15 % not amended. FA 2026 s. 25 amends the Second Schedule (exempt supplies): (a) item 4
  water: supply of water including sachet water, excluding bottled or distilled water and industrial, commercial and
  high-end domestic use (the basket's household water stays exempt; high-end domestic use is not separable: flagged);
  (b) item 5 (printed matter: books and newspapers) is repealed and replaced by mini-grid renewable energy and solar home
  system parts: books and newspapers are taxable at 15 % from 1.1.2026.
* Excise Act 1982 First Schedule as replaced by FA 2026 s. 3: (a) cigarettes (24.02) NLe 3 per packet of 20 sticks (NLe 2.0
  in 2025); (c) petrol (27.10 B) NLe 5.0 and diesel (27.10 C) NLe 5.0 per litre (NLe 2.80 and 2.4 in 2025). Wine (22.04)
  untouched (FA 2024 rates).
-/

namespace SlGlobal.Y2026
open TaxKernel TaxKernel.Global

def vatX26 : Vat :=
  { SlGlobal.vatX with
    classOf := fun gd => match gd with
      | .water | .education | .health | .medicines | .transport | .petrol | .diesel | .financial => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vatX26_valid : TaxKernel.Global.Vat.wf vatX26 = true := by decide

def vat26 : Family := R4.vatFamily vatX26 "Goods and Services Tax Act 2009 s. 14 (3) (b) (15 %), Second Schedule items 4-10 as amended by the Finance Act 2026 s. 25 (books and newspapers no longer exempt from 1.1.2026; water item 4 replaced)"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vatX26.embedded { good := .books, amount := 11500 } == 1500
#guard vatX26.embedded { good := .newspapers, amount := 11500 } == 1500
#guard SlGlobal.vatX.embedded { good := .books, amount := 11500 } == 0
#guard vatX26.embedded { good := .water, amount := 10000 } == 0
#guard vatX26.embedded { good := .other, amount := 11500 } == 1500

def fa26 : String := "Excise Act 1982 First Schedule as replaced by the Finance Act 2026 s. 3"

def accises26 : List R4.Exc :=
  (SlGlobal.accises.filter fun e => e.good == .wine)
  ++ [ { good := .petrol, name := "Excise petrol", perUnitNum := 5000, perUnitDen := 1000, vatBp := 1500, statute := fa26 ++ " (c), 27.10 B: NLe 5.0 per litre" },
       { good := .diesel, name := "Excise diesel", perUnitNum := 5000, perUnitDen := 1000, vatBp := 1500, statute := fa26 ++ " (c), 27.10 C: NLe 5.0 per litre" },
       { good := .cigarettes, name := "Excise cigarettes", perUnitNum := 150, perUnitDen := 1000, vatBp := 1500, statute := fa26 ++ " (a), 24.02: NLe 3 per packet of 20 sticks" } ]

-- provenance: statute (GST Act 2009 s. 14 (3) (b) "in any other case, 15 per cent.": GST on the excised goods 15 %)
#guard accises26.all (·.vatBp == 1500) && accises26.length > 3

def excise26 : Family := R4.exciseFamily "Excise duty" accises26

def ex (xs : List R4.Exc) (s : Spend) : List Int := (R4.exciseCharges xs [s] []).map (·.due)
-- every changed value: 10 l of petrol NLe 50 (2025: 28); 10 l of diesel NLe 50 (2025: 24); 20 cigarettes NLe 3 (2025: 2)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ex accises26 { good := .petrol, amount := 1000000, quantity := 10000 } == [50]
#guard ex SlGlobal.accises { good := .petrol, amount := 1000000, quantity := 10000 } == [28]
#guard ex accises26 { good := .diesel, amount := 1000000, quantity := 10000 } == [50]
#guard ex SlGlobal.accises { good := .diesel, amount := 1000000, quantity := 10000 } == [24]
#guard ex accises26 { good := .cigarettes, amount := 1000000, quantity := 20000 } == [3]
#guard ex SlGlobal.accises { good := .cigarettes, amount := 1000000, quantity := 20000 } == [2]
-- wine unchanged
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ex accises26 { good := .wine, amount := 10000, quantity := 1000, abvBp := 1200 } == ex SlGlobal.accises { good := .wine, amount := 10000, quantity := 1000, abvBp := 1200 }

def consumptionNotes26 (g : CanonGlobal) : List String :=
  SlGlobal.consumptionNotes g
  ++ (if g.consumption.any (fun s => s.good == .water) then ["GST Second Schedule item 4 (FA 2026 s. 25 (a)): water exempt including sachet water, excluding bottled or distilled water and industrial, commercial and high-end domestic use: the basket's water is taken as exempt (high-end domestic use not separable)"] else [])
  ++ (if g.consumption.isEmpty then [] else ["Excise FA 2026 s. 3: kerosene NLe 2.0, fuel oil NLe 7.40, lubricating oils NLe 4.00 per litre, cement NLe 10 per 50 kg and the other tobacco lines (24.01-24.04) not computed (no basket line or not separable)"])

end SlGlobal.Y2026
