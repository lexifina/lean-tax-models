import ClGlobal.Capital
import ClGlobal.Y2026.Pit
import ClGlobal.FamilyIds

/-!
# Chile 2026: 1100 mayor valor (builder 5, y2026 S3)

LIR arts. 17 N° 8 and 107 are identical in the LeyChile versions of 2025-07-01 and 2026-11-22 (errata reviewer L cl 0, A;
pending changes are dated 2027 and 2029). The 2025 family (`ClGlobal/Capital.lean`) reads three 2025 values, replaced
here for gains of 2026:
* the global complementario on which gains are stacked: the 2026 PIT copy (`ClTax26`, UTM / UTA of SII 2026);
* 10 UTA (art. 17 N° 8 a) vi)): UTA of December 2026 = 72.802 × 12 = 873.624 (SII, `ClTax26.utaDec`, A);
* 8.000 UF (art. 17 N° 8 b) ii)): "el valor de la unidad de fomento que corresponda al último día del ejercicio en que
  tuvo lugar la enajenación" = UF of 31-12-2026, not published by 22-11-2026 (SII uf2026.htm lists UF to 9-12-2026):
  the UF of 9-12-2026, 41.501,94, stands for it (B).
-/

namespace ClGlobal.Y2026.Capital
open TaxKernel TaxKernel.Global ClGlobal ClGlobal.Capital

/-- The income tax of the 2026 PIT copy (as `ClGlobal.pitOf` for the 1.x model). -/
def pitOf26 (args : List String) (c : HouseholdLine) : Int :=
  let o := ClTax26.country.computeWith args c
  o.incomeTax + sumInts (o.surtaxes.map (·.2)) + o.localIncomeTax

/-- UF standing for 31-12-2026, centavos: UF of 9-12-2026 (SII uf2026.htm, the last value published by 22-11-2026). -/
def ufDec31C26 : Int := 4150194
def ufToPesos26 (uf : Int) : Int := divR .down (uf * ufDec31C26) 100
/-- UTA of December 2026 (SII: UTM 72.802 × 12). -/
def uta26 : Int := ClTax26.utaDec

/-- art. 17 N° 8 a) vi): the year's other gains are not income when they do not exceed 10 UTA. -/
def othersTaxable26 (others : Int) : Int := if others ≤ 10 * uta26 then 0 else others
/-- art. 17 N° 8 b) ii): real estate held > 1 year, the part above 8.000 UF. -/
def excess26 (reLong : Int) : Int := pos (reLong - ufToPesos26 8000)

def gains26 (args : List String) (g : CanonGlobal) : GainsResult :=
  let ds := g.disposals
  let reLong := pos (isum ((ds.filter fun d => d.kind.isRealEstate && decide (d.heldMonths > 12)).map gainOf))
  let reShort := pos (isum ((ds.filter fun d => d.kind.isRealEstate && decide (d.heldMonths ≤ 12)).map gainOf))
  let others := isum ((ds.filter fun d => !d.kind.isRealEstate && !isListed107 d).map gainOf)
  let excess := excess26 reLong
  let gcIncome := othersTaxable26 others + reShort
  let st (x : Int) : Int := stackedTax (pitOf26 args) g.household { rentalIncome := x }
  { reLong, excess, sole10 := divR .down (1000 * excess) BP, gcOnExcess := st (gcIncome + excess) - st gcIncome,
    gcIncome, gcTax := st gcIncome,
    listed := pos (isum ((ds.filter isListed107).map gainOf)) }

def ev26 : String := "; 2026: LIR arts. 17 N° 8, 107 unchanged (LeyChile 2025-07-01 vs 2026-11-22, A); 10 UTA of 873.624, 8.000 UF at the UF of 9.12.2026 (41.501,94) for 31.12.2026 (B); global complementario of the 2026 PIT copy"

def capitalGains26 : Family :=
  { name := "1100 mayor valor", id := some ClGlobal.FamilyIds.fam1100MayorValor, covers := [],
    run := fun args g _ =>
      if g.entity == .company || g.disposals.isEmpty then [] else
      let r := gains26 args g
      let electSole := decide (r.sole10 ≤ r.gcOnExcess)
      [charge .pit (if electSole then "Impuesto único sustitutivo 10 % (bienes raíces)" else "Global complementario (bienes raíces, exceso)")
         r.reLong (fun x => pos (x - ufToPesos26 8000)) (fun _ => if electSole then r.sole10 else r.gcOnExcess)
         (event := "real estate held > 1 year")
         (statute := "LIR art. 17 N° 8 b) ii)-iii): 8.000 UF exempt; excess: 10 % or global complementario, the seller's election (cheaper taken)" ++ ev26),
       (charge .pit "Global complementario (mayor valor)" r.gcIncome id (fun _ => r.gcTax) (event := "other gains")
         (statute := "LIR art. 17 N° 8 a) vi) (≤ 10 UTA exempt), b) iv) (real estate held ≤ 1 year): stacked on the 1.x global complementario" ++ ev26)).withId ClGlobal.Capital.gcOtherGainsId,
       charge .pit "Impuesto único art. 107" r.listed id (fun x => divR .down (1000 * x) BP) (event := "listed shares")
         (statute := "LIR art. 107 N° 1 (Ley 21.420): 10 %" ++ ev26)] }

def families : List Family := [capitalGains26]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.disposals.any (fun d => d.kind.isRealEstate && decide (d.heldMonths > 12)) then
    ["1100 2026: the UF of 31.12.2026 (8.000 UF limit) was not published by 22.11.2026; the UF of 9.12.2026 (41.501,94) stands for it"]
  else []

-- 2026 values, and the same cases on the 2025 values
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard uta26 == 873624
#guard 10 * uta26 == 8736240 && 10 * ClGlobal.uta == 8345040
#guard othersTaxable26 8736240 == 0 && othersTaxable26 8736241 == 8736241
-- 8 500 000 pesos of other gains: above 10 UTA of 2025, not above 10 UTA of 2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard othersTaxable26 8500000 == 0 && decide (8500000 > 10 * ClGlobal.uta)
#guard ufToPesos26 8000 == 332015520 && ClGlobal.ufToPesos 8000 == 317823680
#guard excess26 332015520 == 0 && excess26 332015521 == 1
-- 400 000 000 pesos of real-estate gain held > 1 year: excess 67 984 480 (2026), 82 176 320 (2025); 10 %: 6 798 448
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard excess26 400000000 == 67984480 && pos (400000000 - ClGlobal.ufToPesos 8000) == 82176320
#guard divR .down (1000 * excess26 400000000) BP == 6798448

end ClGlobal.Y2026.Capital
