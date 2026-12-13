import TaxKernel.Global
import R5Common

/-!
# Cyprus 2025: stamp duty on contracts (4400)

Stamp Duty Law 19/1963 (cylaw consolidation, latest amendment 154(Ι)/2019; `law/cy_stamp.html.txt`), First Schedule:
"Αξία Σύμβασης €1 μέχρι €5.000 … μηδέν"; "€5.001 μέχρι €170.000, για κάθε ποσό €1.000 ή μέρος των €1.000 … €1,50";
"πέραν των 170.000, για κάθε ποσό €1.000 ή μέρος των €1.000 … €2 με μέγιστο ποσό χαρτοσήμου €20.000". Applied to
purchase contracts of any asset kind (read as bands: the part of the value in each band, by started thousand).
Land Registry transfer fees (Cap. 219) not read: not modelled.
-/

namespace CyGlobal
open TaxKernel TaxKernel.Global R5Common

def thousandsUp (x : Int) : Int := if x ≤ 0 then 0 else (x + 999) / 1000

def stampDuty (v : Int) : Int :=
  let b1 := thousandsUp (min v 170000 - 5000)
  let b2 := thousandsUp (v - 170000)
  min 20000 (divR .down (150 * b1 + 200 * b2) 100)

def transfers : Family :=
  { name := "4400 χαρτόσημο", covers := [.transactions],
    run := fun _ g _ => g.purchases.zipIdx.map fun (p, i) =>
      charge .transactions "Χαρτόσημο" p.price id stampDuty (event := s!"purchase {i + 1}")
        (statute := "Stamp Duty Law 19/1963 First Schedule (contracts: 0 to €5.000, €1,50 per €1.000 to €170.000, €2 above; max €20.000)") }

/-- Lands and Surveys (Fees and Charges) Law, Cap. 219: transfer fees 3 % to EUR 85,000, 5 % to EUR 170,000, 8 % above,
on the higher of price and the DLS value; halved for a transfer not subject to VAT (a resale). -/
def dlsFee (v : Int) : Int :=
  let b1 := min (pos v) 85000
  let b2 := max 0 (min v 170000 - 85000)
  let b3 := max 0 (v - 170000)
  divR .down (300 * b1 + 500 * b2 + 800 * b3) 20000

/- Stamp Duty Law 19/1963 First Schedule (law/cy_stamp.html.txt, sha256 ce8a84ea8fb9c64e…): "€5.001 μέχρι €170.000, για
κάθε ποσό €1.000 ή μέρος των €1.000 … €1,50"; "πέραν των 170.000 … €2 με μέγιστο ποσό χαρτοσήμου €20.000". Whole euros,
the cent part dropped (model convention).
- 5 001: first band 1 started thousand × 1,50 = 1,50 → 1.
- 7 000: 2 000 above 5 000 = 2 thousands × 1,50 = 3,00 → 3.
- 170 500: (170 000 − 5 000) = 165 × 1,50 = 247,50; 500 above = 1 started thousand × 2 = 2; 249,50 → 249.
- 10 050 500: 247,50 + 9 881 × 2 = 20 009,50, above the €20.000 maximum → 20 000. -/
-- provenance: statute (Stamp Duty Law 19/1963 First Schedule, contracts; arithmetic above)
#guard stampDuty 5001 == 1 && stampDuty 7000 == 3 && stampDuty 170500 == 249 && stampDuty 10050500 == 20000

def landRegistryFees : Family :=
  { name := "4400 τέλη μεταβίβασης ακινήτων", covers := [.transactions],
    run := fun _ g _ => (g.purchases.zipIdx.filter fun (p, _) => p.kind.isRealEstate).map fun (p, i) =>
      charge .transactions "Τέλη μεταβίβασης (Κτηματολόγιο)" (max p.price p.assessed) id dlsFee (event := s!"purchase {i + 1}")
        (statute := "Lands and Surveys (Fees and Charges) Law Cap. 219: 3 % to EUR 85,000, 5 % to 170,000, 8 % above, halved for a transfer not subject to VAT (resale taken); none where VAT was paid") }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dlsFee 346920 == 10476
#guard dlsFee 85000 == 1275

def transfersUnsupported (g : CanonGlobal) : List String :=
  if g.purchases.any (·.kind.isRealEstate) then ["Land Registry transfer fees (Cap. 219): 2026 family; the purchase is taken as a resale (fees halved); a new build sold with VAT owes none"] else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard stampDuty 5000 == 0
#guard stampDuty 170000 == 247
#guard stampDuty 300000 == 507
#guard stampDuty 20000000 == 20000

end CyGlobal
