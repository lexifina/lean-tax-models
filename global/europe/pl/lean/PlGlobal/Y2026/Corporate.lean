import PlGlobal.Corporate
import TaxKernel.Global2

/-!
# Poland 2026: podatek dochodowy od osób prawnych (1200)

Source: ustawa o CIT, t.j. **Dz.U. 2026 poz. 554** (obwieszczenie of 27.3.2026) and the amending act **Dz.U. 2025 poz.
1658** (ustawa z 6.11.2025, in force 1.1.2026; art. 3: a tax year begun before 1.1.2026 keeps the old rules):
* art. 19 ust. 1 pkt 1: "19 % podstawy opodatkowania" (unchanged); art. 22 ust. 1 dividends "19 % uzyskanego przychodu";
* **art. 19 ust. 1 pkt 3** (new): "23 % podstawy opodatkowania – w przypadku podatników będących: a) bankiem krajowym,
  bankiem zagranicznym i instytucją kredytową … z wyjątkiem … banku spółdzielczego"; **art. 38aa ust. 1 pkt 1 lit. a**:
  that rate "wynosi: 1) 30 % w roku podatkowym rozpoczynającym się w: a) 2026 r.";
* **art. 19 ust. 1 pkt 4**: 21 % for "bankiem spółdzielczym" and "spółdzielczą kasą oszczędnościowo-kredytową";
  **art. 38ab ust. 1 pkt 1 lit. a**: "27 % w roku podatkowym rozpoczynającym się w: a) 2026 r.";
* art. 19 ust. 1 pkt 5 (11 % for banks within the 2 000 000 euro small-taxpayer limit) and pkt 2 (9 %) are not
  modelled (as in 2025).
The company's sector is the canonical `company.sector` (kernel 2.5.0): `"bank"`, and `"cooperativeBank"` /
`"creditUnion"` (SKOK) as the statute's own categories; a company without a sector is under the general rule (declared).
-/

namespace PlGlobal.Y2026.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime := PlGlobal.Corporate.cit
def bank : CorpRule := { regime := { cit with sched := Schedule.flat 3000 } }
def coop : CorpRule := { regime := { cit with sched := Schedule.flat 2700 } }

def citSector : SectorCorp :=
  { general := { regime := cit }, statute := "ustawa o CIT art. 19 ust. 1 pkt 1 (19 %); t.j. Dz.U. 2026 poz. 554",
    bySector := [
      { sectors := ["bank"], rule := bank,
        statute := "ustawa o CIT art. 19 ust. 1 pkt 3 lit. a, art. 38aa ust. 1 pkt 1 lit. a (30 % in the tax year beginning in 2026; Dz.U. 2025 poz. 1658)" },
      { sectors := ["cooperativeBank", "creditUnion"], rule := coop,
        statute := "ustawa o CIT art. 19 ust. 1 pkt 4, art. 38ab ust. 1 pkt 1 lit. a (27 % in the tax year beginning in 2026; Dz.U. 2025 poz. 1658)" }],
    ifAbsent := .general }

def wht : Wht := { PlGlobal.Corporate.wht with rules := PlGlobal.Corporate.wht.rules.map fun r =>
  { r with statute := r.statute ++ " (t.j. Dz.U. 2026 poz. 554)" } }

def families : List Family := [citSector.family "Podatek dochodowy od osób prawnych" wht]

def notes (g : CanonGlobal) : List String := citSector.notes "Podatek dochodowy od osób prawnych" g

#guard bank.regime.citTax { profit := 1000000, turnover := 100000000 } == 300000
#guard coop.regime.citTax { profit := 1000000, turnover := 100000000 } == 270000
#guard cit.citTax { profit := 1000000, turnover := 100000000 } == 190000
#guard (citSector.family "x" wht).name == "1200 x"

end PlGlobal.Y2026.Corporate
