import PlGlobal.Corporate
import TaxKernel.Global2
import TaxKernel.WellFormed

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
* art. 19 ust. 1 pkt 5 (11 % for banks within the 2 000 000 euro small-taxpayer limit) is not modelled; pkt 2 (9 %)
  is, from 30 Nov 2026 (G-gfmt-PL, `citSectorFor` below).
The company's sector is the canonical `company.sector` (kernel 2.5.0): `"bank"`, and `"cooperativeBank"` /
`"creditUnion"` (SKOK) as the statute's own categories; a company without a sector is under the general rule (declared).
-/

namespace PlGlobal.Y2026.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime := PlGlobal.Corporate.cit

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide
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

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

/-- G-gfmt-PL (30 Nov 2026): art. 19 ust. 1 pkt 2 (9 %) with ust. 1d and art. 4a pkt 10, words unchanged in t.j. Dz.U.
2026 poz. 554 (pkt 2: "z wyjątkiem podatników określonych w pkt 5", the banks): the general rule of this company is
`PlGlobal.Corporate.citFor` (limits for 2026: 8 431 000 zł revenue, 8 517 000 zł previous-year sales, NBP rates of
2 Jan 2026 and 1 Oct 2025). Banks keep their sector rates. -/
def citSectorFor (g : CanonGlobal) : SectorCorp :=
  let gen : CorpRule := { regime := PlGlobal.Corporate.citFor g }
  let st : String := if PlGlobal.Corporate.rate9 g then
      "ustawa o CIT art. 19 ust. 1 pkt 2 lit. a, ust. 1d, art. 4a pkt 10 (9 %: revenue within 2 000 000 euro, small taxpayer); t.j. Dz.U. 2026 poz. 554"
    else citSector.statute
  { citSector with general := gen, statute := st }

def families : List Family :=
  let f0 := citSector.family "Podatek dochodowy od osób prawnych" wht
  [{ f0 with run := fun args g prev => ((citSectorFor g).family "Podatek dochodowy od osób prawnych" wht).run args g prev }]

def notes (g : CanonGlobal) : List String := (citSectorFor g).notes "Podatek dochodowy od osób prawnych" g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard bank.regime.citTax { profit := 1000000, turnover := 100000000 } == 300000
#guard coop.regime.citTax { profit := 1000000, turnover := 100000000 } == 270000
#guard cit.citTax { profit := 1000000, turnover := 100000000 } == 190000
#guard (citSector.family "x" wht).name == "1200 x"

end PlGlobal.Y2026.Corporate
