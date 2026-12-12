import PeGlobal.Transfers
import TaxKernel.WellFormed

/-!
# PE 2026: impuesto predial (4100) and alcabala (4400) with the UIT 2026 (builder 5, errata reviewer L2 pe 18, 19)

D.S. 301-2025-EF: UIT 2026 = S/ 5,500 (SUNAT UIT table: "2026 5,500 D.S. N° 301-2025-EF"; 2025: S/ 5,350, D.S.
260-2024-EF). TUO LTM (D.S. 156-2004-EF) art. 13 (predial bands 15 / 60 UIT: 0.2 / 0.6 / 1.0 %) and art. 25
(alcabala 3 % above 10 UIT) are kept as read for 2025: not re-read in a 2026 text (research pe 18, 19: B).
-/

namespace PeGlobal.Y2026.Transfers
open TaxKernel TaxKernel.Global AmerCommon PeGlobal PeGlobal.Transfers

/-- D.S. 301-2025-EF: UIT 2026 = S/ 5,500. -/
def uit26 : Int := 5500

/-- TUO LTM art. 13 with the UIT 2026: to 82 500 0.2 %, 82 500-330 000 0.6 %, above 1.0 %. -/
def predialSched26 : Schedule := Schedule.ofList [(0, 20), (15 * uit26, 60), (60 * uit26, 100)]

-- provenance: property (well-formedness of the parameter record)
theorem predialSched26_valid : TaxKernel.Schedule.wf predialSched26 = true := by decide
def predialTax26 (v : Int) : Int := predialSched26.tax {} (pos v)

/-- TUO LTM art. 25 with the UIT 2026: 3 % of the transfer value above 55 000. -/
def alcabala26 (price : Int) : Int := divR .down (300 * pos (price - 10 * uit26)) BP

def predialF26 : Family :=
  { name := predialF.name, covers := [.propertyRecurrent],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let re := g.assets.filter (·.kind.isRealEstate)
      (re.map (·.person)).eraseDups.map fun p =>
        let v := isum ((re.filter (·.person == p)).map (fun a => pos a.statutoryValue))
        charge .propertyRecurrent "Impuesto predial" v (fun _ => v) (fun _ => predialTax26 v)
          (event := s!"person {p + 1}, 1 January 2026") (level := .local) (statute := "TUO de la Ley de Tributación Municipal (D.S. 156-2004-EF) art. 11, art. 13 (escala progresiva acumulativa: to 15 UIT 0.2 %, 15-60 UIT 0.6 %, above 60 UIT 1.0 %; as read for 2025, not re-read in a 2026 text: B); UIT 2026 S/ 5,500 (D.S. 301-2025-EF)") }

def alcabalaF26 : Family :=
  { name := alcabalaF.name, covers := [.transactions],
    run := fun _ g _ =>
      (g.purchases.zipIdx.filter fun (p, _) => p.kind.isRealEstate).map fun (p, i) =>
        charge .transactions "Impuesto de alcabala" p.price (fun b => pos (b - 10 * uit26)) alcabala26
          (event := s!"purchase {i + 1}") (level := .local) (statute := "TUO LTM art. 21, art. 24, art. 25: 3 %, borne by the buyer, the first 10 UIT not taxed (as read for 2025, not re-read in a 2026 text: B); UIT 2026 S/ 5,500 (D.S. 301-2025-EF)") }

def families : List Family := [predialF26, alcabalaF26]

-- predial: the band edges moved from 80 250 / 321 000 (2025) to 82 500 / 330 000 (2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard predialTax26 82500 == 165
#guard predialTax26 330000 == 1650
#guard predialTax26 1000000 == 8350
#guard predialTax 1000000 == 8395
#guard predialTax 321000 == 1605
-- alcabala: 55 000 untaxed in 2026, 45 due on it in 2025 (3 % of 1 500)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard alcabala26 55000 == 0
#guard alcabala 55000 == 45
#guard alcabala26 555000 == 15000
#guard alcabala 553500 == 15000
#guard predialF26.name == predialF.name && alcabalaF26.name == alcabalaF.name

end PeGlobal.Y2026.Transfers
