import NlGlobal.Transfers
import TaxKernel.WellFormed
import NlGlobal.FamilyIds

/-!
# NL 2026: erfbelasting (4300) (builder 2, y2026 S3)

Source: Successiewet 1956 (BWBR0002226), wetten.overheid.nl geldig op 2026-01-01 (`y2026/research/src/nl/sw-2026.html`):
* art. 24 lid 1: "€ 0 € 158.669 10% 30% € 158.669 en hoger 20% 40%" (2025: 154.197); note 1 (+80 % for grandchildren)
  unchanged;
* art. 32 lid 1 onderdeel 4°: "a. partner: € 828.035"; c. kinderen € 26.230; "d. kleinkinderen: € 26.230; e. ouders:
  € 62.110; f. overige verkrijgers: € 2.769" (2025: 804.698 / 25.490 / 25.490 / 60.359 / 2.690).
-/

namespace NlGlobal.Y2026.Transfers
open TaxKernel TaxKernel.Global NlGlobal.Transfers

def tariefI26 : Schedule := Schedule.ofList [(0, 1000), (158669, 2000)]

-- provenance: property (well-formedness of the parameter record)
theorem tariefI26_valid : TaxKernel.Schedule.wf tariefI26 = true := by decide
def tariefKleinkind26 : Schedule := Schedule.ofList [(0, 1800), (158669, 3600)]

-- provenance: property (well-formedness of the parameter record)
theorem tariefKleinkind26_valid : TaxKernel.Schedule.wf tariefKleinkind26 = true := by decide
def tariefII26 : Schedule := Schedule.ofList [(0, 3000), (158669, 4000)]

-- provenance: property (well-formedness of the parameter record)
theorem tariefII26_valid : TaxKernel.Schedule.wf tariefII26 = true := by decide

/-- art. 33 2026: "5°. door een kind van de ouders, tot een bedrag van € 6.908"; "7°. in alle andere gevallen:
€ 2.769" -/
def schenkbelasting26 : InheritanceTax :=
  { schenkbelasting with
    classes := [{ allowance := 2769, sched := tariefI26 }, { allowance := 6908, sched := tariefI26 },
                { allowance := 2769, sched := tariefKleinkind26 }, { allowance := 2769, sched := tariefII26 },
                { allowance := 2769, sched := tariefII26 }] }

-- provenance: property (well-formedness of the parameter record)
theorem schenkbelasting26_valid : TaxKernel.Global.InheritanceTax.wf schenkbelasting26 = true := by decide

def erfbelasting26 : InheritanceTax :=
  { erfbelasting with
    classes := [{ allowance := 828035, sched := tariefI26 }, { allowance := 26230, sched := tariefI26 },
                { allowance := 26230, sched := tariefKleinkind26 }, { allowance := 62110, sched := tariefII26 },
                { allowance := 2769, sched := tariefII26 }] }

-- provenance: property (well-formedness of the parameter record)
theorem erfbelasting26_valid : TaxKernel.Global.InheritanceTax.wf erfbelasting26 = true := by decide

/-- Bedrijfsopvolgingsregeling (2 Dec 2026). Successiewet 1956 art. 35b lid 1 (text in force 1 January 2026,
official BWB repository): on request, for an acquisition of business assets under an inheritance or gift, «een
voorwaardelijke vrijstelling verleend van: a. indien de totale waarde van het ondernemingsvermogen van de objectieve
onderneming waarop de verkrijging betrekking heeft € 1.543.500 niet te boven gaat: 100%; b. in alle overige
gevallen: ... 2°. voor zover de totale waarde ... € 1.543.500 niet te boven gaat: 100%, en 3°. voor zover de totale
waarde ... € 1.543.500 te boven gaat: 75%». `transfers[].businessValue` is the business part of the acquisition and
is taken as the whole enterprise at going-concern value (the liquidation-value case of b 1° and an acquisition of a
part of an enterprise are not inputs); the request and the possession and continuation conditions of art. 35d and
35e are taken as met. -/
def borExempt (business : Int) : Int :=
  let b := pos business
  if b ≤ 1543500 then b else 1543500 + divR .down (75 * (b - 1543500)) 100

def borApply (t : Transfer) : Transfer :=
  if t.businessValue ≤ 0 then t else { t with value := t.value - borExempt (min t.businessValue t.value) }

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4300 erfbelasting", id := some NlGlobal.FamilyIds.fam4300Erfbelasting, covers := [.estate],
     run := fun args g prev =>
       let g := { g with transfers := g.transfers.map borApply }
       erfbelasting26.charges (g.transfers.filter fun t => t.kind == .inheritance && t.relation != .charity)
         "Successiewet 1956 art. 24 lid 1, art. 32 lid 1 onderdeel 4°, art. 35b lid 1 (2026 text)"
       ++ giftCharges schenkbelasting26 g "Successiewet 1956 art. 24 lid 1, art. 33 onderdelen 5° en 7°, art. 35b lid 1 (2026 text; schenkbelasting)" }]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard borExempt 3000000 == 2635875 ∧ borExempt 1000000 == 1000000

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard erfbelasting26.tax { kind := .inheritance, value := 200000, relation := .child } == 18887
#guard erfbelasting.tax { kind := .inheritance, value := 200000, relation := .child } == 19482
#guard erfbelasting26.tax { kind := .inheritance, value := 820000, relation := .spouse } == 0
#guard erfbelasting.tax { kind := .inheritance, value := 820000, relation := .spouse } == 1530
#guard erfbelasting26.tax { kind := .inheritance, value := 100000, relation := .grandchild } == 13278
#guard erfbelasting.tax { kind := .inheritance, value := 100000, relation := .grandchild } == 13411
#guard erfbelasting26.tax { kind := .inheritance, value := 100000, relation := .unrelated } == 29169
#guard erfbelasting26.tax { kind := .inheritance, value := 100000, relation := .parent } == 11367

end NlGlobal.Y2026.Transfers
