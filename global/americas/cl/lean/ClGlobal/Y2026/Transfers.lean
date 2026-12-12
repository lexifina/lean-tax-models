import ClGlobal.Transfers
import ClGlobal.Y2026.PitLine
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# CL 2026: impuesto a las herencias, asignaciones y donaciones (4300) (builder 5, errata reviewer L cl 19)

Ley 16.271 identical in the LeyChile versions 2025-07-01 and 2026-11-22 (reviewer L, A). Its scale and exemptions are in
UTA: the 2026 family takes the UTA of December 2026 (SII, 873.624 = 12 × 72.802, `ClTax26.utaDec`), as the 2025 family
takes December 2025's (834.504).
-/

namespace ClGlobal.Y2026.Transfers
open TaxKernel TaxKernel.Global ClGlobal ClGlobal.Transfers

def uta26 : Int := ClTax26.utaDec

def scale26 (pct : Int) : Schedule :=
  Schedule.ofList ([(0, 100), (80, 250), (160, 500), (320, 750), (480, 1000), (640, 1500), (800, 2000), (1200, 2500)].map
    fun (u, r) => (u * uta26, r * pct / 100))
def htax26 (pct : Int) (exemptUTA : Int) : TaxClass := { allowance := exemptUTA * uta26, sched := scale26 pct }
def asignaciones26 : InheritanceTax := { asignaciones with classes := [htax26 100 50, htax26 120 5, htax26 140 0] }

-- provenance: property (well-formedness of the parameter record)
theorem asignaciones26_valid : TaxKernel.Global.InheritanceTax.wf asignaciones26 = true := by decide
def donaciones26 : InheritanceTax := { donaciones with classes := [htax26 100 5, htax26 120 5, htax26 140 0] }

-- provenance: property (well-formedness of the parameter record)
theorem donaciones26_valid : TaxKernel.Global.InheritanceTax.wf donaciones26 = true := by decide

def ev26 : String := "; 2026: Ley 16.271 identical in the LeyChile versions 2025-07-01 and 2026-11-22 (errata reviewer L cl 19); UTA Dec 2026 873.624"
/-- Ley16.271 art.2, current text at26Nov2026: "vigente al momento de la
delación ...insinuación"; SII UTM/UTA2026 table, each UTA is12 times UTM.
Monthly UTA: 837012, 835332, 838668, 838668, 847056, 858072, 859788, 859788, 860652, 865812, 869280, 873624. Explicit same-month event/payment,
net beneficiary share and no prior gifts; other dates retain the disclosed December calculation. -/
def utaMonths26 : List Int := [837012, 835332, 838668, 838668, 847056, 858072, 859788, 859788, 860652, 865812, 869280, 873624]

def datedUnit26 (t : Transfer) (j : Lean.Json) : Option Int :=
  match isoYmd? (TaxKernel.K.«date».str j), isoYmd? (TaxKernel.K.«paymentDate».str j) with
  | some (2026, m, _), some (2026, pm, _) =>
    if m == pm && t.prior.isEmpty then utaMonths26[m - 1]? else none
  | _, _ => none

def indexedCharges26 (g : CanonGlobal) : List Charge :=
  let js := (TaxKernel.K.«transfers».arr g.raw).toList
  (g.transfers.zipIdx.filter (fun (t, _) => t.relation != .charity)).flatMap fun (t, i) =>
    match datedUnit26 t (js.getD i Lean.Json.null) with
    | some u => (datedTax25 u t).charges [t] "Ley16.271 arts.2–4,23; official SII monthly2026 UTA; event and payment same month, no prior transfer"
    | none => if t.kind == .inheritance then
        asignaciones26.charges [t] ("Ley16.271 art.2; December2026 UTA calculation where dated valuation unavailable" ++ ev26)
      else donaciones26.charges [t] ("Ley16.271 arts.2,23; December2026 UTA calculation where dated valuation unavailable" ++ ev26)

def herencias26 : Family :=
  { herencias with run := fun _ g _ => indexedCharges26 g }

def families : List Family := [herencias26]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard uta26 == 873624
#guard asignaciones26.tax { kind := .inheritance, value := 100 * uta26, relation := .child } == 50 * uta26 / 100
-- the 50 UTA exemption moves: 50 UTA of 2026 is exempt in 2026, taxed on the 2025 UTA
#guard asignaciones26.tax { kind := .inheritance, value := 50 * uta26, relation := .child } == 0
#guard asignaciones.tax { kind := .inheritance, value := 50 * uta26, relation := .child } > 0
#guard asignaciones26.tax { kind := .inheritance, value := 100 * uta26, relation := .sibling }
        == (80 * uta26 * 120 + 15 * uta26 * 300) / 10000

end ClGlobal.Y2026.Transfers
