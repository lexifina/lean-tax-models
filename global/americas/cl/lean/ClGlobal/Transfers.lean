import ClGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Chile 2025: 4300 herencias, asignaciones y donaciones (pilot, unchanged)

**Ley 16.271** (idNorma 28367, version 2025-07-01; last note D.O. 26.10.1998): art. 2 scale in UTA (1 % to 80, 2,5 % to
160, 5 % to 320, 7,5 % to 480, 10 % to 640, 15 % to 800, 20 % to 1.200, 25 % above), exempt 50 UTA for inheritances of
the spouse, ascendants and descendants and 5 UTA for donations to them; collateral relatives of the 2nd-4th degree 5
UTA and "la escala … recargada en un 20%", 40 % for more distant or no kinship; art. 23: repeated donations from the
same donor are summed and the tax already paid deducted (no time limit).
-/

namespace ClGlobal.Transfers
open TaxKernel TaxKernel.Global ClGlobal

def scale (pct : Int) : Schedule :=
  Schedule.ofList ([(0, 100), (80, 250), (160, 500), (320, 750), (480, 1000), (640, 1500), (800, 2000), (1200, 2500)].map
    fun (u, r) => (u * uta, r * pct / 100))

def htax (pct : Int) (exemptUTA : Int) : TaxClass := { allowance := exemptUTA * uta, sched := scale pct }

def hclass (r : Relation) : Nat :=
  match r with
  | .spouse | .child | .grandchild | .parent => 0
  | .sibling | .nieceNephew => 1
  | _ => 2

def asignaciones : InheritanceTax :=
  { name := "Impuesto a las asignaciones (herencias)", classOf := hclass,
    classes := [htax 100 50, htax 120 5, htax 140 0] }

-- provenance: property (well-formedness of the parameter record)
theorem asignaciones_valid : TaxKernel.Global.InheritanceTax.wf asignaciones = true := by decide

def donaciones : InheritanceTax :=
  { name := "Impuesto a las donaciones", classOf := hclass, lookbackYears := 10000,
    classes := [htax 100 5, htax 120 5, htax 140 0] }

-- provenance: property (well-formedness of the parameter record)
theorem donaciones_valid : TaxKernel.Global.InheritanceTax.wf donaciones = true := by decide

/- Ley16.271 art. 2: UTA at the inheritance/gift event, with payment revaluation in
UTM. Read statutory text and SII official monthly2025 table, 2026-11-26:
https://www.bcn.cl/leychile/navegar?idNorma=28367
https://www.sii.cl/valores_y_fechas/utm/utm2025.htm
Price explicit2025event/payment dates in the same month. Other cases retain the
existing December calculation with a stated limitation. Income UTA is unchanged. -/
def utaMonths25 : List Int := [809148, 807528, 816408, 819672, 823776, 825420, 827076, 823764, 831180, 831180, 834504, 834504]

def datedUnit25 (t : Transfer) (j : Lean.Json) : Option Int :=
  match isoYmd? (TaxKernel.K.«date».str j), isoYmd? (TaxKernel.K.«paymentDate».str j) with
  | some (2025, m, _), some (2025, pm, _) =>
    if m == pm && t.prior.isEmpty then utaMonths25[m - 1]? else none
  | _, _ => none

def datedClass25 (u : Int) (kind : TransferKind) (relation : Relation) : TaxClass :=
  let cls := hclass relation
  let factor := if cls == 0 then 100 else if cls == 1 then 120 else 140
  let allowance := if cls == 0 && kind == .inheritance then 50 else if cls ≤ 1 then 5 else 0
  { allowance := allowance * u,
    sched := Schedule.ofList ([(0, 100), (80, 250), (160, 500), (320, 750), (480, 1000), (640, 1500), (800, 2000), (1200, 2500)].map
      fun (lo, rate) => (lo * u, rate * factor / 100)) }

def datedTax25 (u : Int) (t : Transfer) : InheritanceTax :=
  { name := if t.kind == .gift then "Impuesto a las donaciones" else "Impuesto a las asignaciones (herencias)",
    classOf := fun _ => 0, classes := [datedClass25 u t.kind t.relation] }

def indexedCharges25 (g : CanonGlobal) : List Charge :=
  let js := (TaxKernel.K.«transfers».arr g.raw).toList
  (g.transfers.zipIdx.filter (fun (t, _) => t.relation != .charity)).flatMap fun (t, i) =>
    let unit := if g.year == 2025 then datedUnit25 t (js.getD i Lean.Json.null) else none
    match unit with
    | some u => (datedTax25 u t).charges [t] "Ley16.271 arts.2–4,23; official SII monthly2025 UTA; event and payment in same month, no prior transfer"
    | none => if t.kind == .inheritance then
        asignaciones.charges [t] "Ley16.271 art.2 scale, exemptions, surcharges; December UTA assumed where dated valuation is unavailable"
      else donaciones.charges [t] "Ley16.271 arts.2,23; December UTA assumed where dated valuation is unavailable"

def herencias : Family :=
  { name := "4300 herencias y donaciones", covers := [.estate], run := fun _ g _ => indexedCharges25 g }

def families : List Family := [herencias]
def absent : List Absent := []
def notes : List String := []
def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if !g.transfers.isEmpty then ["4300 Ley16.271: missing or different-month event/payment dates retain December UTA; earlier gifts require their statutory values and paid tax; net-share valuation and deductions must be supplied"] else []) ++
  (if g.transfers.any (·.relation == .charity) then ["transfers to charities: Ley 16.271 art. 18 exemptions not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard asignaciones.tax { kind := .inheritance, value := 100 * uta, relation := .child } == 50 * uta / 100
#guard asignaciones.tax { kind := .inheritance, value := 100 * uta, relation := .sibling }
        == (80 * uta * 120 + 15 * uta * 300) / 10000
#guard donaciones.tax { kind := .gift, value := 100 * uta, relation := .child, prior := [(100 * uta, 3)] }
        == (80 * uta * 100 + 80 * uta * 250 + 35 * uta * 500) / 10000 - (80 * uta * 100 + 15 * uta * 250) / 10000

end ClGlobal.Transfers
