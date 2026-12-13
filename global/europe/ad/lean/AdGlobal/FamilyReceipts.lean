import AdGlobal.Y2026.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! National IRPF family receipts,2025/2026. IRPF5(b),12(2)(b),13(2)(b),2/4/7/9:
"anualitats per aliments ... legislacio civil ... resolucio judicial ... conveni"
are exempt; compensatory spouse receipts are work income without the3% expense.
Actual income records preserve gross resources; tax projection preserves MF routing.
Sources, versions, quotes and conditions: owners/AD/RECEIPTS_REVIEW.md. -/
namespace AdGlobal.FamilyReceipts
open TaxKernel TaxKernel.Global Lean

def tagged (j : Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«adReceiptClass».name with
  | .error _ => false
  | .ok .null => false
  | _ => true

def items (g : CanonGlobal) : List Json := (TaxKernel.K.«incomes».arr g.raw).toList

def current (g : CanonGlobal) : Bool := g.year == 2025 || g.year == 2026

def personKnown (c : HouseholdLine) (j : Json) : Bool :=
  let valid := match j.getObjVal? TaxKernel.K.«person».name with
    | .error _ => true
    | _ => AdTax.relativeWhole j "person" true
  valid && TaxKernel.K.«person».nat j < c.adults.length

def known (c : HouseholdLine) (j : Json) : Bool :=
  TaxKernel.K.«kind».str j == "other" &&
  ["spouseCompensation", "maintenance"].contains (TaxKernel.K.«adReceiptClass».str j) &&
  AdTax.relativeWhole j "amount" true && personKnown c j && !TaxKernel.K.«adReceiptUnresolved».bool j

def resident (c : HouseholdLine) (j : Json) : Bool :=
  boolField ((TaxKernel.K.«adults».arr c.raw).getD (TaxKernel.K.«person».nat j) Json.null) "taxResident" true

def taxableFor (g : CanonGlobal) (c : HouseholdLine) (i : Nat) : Int :=
  isum ((items g).map fun j =>
    if known c j && resident c j && TaxKernel.K.«person».nat j == i &&
      TaxKernel.K.«adReceiptClass».str j == "spouseCompensation" then TaxKernel.K.«amount».int j else 0)

def route (m : GlobalModel) (g : CanonGlobal) : HouseholdLine :=
  let c := m.route g
  if !current g || g.entity == .company || !(items g).any tagged then c else
  let projection := c.adults.zipIdx.map fun (_,i) => Json.mkObj [("amount", toJson (taxableFor g c i))]
  { c with raw := c.raw.setObjVal! TaxKernel.K.«_adReceiptWork».name (Json.arr projection.toArray) }

def unknown (m : GlobalModel) (g : CanonGlobal) : List String :=
  if !current g then [] else
  let c := m.route g
  (items g).zipIdx.flatMap fun (j,i) =>
    if !tagged j then [] else
    if g.entity == .company then [s!"IRPF family receipt {i+1}: company recipient is outside the personal receipt rule"] else
    (if !known c j then
      [s!"IRPF family receipt {i+1}: amount, recipient, class or legal/expense/period conditions unresolved; this receipt's IRPF not computed"] else []) ++
    (if personKnown c j && !resident c j then
      [s!"IRPF family receipt {i+1}: declared nonresident recipient; IRNR receipt liability not computed"] else []) ++
    (if TaxKernel.K.«withheld».int j != 0 then
      [s!"IRPF family receipt {i+1}: declared withholding settlement and foreign-tax relief not computed; net is before that settlement"] else [])

def model (m : GlobalModel) : GlobalModel :=
  { m with route := route m, unsupported := fun args g => m.unsupported args g ++ unknown m g }

def dated (d : DatedModel) : DatedModel :=
  { base := model d.base, years := d.years.map model }
end AdGlobal.FamilyReceipts
