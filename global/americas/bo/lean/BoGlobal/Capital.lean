import BoGlobal.Pit
import TaxKernel.Global2

/-!
# BO 2025: capital income and gains of households (1100), stacked on the 1.x model

The 1.x model (vendored unchanged; its statute sources and grades are in its own `results/summary.json`) taxes the
household's `interest`, `dividends`, `rentalIncome` and `capitalGains` (the contract: gains on long-held listed
shares). A global line's **additional** items of exactly those kinds (income items `interest`, `dividend`, `rent`;
disposals of listed shares held over 12 months) are routed into those fields and charged as the 1.x income tax with
them less the 1.x income tax without them (kernel `stackedTax`, DESIGN §6). Gains on real estate, unlisted shares and
short holdings, and other income kinds, need the country's own gains rules: listed as unsupported (not computed).
-/

namespace BoGlobal.Capital
open TaxKernel TaxKernel.Global AmerCommon BoGlobal

def capF : Family := stackFamily pitOf "1.x model income tax on household interest, dividends, rentalIncome, capitalGains (stackedTax)"

/- Owner BO: DS5196art2(I)(b), Ley843art30: "13% (trece por ciento)".
Published14August2024; original/current official copies in COOP_RCIVA_LAW.md.
This exact additional-income class declares natural-person member work
receipts from a Bolivian transport-services cooperative, including viaticos.
DS5196art2(II) dependency treatment is only for ITart76(a); employee
SMN allowances are not substituted here. Claimed invoice/prior balances
need their legal eligibility and monthly allocation; initial scope uncomputed.
No general wage or ordinary-tax confirmation flag. -/
def coopKind : String := "transportCooperativeMemberWork"
def coopName : String := "1100 RC-IVA transport cooperative member work"
def coopTax : String := "RC-IVA on transport cooperative member work"
def coopStatute : String :=
  "DS5196art2(I)(a)-(d)/II, published14August2024; Ley843arts19(f)/28/30 (13%); 2025/2026; assigned member work receipts including viaticos; no supplied invoice/prior-credit claim; COOP_RCIVA_LAW.md"

def coopMarker (j : Lean.Json) : Bool :=
  match j.getObjVal? "kind" with | .ok (.str s) => s == coopKind | _ => false

def coopInt? (j : Lean.Json) (key : String) : Option Int :=
  match j.getObjVal? key with
  | .ok v@(.num _) => (Lean.fromJson? v : Except String Int).toOption
  | _ => none

def coopZeroClaim (j : Lean.Json) (key : String) : Bool :=
  match j.getObjVal? key with
  | .error _ | .ok .null => true
  | .ok _ => coopInt? j key == some 0

def coopDateKnown (g : CanonGlobal) (j : Lean.Json) : Bool :=
  if g.year != 2025 && g.year != 2026 then false else
  match j.getObjVal? "date" with
  | .error _ | .ok .null => true
  | .ok (.str s) =>
    ((s.startsWith "2025-") && (dayOfYear? 2025 s).isSome) ||
    ((s.startsWith "2026-") && (dayOfYear? 2026 s).isSome)
  | _ => false

def coopRecipientKnown (g : CanonGlobal) (j : Lean.Json) : Bool :=
  let person := match j.getObjVal? "person" with
    | .error _ | .ok .null => some 0
    | .ok _ => coopInt? j "person"
  match person with
  | some n => n >= 0 && n < g.household.adults.length
  | none => false

def coopForeignKnown (j : Lean.Json) : Bool :=
  match j.getObjVal? "foreign" with
  | .error _ | .ok .null | .ok (.bool false) => true
  | _ => false

def coopAmount? (g : CanonGlobal) (j : Lean.Json) : Option Int := do
  if g.entity != .household || !coopDateKnown g j ||
     !coopRecipientKnown g j || !coopForeignKnown j then none else
  let amount ← coopInt? j "amount"
  if amount < 0 then none else
  let hj := (g.raw.getObjVal? "household").toOption.getD .null
  if !coopZeroClaim g.raw "boInvoices" || !coopZeroClaim hj "boInvoices" ||
     !(["boInvoices", "invoiceVAT", "carryCredit", "withheld"].all (coopZeroClaim j)) then none
  else some amount

def coopItems (g : CanonGlobal) : List (Lean.Json × Nat) :=
  (arrField g.raw "incomes").toList.zipIdx

def coopF : Family :=
  { name := coopName, covers := [.pit],
    run := fun _ g _ => coopItems g |>.flatMap fun (j, i) =>
      if !coopMarker j then [] else
      match coopAmount? g j with
      | none => []
      | some amount =>
        [charge .pit coopTax amount id (fun b => divR .halfUp (b * 13) 100)
          (event := s!"income {i + 1} (transport cooperative member work)")
          (statute := coopStatute)] }

def coopNotes (g : CanonGlobal) : List String :=
  coopItems g |>.flatMap fun (j, i) =>
    if !coopMarker j then [] else
    match coopAmount? g j with
    | some _ => []
    | none =>
      [s!"1100 RC-IVA transport cooperative member work: income {i + 1}: not computed: natural-person recipient, literal assigned amount, domestic source/date or invoice/prior-credit claim facts not established (COOP_RCIVA_LAW.md)"]

def withoutCoopItems (g : CanonGlobal) : CanonGlobal :=
  let js := (coopItems g).map Prod.fst
  { g with incomes := g.incomes.zipIdx.filterMap fun (x, i) =>
      if coopMarker (js.getD i .null) then none else some x }


def families : List Family := [capF, coopF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String := stackUnsupported (withoutCoopItems g) ++ coopNotes g

example (args : List String) (c : Canon) : capF.run args (CanonGlobal.ofCanon c) [] = [] := stackFamily_legacy _ _ args c []
#guard (capF.run [] { id := "g", household := { id := "g" } } []).length == 0

end BoGlobal.Capital
