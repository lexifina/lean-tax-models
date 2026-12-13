import TaxKernel.Global2
import TaxKernel.Keys

/-!
# TaxKernel.Global2.Benefits (2.18.0, 2026-11-24): benefits a model computes from the whole entity

`computeGlobal` takes `benefits` from the 1.x line only (`jInt pj "benefits"`), so a benefit that depends on inputs the
1.x household does not hold (assets, pension amounts, other `--global` records: means-tested pensions, allowances with
an assets test) could not be booked (cover/KERNEL_REQ.md, WP: AU Social Security Act 1991 Pt 2.2, KR 기초연금법 5조).

**Additive, nothing imports this module.** A model that wants it imports `TaxKernel.Global2.Benefits` and wraps its
`GlobalModel` (each year's model of a `DatedModel`) with `m.withBenefits rules`. Every runner (`globalMain`,
`datedMain`, `gainsMain`, periods and headings) computes through `computeGlobal`, which reads the PIT line of the
routed household; `withBenefits` therefore works through `route` and `pit` and needs no runner change:

* `route`: the rules are evaluated on the whole entity; when at least one applies, their items ride on the routed
  household's `raw` under the reserved key `benefitKey` (`"__familyBenefits"`);
* `pit`: the key is removed before the model's own PIT runs (so the 1.x model sees exactly the household it saw
  before), and the line's `"benefits"` becomes the 1.x benefits plus the items' total; the items are listed in the
  line as `"familyBenefits": [{name, amount, statute}]`.

A line where no rule applies (every line before 2.18.0; every rule returns `none` when its inputs are absent) gives
the model's output byte for byte (`withBenefits_computeGlobal`). A company-only entity gets no benefits (as 2.2.0).
Amounts are whole units of the model's currency a year, as the 1.x `benefits` field.
-/

namespace TaxKernel.Global
open Lean TaxKernel

/-- One benefit computed from the whole entity: `amount g = none` when it does not apply (or its inputs are absent;
list those with `notes`), else the annual amount. -/
structure BenefitRule where
  name : String
  statute : String
  amount : CanonGlobal → Option Int
  /-- what the entity lacks for the rule (for the model's `unsupported`) -/
  notes : CanonGlobal → List String := fun _ => []

/-- The reserved key that carries the items from `route` to `pit`. -/
def benefitKey : String := "__familyBenefits"

/-- The applicable items (name, amount, statute); none for a company-only entity. -/
def benefitItems (rs : List BenefitRule) (g : CanonGlobal) : List (String × Int × String) :=
  if g.companyOnly then [] else rs.filterMap fun r => (r.amount g).map fun a => (r.name, a, r.statute)

def benefitItemsJson (items : List (String × Int × String)) : Json :=
  Json.arr (items.map fun (n, a, s) =>
    Json.mkObj [("name", Json.str n), ("amount", Lean.toJson a), ("statute", Json.str s)]).toArray

def benefitTotal (items : List (String × Int × String)) : Int := isum (items.map fun (_, a, _) => a)

/-- Notes of every rule (for `unsupported`). -/
def benefitNotes (rs : List BenefitRule) (g : CanonGlobal) : List String := rs.flatMap (·.notes g)

/-- Does the household carry items? -/
def hasBenefitCarrier (c : HouseholdLine) : Bool :=
  match c.raw.getObjVal? benefitKey with
  | .ok _ => true
  | .error _ => false

/-- The household without the carrier key (the object minus that key; other JSON unchanged). -/
def stripBenefitCarrier (c : HouseholdLine) : HouseholdLine :=
  match c.raw with
  | .obj kvs => { c with raw := .obj (kvs.erase benefitKey) }
  | _ => c

/-- Wrap a model: benefits computed from the whole entity added to the PIT line's `benefits`. -/
def GlobalModel.withBenefits (m : GlobalModel) (rs : List BenefitRule) : GlobalModel :=
  { m with
    route := fun g =>
      let c := m.route g
      let items := benefitItems rs g
      let carrier := Json.mkObj [("total", Lean.toJson (benefitTotal items)), ("items", benefitItemsJson items)]
      if items.isEmpty then c else { c with raw := c.raw.setObjVal! benefitKey carrier },
    pit := fun args c =>
      if hasBenefitCarrier c then
        let carrier := (c.raw.getObjVal? benefitKey).toOption.getD Json.null
        let j := m.pit args (stripBenefitCarrier c)
        let items := (carrier.getObjVal? TaxKernel.K.«items».name).toOption.getD (Json.arr #[])
        (j.setObjVal! TaxKernel.K.«benefits».name (Lean.toJson (jInt j TaxKernel.K.«benefits».name + jInt carrier TaxKernel.K.«total».name))).setObjVal!
          TaxKernel.K.«familyBenefits».name items
      else m.pit args c }

/-- The kernel version of this part (printed by nothing; the exes keep their version strings). -/
def kernelVersionBenefits : String := "TaxKernel 2.18.0 (2026-11-24)"

namespace GlobalModel
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem withBenefits_route_none (m : GlobalModel) (rs : List BenefitRule) (g : CanonGlobal)
    (h : benefitItems rs g = []) : (m.withBenefits rs).route g = m.route g := by
  simp [withBenefits, h]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem withBenefits_pit_plain (m : GlobalModel) (rs : List BenefitRule) (args : List String) (c : HouseholdLine)
    (h : hasBenefitCarrier c = false) : (m.withBenefits rs).pit args c = m.pit args c := by
  simp [withBenefits, h]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **Absent by default**: on an entity where no rule applies (and whose input does not use the reserved key), the
wrapped model gives exactly the model's output (every field: charges, benefits, pit line, notes). -/
theorem withBenefits_computeGlobal (m : GlobalModel) (rs : List BenefitRule) (args : List String) (g : CanonGlobal)
    (h : benefitItems rs g = []) (hk : hasBenefitCarrier (m.route g) = false) :
    (m.withBenefits rs).computeGlobal args g = m.computeGlobal args g := by
  have hr := withBenefits_route_none m rs g h
  have hp := withBenefits_pit_plain m rs args (m.route g) hk
  simp only [computeGlobal, pitChargesFor, hr, hp]
  rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- No rule, no change. -/
theorem withBenefits_nil (m : GlobalModel) (args : List String) (g : CanonGlobal)
    (hk : hasBenefitCarrier (m.route g) = false) :
    (m.withBenefits []).computeGlobal args g = m.computeGlobal args g :=
  withBenefits_computeGlobal m [] args g (by simp [benefitItems]) hk

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- A company-only entity never gets items. -/
theorem benefitItems_companyOnly (rs : List BenefitRule) (g : CanonGlobal) (h : g.companyOnly = true) :
    benefitItems rs g = [] := by
  simp [benefitItems, h]

end GlobalModel

/-! ## Toy calls -/

private def toyPit : List String → HouseholdLine → Json := fun _ c =>
  Json.mkObj [("id", Json.str c.id), ("incomeTax", Lean.toJson (10 : Int)), ("benefits", Lean.toJson (100 : Int)),
    ("sawKey", Lean.toJson (hasBenefitCarrier c))]

private def toy : GlobalModel := { code := "ZZ", currency := "ZZD", pit := toyPit }

/-- a benefit paid when the entity declares no assets above 1000 (an assets test), 50 a year -/
private def assetsTest : BenefitRule :=
  { name := "test pension", statute := "Toy Act s. 1",
    amount := fun g => if g.assets.isEmpty then none
                       else if isum (g.assets.map (·.value)) ≤ 1000 then some 50 else some 0 }

private def hh (id : String) : HouseholdLine := { id, raw := Json.mkObj [("id", Json.str id)] }
private def gNone : CanonGlobal := { id := "n", household := hh "n" }
private def gLow : CanonGlobal := { id := "l", household := hh "l", assets := [{ kind := .deposits, value := 800 }] }
private def gHigh : CanonGlobal := { id := "h", household := hh "h", assets := [{ kind := .deposits, value := 5000 }] }
private def gCo : CanonGlobal := { gLow with id := "c", entity := .company }

private def run (g : CanonGlobal) : OutGlobal := (toy.withBenefits [assetsTest]).computeGlobal [] g

-- no assets: the rule does not apply; the output is the model's, byte for byte
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (run gNone).toJson.compress == (toy.computeGlobal [] gNone).toJson.compress
#guard (run gNone).benefits == 100
-- assets 800: 100 from the 1.x line + 50; the PIT model never sees the carrier key
#guard (run gLow).benefits == 150
#guard (run gLow).pit.getObjValD TaxKernel.K.«sawKey».name == Lean.toJson false
#guard ((run gLow).pit.getObjValD TaxKernel.K.«familyBenefits».name).compress ==
  "[{\"amount\":50,\"name\":\"test pension\",\"statute\":\"Toy Act s. 1\"}]"
-- the charges are the model's
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (run gLow).total == (toy.computeGlobal [] gLow).total
-- assets 5000: the rule applies with 0
#guard (run gHigh).benefits == 100
-- a company-only entity: no benefits
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (run gCo).benefits == 0
#guard benefitNotes [assetsTest] gLow == []

end TaxKernel.Global
