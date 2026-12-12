import IlGlobal.Model
import IlGlobal.Y2026.PitLine
import IlGlobal.Y2026.Consumption
import IlGlobal.Y2026.Vehicles

/-!
# Israel: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/il.json` (NII tables from 1.1.2026; ITO freeze notes). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/il_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | changed: NII band 7,703, ceiling 51,910, child allowance 173 / 219, health 5.17 % (copy IlTax26) | `Y2026.PitLine` |
| 2200 employer NI | changed: band 7,703, ceiling 51,910 | `Y2026.social26` |
| other families | unknown |
-/

namespace IlGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def y26StaticRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j

def y26StaticInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := y26StaticRaw g.raw, household := { g.household with year := 2025, raw := y26StaticRaw g.household.raw } }

def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 מס חברות" =>
    .same "ITO s. 126 (23 %) last amended 5777 (2017), no 5786 amendment; he.wikisource consolidations read 2026-11-22 (per-section amendment lists; reviewer D2) (B)"
  | "4400 מס רכישה" =>
    .same "Real Estate Taxation Law s. 9 no 5786 amendment (last 5785, the freeze law); s. 9(ג2): bands not indexed in tax years 2025-2027; he.wikisource consolidations read 2026-11-22 (per-section amendment lists; reviewer D2) (B)"
  | "5111 מס ערך מוסף" =>
    .same "VAT Law: the 5786 amendments touch ss. 1 and 4 only; the 18 % general rate (s. 2, rate order) not amended; he.wikisource consolidations read 2026-11-22 (per-section amendment lists; reviewer D2) (B)"
  | "5121 מס קנייה / בלו על דלק" => .replace [IlGlobal.Y2026.fuel26]
  | "2200 national insurance (employer)" => .replace IlGlobal.Y2026.socialFamilies26
  | "Income tax on capital income and gains (routed)" => .replace [IlGlobal.Y2026.capital26]
  | "4100 ארנונה כללית (מגורים)" =>
    .same "he.wikisource history of the Arrangements Law 1992 (Reshumot-linked consolidation): after revision 2969718 (24.12.2025, which the 2025 build read: ss. 7-9 identical to the 2024 text; amendment 20 adds s. 12(ז) discounts only) the only edit up to 2026-11-23 is revision 3007545 (22.4.2026, \"פקעה\") ... (Reviewer R1; builder B1, A)"
  | "5200 אגרת רישיון רכב (vehicle licence fee)" => .replace IlGlobal.Y2026.Vehicles.families
  | "5123 customs import duty (WTO IDB 2025)" => .replace ((IlGlobal.model.families.filter (·.name == "5123 customs import duty (WTO IDB 2025)")).map fun f =>
      { f with run := fun a g p => (f.run a (y26StaticInput g) p).map fun ch =>
          { ch with statute := ch.statute ++ "; carried forward, 2026 unverified; excluded2025 family retained with2025 calendar input" } })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (k26.computeWith args c).toJson) evidence,
    families := familyYear,
    absent := [],
    notes := ["Israel 2026: kernel 2.10.0 dated model; family statuses in IlGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ fuelUnsupported26 g ++ IlGlobal.Y2026.Vehicles.unsupported26 g }

def model : GlobalModel := IlGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (IlGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end IlGlobal.Y2026

namespace IlGlobal
open TaxKernel TaxKernel.Global

/-- Israel with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

end IlGlobal
