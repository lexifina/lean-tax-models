import NzGlobal.Model

/-!
# New Zealand: tax year 2024 (= 2024-25, 1 April 2024 to 31 March 2025; kernel 2.10.0 `GlobalModel.forYear`) (QA fix 2026-11-22)

The 2025 key is the tax year from 1 April 2025; this key covers the tax year in force on 1 January 2025 (PLAN: every fiscal
year overlapping 1 Jan 2025 to 22 Nov 2026). PIT: the vendored 1.x model reads the household's year and carries the
2024-25 parameters (NzTax/Basic.lean y2024: the Taxation (Budget Measures) Act 2024 composite rates and IETC, ACC levy 2024-25; NzTax/Checks.lean #guards): `.same`. The stacked bright-line family is rebuilt for 2024-25 (`stacked24`, builder 6, disposals from 1.7.2024). The ordinary company rate is now read in Schedule 1 Part A clause 2, with its
2011-12 onward application notes. Other families are unknown (grade C, listed
"<tax>: 2024 not modelled (grade C)"). A line reaches this key with `"year": 2024` or a date in 2024.
-/

namespace NzGlobal.Y2024
open TaxKernel TaxKernel.Global


/-- Bright-line test for 2024-25 (builder 6, reviewer follow-up to kernel 2.13.1): Income Tax Act 2007 s. CB 6A as
replaced on 1 July 2024 by the Taxation (Annual Rates for 2023-24, Multinational Tax, and Remedial Matters) Act 2024
(2024 No 11) s. 8 (3) (history note in `nz/law/wb/ita2007_partCB_wb20260714.html`; the application rule s. 8 (4) is not
read: taken as disposals dated from 1.7.2024): residential land disposed of within 2 years is income, main home
excluded (s. CB 16A, replaced on 1.7.2024 by s. 12 (5)). The same text as the 2025 key (`NzGlobal.Stack.brightLine`),
stacked on the 2024-25 PIT (the 1.x model's 2024-25 composite rates, read from the household year). Disposals dated
before 1.7.2024 (the 10-year / 5-year tests) are not modelled (grade C note). -/
def brightLine24 : StackRule :=
  { NzGlobal.Stack.brightLine with
    statute := "Income Tax Act 2007 s. CB 6A (1), (2) as replaced on 1 July 2024 by the Taxation (Annual Rates for 2023-24, Multinational Tax, and Remedial Matters) Act 2024 (2024 No 11) s. 8 (3); s. CB 16A (1) (main home; replaced on 1 July 2024 by s. 12 (5)); rates: Sch. 1 Part A, 2024-25 composite rates (1.x model)" }

/-- The stacked family of key 2024, only for disposals dated from 1 July 2024. -/
def stacked24 : List Family :=
  ((NzGlobal.model0.withStack [brightLine24]).families.filter (·.id == some TaxKernel.Global.stackFamilyId)).map fun f =>
    { f with run := fun a g p => if eventDate g < "2024-07-01" then [] else f.run a g p }

def blLine (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default

def blDue (date : String) (held : Nat) : List Int :=
  let g := blLine ("{\"id\":\"b\",\"schema\":\"global/2.0\",\"date\":\"" ++ date ++ "\",\"household\":{\"id\":\"b\",\"year\":2024,\"adults\":[{\"age\":40,\"wages\":40000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":610000,\"cost\":600000,\"heldMonths\":" ++ toString held ++ "}]}")
  ((stacked24.flatMap fun f => f.run [] g []).filter (·.tax.startsWith "Bright-line")).map (·.due)

-- wages 40 000 + bright-line gain 10 000 on the 2024-25 1.x scale: tax(50 000) - tax(40 000) = 7 430 - 5 425 = 2 005
-- (composite rates and independent earner tax credit of 2024-25; the 2025-26 key gives 1 750 on the same case)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard blDue "2025-02-01" 12 == [2005]
#guard blDue "2024-07-01" 12 == [2005]
#guard blDue "2024-06-30" 12 == []
#guard blDue "2025-03-31" 23 == [2005]
-- held 24 months: outside the 2-year test (the 2025 key books the charge with 0 due, as here)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard blDue "2025-03-31" 24 == [0]

/-- Disposals of land dated 1 April - 30 June 2024 fall under the pre-1.7.2024 tests: listed grade C. -/
def pre0724 (g : CanonGlobal) : List String :=
  if eventDate g < "2024-07-01" && g.entity != .company && g.disposals.any (fun d => [AssetKind.home, .realEstate, .land].contains d.kind) then
    ["1100 Bright-line test: residential land: disposals dated before 1 July 2024 (10-year / 5-year tests of s. CB 6A before its replacement) not modelled (grade C)"]
  else []

/-- Ordinary company rate for 2024-25: Income Tax Act 2007 Schedule 1 Part A
clause 2 is 28 %. The official held version of 10 July 2026 records the
2010 s.97(1) and 2011 s.136(2) amendments as applying from 2011-12 onward.
Source: https://www.legislation.govt.nz/act/public/2007/0097/latest/whole.html
Held: nz/law/nz_ita2007_sch_wb20260719.html. Withholding and dividend
imputation for this year have not been read and are not added here. -/
def corporate24 : Family :=
  { name := "1200 corporate income tax and withholding", covers := [.cit],
    run := fun _ g _ => if g.entity != .company then [] else
      [Corporate.cit.citCharge g.company
        "Income Tax Act 2007 Sch.1 Part A cl.2: 28%; 2010 s.97(1), 2011 s.136(2), applying from2011-12 onward; 2024-25 ordinary company tax"] }

def plan : YearPlan :=
  { year := 2024,
    pit := .same "NzTax (vendored 1.x) 2024-25 parameters (NzTax/Basic.lean y2024, Checks.lean: Taxation (Budget Measures) Act 2024), read by the 1.x model from the household year",
    notes := ["New Zealand 2024 (= 2024-25): kernel 2.10.0 dated model (QA fix 2026-11-22); PIT from the 1.x 2024-25 parameters; ordinary company income tax28%read; other families not read (grade C)"],
    families := fun n => if n == "1100 income stacked on the 1.x income tax" then .replace stacked24
      else if n == "1200 corporate income tax and withholding" then .replace [corporate24] else .unknown,
    keepUnsupported := false,
    unsupported := fun _ g => pre0724 g ++
      (if g.entity == .company then
        ["2024-25: non-resident withholding and dividend imputation/participation credits not modelled; ordinary company tax before those credits"] else []) }

def model : GlobalModel := NzGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard model.year == 2024
#guard (NzGlobal.model.families.filter (!plan.isUnknown ·)).map (·.name) == ["1200 corporate income tax and withholding", "1100 income stacked on the 1.x income tax"]

-- provenance: property (L057 reviewer D13: on these family lists, picking the kernel stacking family by its typed id (stackFamilyId) selects exactly the families its printed name did)
#guard (NzGlobal.model0.withStack [NzGlobal.Y2024.brightLine24]).families.all fun f => (f.name == "1100 income stacked on the 1.x income tax") == (f.id == some TaxKernel.Global.stackFamilyId)
end NzGlobal.Y2024
