import ThGlobal.Model
import ThGlobal.Y2026.Consumption
import ThGlobal.Y2026.Social
import ThGlobal.Y2026.Pit
import ThGlobal.FamilyIds

/-!
# Thailand: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/th.json` (SSO wage-base regulation B.E. 2568). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/th_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unknown (grade C): Revenue Code s. 48 schedule and allowances not re-read for 2026 |
| 2200 employer | changed (B): wage base cap 17,500 a month | `Y2026.Social` |
| other families | unknown (research unknown) |
| PIT (1.x) | changed (B): social security ceiling 17,500; ss. 42 bis, 47, 48 unchanged (A) | `Y2026.Pit` |
| 1200 CIT and WHT, 1100 capital, 4400 SBT | unchanged |
| 5111 VAT, 5121 excise | VAT unchanged (7 %); excise changed A (builder 6, research H6 th 3: E20 0.358 baht/l from 28.10.2026, ฉบับที่ 47; `Y2026.Consumption`); vehicle tax filtered out (C) |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).
-/

namespace ThGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((ThGlobal.model.families.filter fun f => ["5111 ภาษีมูลค่าเพิ่ม; 5121 ภาษีสรรพสามิต"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ([] : List String).any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def y26StaticRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j

def y26StaticInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := y26StaticRaw g.raw, household := { g.household with year := 2025, raw := y26StaticRaw g.household.raw } }

def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 corporate income tax and withholding" =>
    .same "Revenue Code ss. 65-76 and rate schedule (2) (a) 20 %, (b)/(c) non-resident 15 % / 10 %, s. 70, as on the RD consolidated page updated 14-07-2026 (no amending Act after No. 52, B.E. 2562); Royal Decrees B.E. 2568-2569 (Nos. 800-812) are targeted exemptions (reviewer D)"
  | "1100 capital income (final/schedular)" =>
    .same "Revenue Code s. 48 (3) and s. 50 (2) (15 % interest, 10 % dividends) as on the RD consolidated ss. 38-64 page updated 17-11-2026; no amending Act after No. 52; Royal Decrees Nos. 800-812 change no rate (reviewer D)"
  | "4400 securities transaction tax" =>
    .same "Royal Decree No. 764 (SBT on SET share sales) and s. 91/2 not amended by any Royal Decree of B.E. 2568-2569 on the RD list to No. 812 (reviewer D; decree 764's own rate steps not re-read: B)"
  | "2200 employer social contributions" => .replace ThGlobal.Y2026.Social.families26
  | "5111 ภาษีมูลค่าเพิ่ม; 5121 ภาษีสรรพสามิต" => .rework (fun f =>
      { f with run := fun a g p => (((f.run a g p).filter fun ch => ch.oecd != .excise).map fun ch => { ch with statute := ch.statute ++ (if (["ภาษีรถประจำปี"].any fun t => ch.tax.startsWith t) then "; 2026: carried forward, 2026 unverified (Y26, 2026-11-26)" else "; 2026: Revenue Code s. 80: 7 % (6.3 % + local 1/9) kept all of 2026: Royal Decree No. 799 to 30 Sep 2026 and No. 807 (B.E. 2569, per its title on the RD list) extending the reduction to 30 Sep 2027 (reviewer D; decree text not read: B)") }) ++ ThGlobal.Y2026.excise26 g })
  | "4400 SBT / stamp duty on property sales" =>
    .same "Revenue Code ss. 91/2 (6), 91/6 (3) SBT 3.0 % on rd.go.th (updated 8.7.2026, no 2025-26 amendment noted); stamp-duty schedule served as current on 22.11.2026 (reviewer H6, B)"
  | "4300 inheritance tax, gift tax" =>
    .same "Inheritance Tax Act B.E. 2558 s. 16 (10 %, 5 % for ascendants and descendants): the Revenue Department page (updated 20.2.2026) lists no amending act (reviewer H6, B); gift tax: Revenue Code gift tax (s. 42 (27), (28), s. 48 (6), (7): 5 % above the exempt slices) unchanged in 2026 (evidence A); entry B; gifts from the spouse in the 20 m baht slice of s. 42 (27) since the 2025 fix (FINDINGS TH 2025-FIX-1)"
  | "4100 recurrent taxes on immovable property" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | "5123 customs import duty (WTO IDB 2025)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a (y26StaticInput g) p).map fun ch =>
          { ch with statute := ch.statute ++ "; carried forward, 2026 unverified; excluded2025 family retained with2025 calendar input" } })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (Pit.k26.computeWith args c).toJson) Pit.evidence,
    families := familyYear,
    absent := [{ oecd := .wealth, why := "PwC Worldwide Tax Summaries thailand, last reviewed 24 August 2026 (research/src/th/r14/pwc_*.html), individual other taxes: \"There are no net wealth/worth taxes in Thailand.\" Grade B. (builder B13)" }, { oecd := .payroll, why := "PwC Worldwide Tax Summaries thailand, last reviewed 24 August 2026 (research/src/th/r14/pwc_*.html), corporate other taxes (payroll taxes): only PIT withholding by employers and social security co ... (builder B13)" }],
    notes := ["Thailand 2026: kernel 2.10.0 dated model; family statuses in ThGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => ThGlobal.Consumption.unsupported args g ++ droppedNotes args g }

/-- Land Office fee for registering the transfer of a sale (2 Dec 2026). Ministerial Regulation No. 47 (B.E. 2541)
under the Act Promulgating the Land Code B.E. 2497, clause 2 (7) (ก), as set out on the Department of Lands fee page
(dol.go.th, read 2 Dec 2026): «ค่าจดทะเบียนสิทธิและนิติกรรมมีทุนทรัพย์ เรียกตามราคาประเมินทุนทรัพย์ ร้อยละ 2».
Civil and Commercial Code s. 457: the fees of a contract of sale are borne by buyer and seller equally, so the buyer's
share is half. Ministry of Finance news release 55/2569 of 30 June 2026 (cabinet resolution of that day, in force to
30 June 2570 (2027), continuing the measure that ran to 30 June 2569): the fee is 0.01 % for a dwelling whose sale
price and appraised value do not exceed 7 million baht, bought by a natural person of Thai nationality. The base is
`assessed` (the appraised value) where given, otherwise the price. Thai nationality is not an input: a purchase not
marked `nonResident` by a household is taken as a Thai buyer's. The seller's specific business tax (3.3 %), stamp duty
and withholding income tax are not the buyer's and are not booked; the mortgage fee is not an input. -/
def transferFee26 : Family :=
  { name := "4400 Land Office transfer registration fee (buyer's half)", covers := [.transactions],
    run := fun _ g _ =>
      g.purchases.zipIdx.filterMap fun (p, i) =>
        if !p.kind.isRealEstate then none else
        let base := if p.assessed < 0 then p.price else p.assessed
        let reduced := g.entity != .company && p.kind == .home && !p.nonResident && p.price ≤ 7000000 && base ≤ 7000000
        let fee := if reduced then divR .up base 10000 else divR .up (2 * base) 100
        let share := divR .up fee 2
        if share ≤ 0 then none else
        some (flatCharge .transactions (if reduced then "Transfer registration fee (0.01 %, buyer's half)" else "Transfer registration fee (2 %, buyer's half)") share
          (event := s!"purchase {i + 1}") (base := base)
          (statute := "Ministerial Regulation No. 47 (B.E. 2541) under the Land Code, clause 2 (7) (ก): 2 % of the appraised value; Civil and Commercial Code s. 457 (borne equally); 0.01 % for a dwelling up to 7 million baht bought by a Thai natural person (Ministry of Finance release 55/2569, to 30 June 2570)")) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((transferFee26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 3000000 }] } []).map (·.due)) == [150]
#guard ((transferFee26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 10000000 }] } []).map (·.due)) == [100000]

def model : GlobalModel :=
  { ThGlobal.model.forYear plan with
    families := (ThGlobal.model.forYear plan).families ++ [transferFee26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ThGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["5111 ภาษีมูลค่าเพิ่ม; 5121 ภาษีสรรพสามิต", "5123 customs import duty (WTO IDB 2025)"].all fun n => (ThGlobal.model.families.filter (·.name == n)).length == 1
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard ThGlobal.model.families.all fun f => (f.name == "1200 corporate income tax and withholding") == (f.id == some ThGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding)
#guard model.families.all fun f => (f.name == "1200 corporate income tax and withholding") == (f.id == some ThGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding)

/-- L057 (reviewer D14 2026-12-12): consumption inputs for the typed-drop guard below: every good, a household and a company
selling it, 2025 and 2026 (60 lines, all parsed). -/
private def d14Probe : List TaxKernel.Global.CanonGlobal :=
  (["food", "nonAlcoholic", "beer", "wine", "spirits", "cigarettes", "tobaccoOther", "clothing", "electricity", "gas", "petrol", "diesel", "heatingOil", "restaurants", "other"].flatMap fun good =>
    [2025, 2026].flatMap fun y => ["household", "company"].map fun e =>
      s!"\{\"schema\":\"global/2.0\",\"entity\":\"{e}\",\"year\":{y},\"id\":\"p\",\"household\":\{\"id\":\"h\",\"adults\":[\{\"age\":40,\"wages\":60000}],\"children\":[]},\"company\":\{\"turnover\":1300000,\"profit\":200000,\"sales\":[\{\"good\":\"{good}\",\"net\":100000}]},\"consumption\":[\{\"good\":\"{good}\",\"amount\":200000,\"quantity\":100000,\"abvBp\":{if good == "beer" then 500 else if good == "spirits" then 4000 else if good == "wine" then 1200 else 0}}]}").filterMap fun l =>
    match (Lean.Json.parse l).bind TaxKernel.Global.parseGlobal with
    | .ok g => some g
    | .error _ => none

-- provenance: property (L057 reviewer D14: on d14Probe the typed excise test (kernel ExciseRule.toCharge_oecd, filter_excise_eq_prefix) and the tax-prefix test it replaced agree on every charge of the family; the probe makes excise charges)
#guard d14Probe.length == 60 && (ThGlobal.model.families.filter (·.name == "5111 ภาษีมูลค่าเพิ่ม; 5121 ภาษีสรรพสามิต")).all (fun f => d14Probe.all fun g => (f.run [] g []).all fun ch => (ch.oecd == .excise) == (["ภาษีสรรพสามิต"].any fun t => ch.tax.startsWith t)) && (ThGlobal.model.families.filter (·.name == "5111 ภาษีมูลค่าเพิ่ม; 5121 ภาษีสรรพสามิต")).any (fun f => d14Probe.any fun g => (f.run [] g []).any (·.oecd == .excise))
end ThGlobal.Y2026

namespace ThGlobal
open TaxKernel TaxKernel.Global

/-- Thailand with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end ThGlobal
