import ZwGlobal.Model
import ZwGlobal.Y2026.Consumption
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Zimbabwe: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/zw.json` (research F: Finance Act 2025 No. 7 of 2025; ZIMRA public notices of 2026 via the Internet Archive). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/zw_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unchanged (A): Finance Act 2025 leaves Part I | |
| 5111 VAT | changed (A): 15 % -> 15,5 % from 1.1.2026 (Finance Act 2025 s. 34) | `Y2026.Consumption` |
| 1200 CIT | unchanged (A) | |
| stamp duty, ZINARA, dividends | unknown (research C) | |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): 3 arm(s) whose every tax-prefix drop was vacuous are `.same` again: each dropped tax is made at one site, in a def the arm's 2025 family does not reach (agentD12/vac3.py R1-R6), so the filter kept every charge and `Family.reuse` cites the evidence exactly as the arm did.

L057 (reviewer D12 2026-12-12): in 1 `.replace` arm(s) of year families the tax-prefix drop was vacuous and is gone (1 generated wrapper(s) now `.replace (LIST)`): each dropped tax is made only in defs those families do not reach (agentD12/vac4.py), so the filter kept every charge.
-/

namespace ZwGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((ZwGlobal.model.families.filter fun f => ["1200 Corporate income tax", "4400 Stamp duty on the registration of acquisitions of immovable property (Item 6 (1) marginal bands)", "1100 Resident shareholders' tax on dividends (15 %; 10 % on listed securities)", "5111 Value Added Tax"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Vehicle licence fee (ZINARA, 12 months, by mass)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Value Added Tax" => .replace (ZwGlobal.Y2026.consumptionFamilies26)
  | "1200 Corporate income tax" => .same "Income Tax Act [Chapter 23:06] / Finance Act [Chapter 23:04] Schedule to Chapter I Part II company rate 25 % not amended by Finance Act 2025 (No. 7 of 2025; s. 5-6 add only IFC expatriate / BKPO 15 % items, s. 4 a sports-expenditure credit s. 13C from 1.1.2026, not modelled) (research F: Finance Act 2025 (No. 7 of 2025), Veritas copy held from the 2025 build; ZIMRA PN 05, 07, 08 of 2026 via the Internet Archive: A)"
  | "4400 Stamp duty on the registration of acquisitions of immovable property (Item 6 (1) marginal bands)" => .same "Finance Act 2025 (No. 7 of 2025) does not amend Finance Act ss. 15, 17, 19 or Chapter II, and its Income Tax Act schedule amendments touch only definitions; a 2026 Finance Act not screened (reviewer M3, B)"
  | "1100 Resident shareholders' tax on dividends (15 %; 10 % on listed securities)" => .same "Finance Act 2025 (No. 7 of 2025) does not amend Finance Act ss. 15, 17, 19 or Chapter II, and its Income Tax Act schedule amendments touch only definitions; a 2026 Finance Act not screened (reviewer M3, B)"
  | "5200 Vehicle licence fees (ZINARA; annual, by vehicle mass, in US$)" =>
    .same "ZINARA licensing page (IA 21.10.2026) still applies SI 67 of 2024 with the same US$ index by mass (reviewer M5, B)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Finance Act [Chapter 23:04] Schedule to Chapter I Part I (individual bands and credits) not amended by Finance Act 2025 (No. 7 of 2025; s. 5-6 add only the IFC expatriate 15 % item); ZIMRA tax-tables page lists no 2026 table (live 22.11.2026) (research F: Finance Act 2025 (No. 7 of 2025), Veritas copy held from the 2025 build; ZIMRA PN 05, 07, 08 of 2026 via the Internet Archive: A); year of assessment = calendar 2026",
    families := familyYear,
    absent := [],
    notes := ["Zimbabwe 2026: kernel 2.10.0 dated model; family statuses in ZwGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => ZwGlobal.Y2026.consumptionNotes26 g ++ ZwGlobal.corporateNotes g ++ ZwGlobal.otherNotes g ++ droppedNotes args g }

/-- Finance Act [Chapter 23:04] s. 38: "twenty United States cents for each United States dollar of the capital gain" (20 per 100). -/
def cgtRatePct : Int := 20

/-- Capital gains tax on a household's stated capital gains (2 Dec 2026). Capital Gains Tax Act [Chapter 23:01]
s. 6: «There shall be charged, levied and collected ... a capital gains tax in respect of the capital gains, as
defined in this Part, received by or accrued to or in favour of any person during any year of assessment»; Finance
Act [Chapter 23:04] s. 38 (b) (consolidation to 1 December 2024, zimra.co.zw; Finance Act No. 7 of 2025 leaves it
unchanged; read 2 Dec 2026): «in respect of a specified asset acquired after the 22nd February, 2019, at the rate
of ... $ 0.20 for each dollar of the capital gain». The household's `capitalGains` is the capital gain so
determined and is charged 20 %. Not distinguished, for want of the facts: an asset acquired before 22 February 2019
(5 % of the gross capital amount, s. 38 (a)); listed securities (a final 1 % of the sale price withheld, s. 39 (a));
the exemptions of s. 10 of the Act; and the special capital gains tax of s. 30C (Finance Act No. 7 of 2025 s. 51,
from 1 January 2026: 20 % of the value of a transfer of shares in a land-holding entity, on the transferee). -/
def capitalGainsTax26 : Family :=
  { name := "1100 Capital gains tax", covers := [.pit],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let cg := max (TaxKernel.K.«capitalGains».int g.household.raw) (TaxKernel.K.«capitalGains».int g.raw)
      if cg ≤ 0 then [] else
      [flatCharge .pit "Capital gains tax (20 % of the capital gain)" (divR .down (cgtRatePct * cg) 100) (base := cg)
        (statute := "Capital Gains Tax Act [Chapter 23:01] s. 6; Finance Act [Chapter 23:04] s. 38 (b): 20 % of the capital gain on a specified asset acquired after 22 February 2019")] }

def model : GlobalModel :=
  { ZwGlobal.model.forYear plan with
    families := (ZwGlobal.model.forYear plan).families ++ [capitalGainsTax26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ZwGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D12: on the base and year models, picking a family by its typed id (`isFamily`) selects exactly the families its name did)
#guard ZwGlobal.model.families.all fun f => (f.name == ZwGlobal.stampImmovable.name) == f.isFamily ZwGlobal.stampImmovable
#guard model.families.all fun f => (f.name == ZwGlobal.stampImmovable.name) == f.isFamily ZwGlobal.stampImmovable
#guard ZwGlobal.model.families.all fun f => (f.name == ZwGlobal.zinara.name) == f.isFamily ZwGlobal.zinara
#guard model.families.all fun f => (f.name == ZwGlobal.zinara.name) == f.isFamily ZwGlobal.zinara
end ZwGlobal.Y2026

namespace ZwGlobal
open TaxKernel TaxKernel.Global

/-- Zimbabwe with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end ZwGlobal
