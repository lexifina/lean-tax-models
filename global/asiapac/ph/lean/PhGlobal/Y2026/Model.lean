import PhGlobal.Model

/-!
# Philippines: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/ph.json` (reviewer D2, pass 5: 2025-26 Republic Acts and EOs to EO 124). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ph_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unchanged (tax part A; PhilHealth, Pag-IBIG B) |
| every family | unchanged (reviewer D2; A or B) |
| 3000, 4200 | not levied (B) |
-/

namespace PhGlobal.Y2026
open TaxKernel TaxKernel.Global


/-- Retain the represented2025 contribution rules on the2026 key.
The latestbaseline adds companypayroll, salarygrading, EC andself-paidhealth;
its hard2025 guards require a yearadapter. These rules are carried forward,
2026 unverified; the statutory dates and eligibility need a separate review. -/
def carriedSocial (n : String) : List Family :=
  (PhGlobal.Social.families.filter (fun f => f.name == n)).map fun f =>
    { f with run := fun a g p =>
      (f.run a { g with year := 2025 } p).map fun ch =>
        { ch with statute := ch.statute ++ "; carried forward, 2026 unverified" } }

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 corporate income tax and withholding" =>
    .same "NIRC s. 27 (A) 25 % / 20 % and s. 28 (B) as amended by RA 12214 untouched in 2025-26; 2025-26 Republic Acts read in full (lawphil ra2025/ra2026 to RA 12325, 4 Sep 2026; philippines-law laws.csv): NIRC amended only by RA 12214 (in the 2025 model), RA 12235, RA 12253, RA 12316 (reviewer D2) (A)"
  | "1100 capital income (final/schedular)" =>
    .same "NIRC ss. 24 (B), 25, 27 (D), 28 as amended by RA 12214 (from 2025-07-01) hold all 2026; 2025-26 Republic Acts read in full (lawphil ra2025/ra2026 to RA 12325, 4 Sep 2026; philippines-law laws.csv): NIRC amended only by RA 12214 (in the 2025 model), RA 12235, RA 12253, RA 12316 (reviewer D2) (A)"
  | "1100 capital gains" =>
    .same "NIRC ss. 24 (C)-(D), 27 (D), 28 as amended by RA 12214 hold all 2026; 2025-26 Republic Acts read in full (lawphil ra2025/ra2026 to RA 12325, 4 Sep 2026; philippines-law laws.csv): NIRC amended only by RA 12214 (in the 2025 model), RA 12235, RA 12253, RA 12316 (reviewer D2) (A)"
  | "1100 Capital gains tax on real property (6 % of the selling price)" =>
    .same "NIRC s. 24 (D) 6 % untouched in 2025-26; 2025-26 Republic Acts read in full (lawphil ra2025/ra2026 to RA 12325, 4 Sep 2026; philippines-law laws.csv): NIRC amended only by RA 12214 (in the 2025 model), RA 12235, RA 12253, RA 12316 (reviewer D2) (A)"
  | "4400 stock transaction tax (s. 127 (A))" =>
    .same "NIRC s. 127 (A) 0.1 % (RA 12214) holds all 2026; the family takes the rate of the disposal date; 2025-26 Republic Acts read in full (lawphil ra2025/ra2026 to RA 12325, 4 Sep 2026; philippines-law laws.csv): NIRC amended only by RA 12214 (in the 2025 model), RA 12235, RA 12253, RA 12316 (reviewer D2) (A)"
  -- Preserve theexisting2026 output pending its separate dated contribution review.
  -- MF.charges already prices thispremium; retain onecharge, not a secondfamily.
  | "2300 PhilHealth self-employed contributions" => .replace []
  | "2200 employer social contributions" => .replace (carriedSocial "2200 employer social contributions")
  | "2200 SSS employer contribution (social security part)" => .replace (carriedSocial "2200 SSS employer contribution (social security part)")
  | "2200 Pag-IBIG (HDMF) employer contribution" => .replace (carriedSocial "2200 Pag-IBIG (HDMF) employer contribution")
  | "4100 recurrent taxes on immovable property" =>
    .same "RA 7160 ss. 218, 233, 235 (as amended by RA 12001) untouched in 2025-26; Metro Manila ordinances and 2026 market values not read; 2025-26 Republic Acts read in full (lawphil ra2025/ra2026 to RA 12325, 4 Sep 2026; philippines-law laws.csv): NIRC amended only by RA 12214 (in the 2025 model), RA 12235, RA 12253, RA 12316 (reviewer D2) (B)"
  | "4400 transfer duties on property" =>
    .same "NIRC s. 196 and RA 7160 s. 135 untouched in 2025-26 (RA 12214 amended ss. 174, 176, 179 only); city ordinances not read; 2025-26 Republic Acts read in full (lawphil ra2025/ra2026 to RA 12325, 4 Sep 2026; philippines-law laws.csv): NIRC amended only by RA 12214 (in the 2025 model), RA 12235, RA 12253, RA 12316 (reviewer D2) (B)"
  | "4300 estate tax, donor's tax" =>
    .same "NIRC ss. 84 and 99 (6 %) untouched in 2025-26; 2025-26 Republic Acts read in full (lawphil ra2025/ra2026 to RA 12325, 4 Sep 2026; philippines-law laws.csv): NIRC amended only by RA 12214 (in the 2025 model), RA 12235, RA 12253, RA 12316 (reviewer D2) (A)"
  | "5111 VAT, 5121 excise on fuels" =>
    .same "VAT NIRC ss. 106-108 12 % untouched (A); s. 148 gasoline P10/L, diesel P6/L re-enacted by RA 12316 (in force 2026-04-11) with a presidential suspension power; the only order found, EO 114, covers LPG and kerosene only (B: EOs after EO 124 of 8 Sep 2026 not seen); 2025-26 Republic Acts read in full (lawphil ra2025/ra2026 to RA 12325, 4 Sep 2026; philippines-law laws.csv): NIRC amended only by RA 12214 (in the 2025 model), RA 12235, RA 12253, RA 12316 (reviewer D2); MVUC RA 8794 ss. 2-3: no 2025-26 act amends RA 8794 (text not in the repo, not re-read: B)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "NIRC s. 24 (A) (2) (b) schedule from 2023, s. 32 (B) (7) (e) P90,000, s. 24 (B) 20 % / 10 % (RA 12214) hold all 2026 (A); SSS RA 11199 schedule ends with 2025 (A); PhilHealth RA 11223 and Pag-IBIG HDMF Circular 460 not re-read (B); 2025-26 Republic Acts read in full (lawphil ra2025/ra2026 to RA 12325, 4 Sep 2026; philippines-law laws.csv): NIRC amended only by RA 12214 (in the 2025 model), RA 12235, RA 12253, RA 12316 (reviewer D2)",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "No net wealth tax: no 2025-26 Republic Act creates one; 2025-26 Republic Acts read in full (lawphil ra2025/ra2026 to RA 12325, 4 Sep 2026; philippines-law laws.csv): NIRC amended only by RA 12214 (in the 2025 model), RA 12235, RA 12253, RA 12316 (reviewer D2) (B)" },
               { oecd := .payroll, why := "No payroll tax: no 2025-26 Republic Act creates one; 2025-26 Republic Acts read in full (lawphil ra2025/ra2026 to RA 12325, 4 Sep 2026; philippines-law laws.csv): NIRC amended only by RA 12214 (in the 2025 model), RA 12235, RA 12253, RA 12316 (reviewer D2) (B)" }],
    notes := ["Philippines 2026: kernel 2.10.0 dated model; family statuses in PhGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => (if (PhGlobal.Consumption.phBasketActive g && !g.consumption.isEmpty) || (PhGlobal.Consumption.phBusinessActive g && g.entity == .company && !g.company.sales.isEmpty) then ["5111 grade C;5112 grade C: explicit Philippine supply profiles are implemented for2025 only; the2026 statutory classification, registration and percentage-tax conditions are not established for this input. The explicit profile computes no amount; this is not a tax exemption."] else []) ++ (if g.household.adults.any (fun a => a.selfEmployment > 0) then ["PH2026selfhealth: generatedhouseholdlayer prices onePhilHealthpremium using represented2025 monthlyincome floor/cap; carried forward,2026unverified. Newincomeproof/indirectmembership facts are not honoured by that layer; eligibility and mixedemployment require review"] else []) }

def model : GlobalModel := PhGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (PhGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end PhGlobal.Y2026

namespace PhGlobal
open TaxKernel TaxKernel.Global

/-- Philippines with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end PhGlobal
