import LiGlobal.Model
import TaxKernel.Global2
import LiGlobal.FamilyIds

/-!
# LI: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: y2026/research/li.json. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/li_cfg.json`.

| 2025 family | 2026 |
|---|---|
| MWST, Ertragssteuer | unchanged (A) | same |
| PIT | unchanged (B: tariff A, contributions not re-read) | |
| others | unknown | |
-/

namespace LiGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Mehrwertsteuer" =>
    .same "MWST 8,1 % / 2,6 % / 3,8 % unchanged for 2026: liechtenstein-law MWSTG version 2026-01-01 read, last change LGBl. 2025/375 (administrative penal law) (research li.json, A)"
  | "1200 Ertragssteuer" =>
    .same "Ertragssteuer 12,5 %, Mindestertragssteuer CHF 1 800 unchanged for 2026: liechtenstein-law SteG version 2026-07-01 read; LGBl. 2026/13 touches Art. 4 Abs. 3 only (research li.json, A)"
  | "1200 Withholding on payments abroad (none levied) (pass 8)" =>
    .same "SteG versions 1.1.2025 (v34), 1.1.2026 (v37) and 1.7.2026 (v38) compared line by line: 2025-26 amendments touch only Art. 4 Abs. 3 (LGBl. 2026/13), Art. 15 Abs. 2 Bst. f and 19 (renamed family-allowance act), Art. 23 Abs. 2 Bst. c (LGBl. 2025/541) and Art. 149-151 (penal procedure, LGBl. 2025/375). (Reviewer R19; builder B15, B)"
  | "1100 Grundstücksgewinnsteuer (reviewer F2)" => .same "Reviewer R19: SteG versions 1.1.2025 (v34), 1.1.2026 (v37) and 1.7.2026 (v38) compared line by line: 2025-26 amendments touch only Art. 4 Abs. 3 (LGBl. 2026/13), Art. 15 Abs. 2 Bst. f and 19 (renamed family-allowance act), Art. 23 Abs. 2 Bst. c (LGBl. 2025/541) and Art. 149-151 (penal procedure, LGBl. 2025/375). Art. 15 Abs. 2 Bst. n, o (participation gains exempt) and the Grundstücksgewinnsteuer articles unchanged; PwC 9.6.2026: real-estate gains taxed separately at the singles income tax rate (about 3-24 %). 2025 entry C (gains not routed), still not built. (reviewer F2)"
  | "5121 Verbrauchssteuern (Schweizer Recht, Zollvertrag) (reviewer F2)" => .same "Reviewer R19: Swiss excise acts apply under the 1923 customs treaty (PwC 9.6.2026; LGBl. 2026 Nr. 312 republishes the applicable Swiss law); the CH research entries 2-5 found MinöStG rates (Art. 12, Anhang 1), TStG, AlkG and BStG unchanged for 2026. 2025 entry C (rates not modelled); the Swiss rates of the CH model apply both years. (reviewer F2)"
  | "5200 Motorfahrzeugsteuer (reviewer X1)" => .same "unchanged in 2026: the version in force since 1.10.2019 (LGBl. 2019/222) is the current one on the Lilex in-force list of 4.11.2026, so no 2025-26 amendment (reviewer R19, A) (reviewer X1)"
  | "4400 Eidgenössische Umsatzabgabe (Zollvertrag) (reviewer K3)" => .same "Reviewer R19: SteG versions 1.1.2025 (v34), 1.1.2026 (v37) and 1.7.2026 (v38) compared line by line: 2025-26 amendments touch only Art. 4 Abs. 3 (LGBl. 2026/13), Art. 15 Abs. 2 Bst. f and 19 (renamed family-allowance act), Art. 23 Abs. 2 Bst. c (LGBl. 2025/541) and Art. 149-151 (penal procedure, LGBl. 2025/375). No real-estate transfer tax: SteG Art. 1 has none; PwC 9.6.2026 lists only Swiss stamp duties (issuance, securities transfer) and the real-estate gains tax; land-register fees (GbHr-GebV LR 214.011, version since 1.8.2024) are fees. | NEEDS25 (reviewer R22): No real-estate transfer tax in either year (R19: SteG Art. 1, land-register fees only). The Swiss federal securities transfer stamp duty (Umsatzabgabe) applies in Liechtenstein under the customs treaty: Swiss StG Art. 13, 16, 17 at switzerland-law HEAD, no version after the one in force on 1.7.2025 (the CH research entry 17): 1.5 per mille of the consideration for domestic securities, 3 per mille for foreign ones, when a securities dealer is a party or intermediary; the dealer owes half a duty for each party that is neither a registered dealer nor an exempt investor, so an individual bears 0.75 / 1.5 per mille. Inputs: disposals[].proceeds of securities (purchases are not an input). (reviewer K3)"
  | "2300 AHV / IV / FAK Selbständigerwerbende" =>
    .same "AHVG Art. 41 (8.25 %), IVG Art. 27 Abs. 4 (1.35 %), AHVV Art. 66 (5 %) as on gesetze.li 2 Dec 2026; the family reads the year itself for the family-allowance rate (1.9 % 2025, 2.1 % from LGBl. 2025 Nr. 7)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Landessteuer tariff (SteG Art. 19 Abs. 1) unchanged: liechtenstein-law SteG version 2026-07-01 read, tariff identical to the 2025 model (research li.json, A); employee AHV/IV/ALV contributions and the Gemeindezuschlag not re-read for 2026, kept at 2025 values (B)",
    families := familyYear,
    absent := [{ oecd := .estate, why := "SteG versions 1.1.2025 (v34), 1.1.2026 (v37) and 1.7.2026 (v38) compared line by line: 2025-26 amendments touch only Art. 4 Abs. 3 (LGBl. 2026/13), Art. 15 Abs. 2 Bst. f and 19 (renamed family-all ... (builder B15)" }] ++ [{ oecd := .propertyRecurrent, why := "4100: no recurrent property tax in 2026: SteG versions of 1.1.2026 (v37) and 1.7.2026 (v38) compared line by line with v34: Art. 1 unchanged (reviewer R19, B) (reviewer G1)" }],
    notes := ["LI 2026: kernel 2.10.0 dated model; family statuses in LiGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => LiGlobal.K3Records7.notes26 g ++ LiGlobal.X1Vehicles5.notes26 g ++ LiGlobal.F2Excise2.notes26 g ++ LiGlobal.F2Gains0.notes26 g ++ [] }

def model : GlobalModel := LiGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (LiGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard LiGlobal.model.families.all fun f => (f.name == "1200 Ertragssteuer") == (f.id == some LiGlobal.FamilyIds.fam1200Ertragssteuer)
#guard model.families.all fun f => (f.name == "1200 Ertragssteuer") == (f.id == some LiGlobal.FamilyIds.fam1200Ertragssteuer)
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard LiGlobal.model.families.all fun f => (f.name == "1100 Grundstücksgewinnsteuer (reviewer F2)") == (f.id == some LiGlobal.FamilyIds.fam1100GrundstucksgewinnsteuerAgentF2)
#guard model.families.all fun f => (f.name == "1100 Grundstücksgewinnsteuer (reviewer F2)") == (f.id == some LiGlobal.FamilyIds.fam1100GrundstucksgewinnsteuerAgentF2)
#guard LiGlobal.model.families.all fun f => (f.name == "5121 Verbrauchssteuern (Schweizer Recht, Zollvertrag) (reviewer F2)") == (f.id == some LiGlobal.FamilyIds.fam5121VerbrauchssteuernSchweizerRechtZo)
#guard model.families.all fun f => (f.name == "5121 Verbrauchssteuern (Schweizer Recht, Zollvertrag) (reviewer F2)") == (f.id == some LiGlobal.FamilyIds.fam5121VerbrauchssteuernSchweizerRechtZo)
#guard LiGlobal.model.families.all fun f => (f.name == "5200 Motorfahrzeugsteuer (reviewer X1)") == (f.id == some LiGlobal.FamilyIds.fam5200MotorfahrzeugsteuerAgentX1)
#guard model.families.all fun f => (f.name == "5200 Motorfahrzeugsteuer (reviewer X1)") == (f.id == some LiGlobal.FamilyIds.fam5200MotorfahrzeugsteuerAgentX1)
end LiGlobal.Y2026

namespace LiGlobal
open TaxKernel TaxKernel.Global

/-- LI with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end LiGlobal
