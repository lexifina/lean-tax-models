import IeGlobal.Model
import IeGlobal.Y2026.Vat
import IeGlobal.Y2026.PitLine
import IeGlobal.Y2026.Social
import IeGlobal.Y2026.Consumption
import IeGlobal.Y2026.Property
import IeGlobal.Y2026.Excise
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Ireland: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/ie.json` (pit, entry 12) and RESEARCH_ERRATA ie. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ie_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | changed (1.x copy, yp2026): USC 2 % band 16 688, PRSI A1 4,2 / 4,35 % | Revenue / DSP |
| employer PRSI | changed (Y2026/Social.lean): threshold 552, +0,15 from 1.10.2026 | DSP advance notice |
| every other family | unknown (ie.json: not researched) | |
-/

namespace IeGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((IeGlobal.model.families.filter fun f => ["2200/3000 employer contributions", "5111 VAT"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Capital gains tax (securities)", "Withholding on payments abroad (DWT, interest, patent royalties)", "Corporation tax", "Capital acquisitions tax", "Stamp duty on conveyances (non-residential property)", "Stamp duty on conveyances (residential property)", "Motor tax"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: carried forward, 2026 unverified"

set_option linter.unusedVariables false in
def carriedRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j
def carriedInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := carriedRaw g.raw, household := { g.household with year := 2025, raw := carriedRaw g.household.raw } }
def carriedExcise : Family := IeGlobal.Y2026.Excise.family

def familyYear (n : String) : FamilyYear :=
  match n with
  | "2200/3000 employer contributions" => .replace ((IeGlobal.Y2026.Social.families).map fun f => { f with run := fun a g p => (f.run a g p).filter fun ch => !(["Capital gains tax (securities)", "Withholding on payments abroad (DWT, interest, patent royalties)", "Corporation tax", "Capital acquisitions tax", "Stamp duty on conveyances (non-residential property)", "Stamp duty on conveyances (residential property)", "Motor tax"].any fun t => ch.tax.startsWith t) })
  | "5111 VAT" =>
    .replace ((IeGlobal.Y2026.Consumption.families ++ IeGlobal.Y2026.Vat.families ++ [carriedExcise]).map fun f => { f with run := fun a g p => (f.run a g p).filter fun ch => !(["Capital gains tax (securities)", "Withholding on payments abroad (DWT, interest, patent royalties)", "Corporation tax", "Capital acquisitions tax", "Stamp duty on conveyances (non-residential property)", "Stamp duty on conveyances (residential property)", "Motor tax"].any fun t => ch.tax.startsWith t) })
  | "1200 Corporation tax" =>
    .same "the 2025-26 Irish finance acts were read at their arrangement of sections: Finance Act 2025 (No. 18 of 2025) and Finance Act 2026 (No. 24 of 2026: ss. 1-4 mineral oil, natural gas and solid fuel only). Neither amends TCA 1997 s. 21 (12,5 %) or s. 21A (25 %). The 2025 text therefore stands for 2026. (Reviewer H2; bulk builder, B)"
  | "1200 Withholding on payments abroad (DWT, interest, patent royalties) (pass 8)" =>
    .same "Neither amends TCA 1997 ss. 172B, 238, 246 (FA 2025 s. 39 only adds a DWT exemption for certain investment limited partnerships). The 2025 text therefore stands for 2026. (Reviewer H2; bulk builder, B)"
  | "1100 Capital gains tax" =>
    .same "Neither amends TCA 1997 s. 28 (33 %) or s. 601 (annual exemption EUR 1 270). The 2025 text therefore stands for 2026. (Reviewer H2; bulk builder, B)"
  | "4400 Stamp duty on conveyances (residential property)" =>
    .same "Neither amends SDCA 1999 Schedule 1 (FA 2025 Part 4 amends ss. 81C, 83D and Part 7 reliefs only). The 2025 text therefore stands for 2026.; Neither amends SDCA 1999 Schedule 1 (FA 2025 Part 4 amends ss. 81C, 83D and Part 7 reliefs only). The 2025 text therefore stands for 2026. (Reviewer H2; bulk builder, B)"
  | "4400 Stamp duty on conveyances (residential property): linked transactions" =>
    .same "SDCA 1999 Sch. 1 para. (2) (FA 2012 Sch. 2), not amended by FA 2024 s. 90 or FA 2025 s. 80 (irishstatutebook.ie, read 3 Dec 2026) (A)"
  | "4400 Stamp duty on conveyances (non-residential property)" =>
    .same "Neither amends SDCA 1999 Schedule 1 (FA 2025 Part 4 amends ss. 81C, 83D and Part 7 reliefs only). The 2025 text therefore stands for 2026.; Neither amends SDCA 1999 Schedule 1 (FA 2025 Part 4 amends ss. 81C, 83D and Part 7 reliefs only). The 2025 text therefore stands for 2026. (Reviewer H2; bulk builder, B)"
  | "4400 Stamp duty on stocks or marketable securities" =>
    .same "SDCA 1999 Schedule 1 stock-transfer head remains at 1 %: Finance Act 2025 s. 80(c) amends the separate property-transfer head, expressly excluding stocks and marketable securities. https://www.irishstatutebook.ie/eli/2025/act/18/section/80/enacted/en/html (Reviewer ot9, official statute)"
  | "4300 capital acquisitions tax" =>
    -- CATCA 2003 Sch. 2 Part 1 para. 1 (Revenue.ie cat-thresholds.aspx, published 7 Oct 2026):
    -- On or after 7 October 2026 Group A EUR 420,000, Group B EUR 44,000, Group C EUR 22,000 (33 %).
    .replace IeGlobal.Wealth.families2026
  | "5200 Motor tax (pass 10)" =>
    .same "Neither amends the Finance (Excise Duties) (Vehicles) Act 1952 Schedule. The 2025 text therefore stands for 2026. (Reviewer H2; bulk builder, A)"
  | "4100 local property tax (2025)" => .replace [IeGlobal.Y2026.Property.family]
  | _ => .unknown

/-! ## Domestic top-up tax (model review, 2 Dec 2026; BL-IE-05)
TCA 1997 Part 4A as inserted by Finance (No. 2) Act 2023 s. 94 (irishstatutebook.ie, as enacted). s. 111C (1): the Part
applies where the group's consolidated revenue is no less than the consolidated revenue threshold (EUR 750,000,000,
s. 111B) for at least 2 of the 4 preceding fiscal years. s. 111B: minimum tax rate 15 per cent. s. 111AD (2)-(4): top-up
tax percentage = MTR - ETR; excess profit = net qualifying income - substance-based income exclusion; top-up =
percentage x excess profit. s. 111AE (2)-(4) with s. 111AX: for a fiscal year beginning in 2026 the exclusion is 9.4 per
cent of eligible payroll costs plus 7.4 per cent of the carrying value of eligible tangible assets. s. 111AAC, 111AAD:
a qualifying entity in the State is charged the domestic top-up tax computed as that top-up (without regard to the
domestic top-up tax itself). Inputs (company): `groupRevenue` (consolidated revenue; the test is read as met when it
is 750m or more, or as `groupRevenueTestMet` says), `globeIncome` (net qualifying income; default `profit`),
`coveredTaxes` (default: the corporation tax of this line), `eligiblePayroll` (default `payroll`), `tangibleAssets`
(default 0). Not modelled: the adjustments from accounting profit to qualifying income, the de minimis exclusion
(s. 111AG, on election), safe harbours and additional top-up tax. No `groupRevenue`: no charge. -/
def topUpFamily : Family :=
  { name := "1200 domestic top-up tax (TCA 1997 Part 4A)", covers := [],
    run := fun _ g prev =>
      if g.entity != .company then [] else
      let co := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Lean.Json.null
      let hasK (k : String) : Bool := match co.getObjVal? k with | .ok _ => true | _ => false
      let inScope := if hasK "groupRevenueTestMet" then TaxKernel.K.«groupRevenueTestMet».bool co else decide (TaxKernel.K.«groupRevenue».int co ≥ 750000000)
      if !hasK "groupRevenue" || !inScope then [] else
      let nqi := if hasK "globeIncome" then TaxKernel.K.«globeIncome».int co else g.company.profit
      if nqi ≤ 0 then [] else
      let covered := if hasK "coveredTaxes" then TaxKernel.K.«coveredTaxes».int co
        else ((prev.filter fun c => c.oecd == .cit).map (·.due)).foldl (· + ·) 0
      let payroll := if hasK "eligiblePayroll" then TaxKernel.K.«eligiblePayroll».int co else g.company.payroll
      let sbie := (94 * max payroll 0 + 74 * max (TaxKernel.K.«tangibleAssets».int co) 0) / 1000
      let excess := max (nqi - sbie) 0
      -- (15 % - covered / nqi) x excess, in whole euro
      let gap := max (15 * nqi - 100 * covered) 0
      let due := gap * excess / (100 * nqi)
      if due ≤ 0 then [] else
      [flatCharge .cit "Domestic top-up tax (qualified domestic top-up tax, 15 % minimum)" due (base := excess)
        (statute := s!"TCA 1997 ss. 111C (1), 111AD (2)-(4), 111AE, 111AX (2026: 9.4 % payroll, 7.4 % tangible assets), 111AAC, 111AAD: net qualifying income {nqi}, covered taxes {covered}, exclusion {sbie}")] }

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    extra := [topUpFamily],
    pit := .line (fun args c => pitLine26 args c.raw) "Revenue tax rates, bands and reliefs 2026 (credits and bands unchanged, A); USC 2 % band 16 688 / third band 41 344 (Revenue rate table, B: Finance Act 2025 not read); PRSI Class A1 4,2 % to 30.9.2026, 4,35 % from 1.10.2026 (DSP advance notices, A); 1.x copy IeGlobal/Y2026/Pit (yp2026, build/b2/ie_patch26.py); Class S, WFP thresholds, child benefit at 2025 values (builder query): B",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "\"There are currently no net wealth/worth taxes on individuals in Ireland\" (PwC 5.8.2026). (builder B13)" }],
    notes := ["Ireland 2026: kernel 2.10.0 dated model; family statuses in IeGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => IeGlobal.Y2026.Consumption.unsupported args g ++ IeGlobal.Consumption.unsupported args g ++ IeGlobal.Corporate.unsupported args g ++ IeGlobal.Capital.unsupported args g ++ IeGlobal.Y2026.Social.unsupported args g ++ ((IeGlobal.Property.unsupported args g).filter fun s => !s.startsWith "4100 local property tax: 2026 rates") ++ IeGlobal.Y2026.Property.notes g ++ IeGlobal.Y2026.Excise.notes g ++ IeGlobal.Wealth.unsupported args g ++ IeGlobal.Other.unsupported args g ++ droppedNotes args g }

def model : GlobalModel := IeGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (IeGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end IeGlobal.Y2026

namespace IeGlobal
open TaxKernel TaxKernel.Global

/-- Ireland with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end IeGlobal
