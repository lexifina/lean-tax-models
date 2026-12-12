import TaxKernel.Global2
import LaGlobal.Model
import LaGlobal.Y2026.PitLine
import TaxKernel.Keys

/-!
# LA: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/la.json` (rows of build/bB13/gap_snapshot.json) by builder B13. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/la_cfg.json`.

| 2025 family | 2026 |
|---|---|
| 1100 capital income (final/schedular) | same (B): PwC Worldwide Tax Summaries lao-pdr, last reviewed 7 August 2026 (research/src/la/r14/pwc_*.html), individual income det |
| 5111 Value added tax | same (B): PwC Worldwide Tax Summaries lao-pdr, last reviewed 7 August 2026 (research/src/la/r14/pwc_*.html), individual and corpor |
| 2200 employer social contributions | same (B): PwC Worldwide Tax Summaries lao-pdr, last reviewed 7 August 2026 (research/src/la/r14/pwc_*.html), individual other taxe |
-/

namespace LaGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((LaGlobal.model.families.filter fun f => ["1100 capital income (final/schedular)", "5111 Value added tax", "2200 employer social contributions"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Income tax withheld from non-residents (Law on Income Tax 2019)", "Profit tax"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1100 capital income (final/schedular)" => .replace ((LaGlobal.model.families.filter (·.name == "1100 capital income (final/schedular)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Income tax withheld from non-residents (Law on Income Tax 2019)", "Profit tax"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: PwC Worldwide Tax Summaries lao-pdr, last reviewed 7 August 2026 (research/src/la/r14/pwc_*.html), individual income determination: dividends 10 % for residents and non-residents, rental income 10 %, interest on bank deposits and bonds not subject to PIT: the 2025 model. Grade B. (Reviewer R14; builder B13, B)" } })
  | "5111 Value added tax" => .replace ((LaGlobal.model.families.filter (·.name == "5111 Value added tax")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Income tax withheld from non-residents (Law on Income Tax 2019)", "Profit tax"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: PwC Worldwide Tax Summaries lao-pdr, last reviewed 7 August 2026 (research/src/la/r14/pwc_*.html), individual and corporate other taxes: standard VAT rate 10 % (Law 60/NA 2024), same exemptions. Grade B. (Reviewer R14; builder B13, B)" } })
  | "2200 employer social contributions" => .replace ((LaGlobal.model.families.filter (·.name == "2200 employer social contributions")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Income tax withheld from non-residents (Law on Income Tax 2019)", "Profit tax"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: PwC Worldwide Tax Summaries lao-pdr, last reviewed 7 August 2026 (research/src/la/r14/pwc_*.html), individual other taxes: employer 6 % of gross remuneration, base capped at LAK 4,500,000 a month (cap not in the 2025 model: errata reviewer R14). Grade B. (builder B13, B)" } })
  | "1200 corporate income tax and withholding" =>
    .same "PwC corporate significant developments (last reviewed 07 August 2026) lists no change to the corporate income tax rate for 2025-26; profit tax 20 % as in the 2025 model assumed.; PwC Worldwide Tax Summaries lao-pdr, last reviewed 7 August 2026 (research/src/la/r14/pwc_*.html), withholding taxes: dividends and loan interest 10 %, copyrights, patents and ... (Reviewer R14, reviewer C3; builder B14, B)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "Law on Income Tax (amended; NA resolution 164/NA of 25.6.2025, in force 1.9.2025 by art. 74) art. 38(1): 0 % to LAK 2 500 000 a month, 5 % to 5 000 000, 10 % to 15 000 000, 15 % to 25 000 000, 20 % to 65 000 000, 25 % above, for every month of 2026 (PwC Lao PDR, last reviewed 7.8.2026, the same scale); social security 5.5 % as the 1.x model; 2026-only copy LaGlobal/Y2026/Pit (build/bB16/la_patch26.py) (research la pit, reviewer R14, B; builder B16)",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "2026-11-23: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, LAO, general government S13, heading 4200, % of GDP): 2022 0.000, 2023 0.000, 2024 0.000; nil (under 0.001 % o ... (builder X2)" }, { oecd := .payroll, why := "PwC Worldwide Tax Summaries lao-pdr, last reviewed 7 August 2026 (research/src/la/r14/pwc_*.html), corporate other taxes, payroll taxes: only income tax withholding by employers on salaries and so ... (builder B13)" },
               { oecd := .estate, why := "PwC Worldwide Tax Summaries lao-pdr, last reviewed 7 August 2026 (research/src/la/r14/pwc_*.html), no inheritance or estate tax; individual other taxes: gifts and prizes over LAK 5 million taxed a ... (builder B13)" },
               { oecd := .transactions, why := "PwC Worldwide Tax Summaries lao-pdr, last reviewed 7 August 2026 (research/src/la/r14/pwc_*.html), corporate other taxes: \"There are no transfer taxes in Lao PDR.\"; stamp taxes LAK 2,000-20,000 pe ... (builder B13)" }],
    notes := ["LA 2026: kernel 2.10.0 dated model; family statuses in LaGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ droppedNotes args g }

/-- Tax on an individual's business (2 Dec 2026). Law on Income Tax (amended, National Assembly resolution 164/NA of
25 June 2025, in force 1 September 2025; Lao Official Gazette id 2597):
* arts. 26-29: the profit tax of a micro-enterprise is charged on the difference between the receipts and the expenses
  of the ordinary business of the year (art. 28) at «ຫ້າສວນຮ້ອຍ (5%) ຂອງກໍາໄລສຸດທິ» (five per cent of the net profit,
  art. 29). `selfEmployment` is that net profit; the business is read as a registered micro-enterprise (art. 3 (10): the
  smallest enterprise by workers, assets and yearly receipts as the regulations set). An enterprise above that size
  bears the 20 % of art. 15 and is a company record.
* art. 38 (3.4): «ອັດຕາ ສອງສວນຮ້ອຍ (2%) ຂອງລາຍໄດ້ທັງຫມົດ» (2 % of the whole receipts) for an individual's income from
  agricultural production, handicraft and the supply of goods and services «ທີ່ມີລາຍໄດ້ເກີນ ຫນຶ່ງຮ້ອຍລ້ານກີບ» (above
  100,000,000 kip): applied to `businessRevenue` of an adult stated `simplifiedRegime` (an individual who is not a
  registered enterprise). Construction and repair services (5 %, art. 38 (4.5)) are not told apart. -/
def microProfitTax (profit : Int) : Int := divR .down (500 * pos profit) BP
def receiptsTax (receipts : Int) : Int := if receipts > 100000000 then divR .down (200 * receipts) BP else 0

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard microProfitTax 200000000 == 10000000 ∧ receiptsTax 100000000 == 0 ∧ receiptsTax 400000000 == 8000000

def businessFamily26 : Family :=
  { name := "1100 Tax on an individual's business", covers := [.pit],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let adultsJ := ((g.household.raw.getObjValAs? (Array Lean.Json) "adults").toOption.getD #[]).toList
      g.household.adults.zipIdx.filterMap fun (a, i) =>
        let j := adultsJ.getD i Lean.Json.null
        let receipts := (j.getObjValAs? Int "businessRevenue").toOption.getD 0
        let unregistered := (j.getObjValAs? Bool "simplifiedRegime").toOption.getD false
        if unregistered then
          if receipts ≤ 0 then none else
          some (charge .pit "Income tax on an individual's receipts from goods and services (2 %)" receipts pos receiptsTax
            (event := s!"adult {i + 1}") (level := .central)
            (statute := "Law on Income Tax (amended 2025) art. 38 (3.4): 2 % of the whole receipts of an individual from agricultural production, handicraft and the supply of goods and services above LAK 100,000,000"))
        else if a.selfEmployment ≤ 0 then none
        else
          some (charge .pit "Profit tax of a micro-enterprise (5 %)" a.selfEmployment pos microProfitTax
            (event := s!"adult {i + 1}") (level := .central)
            (statute := "Law on Income Tax (amended 2025) arts. 26-29: 5 % of the net profit of a micro-enterprise")) }

/-- Law on Income Tax (amended), No. 88/NA of 25 June 2025, in force 1 September 2025 (art. 74), art. 38 (5.6):
10 % of the whole income from brokerage fees, consultancy fees and service fees ("ອັດຕາ ສິບສ່ວນຮ້ອຍ (10%) ຂອງລາຍໄດ້
ທັງໝົດ"; scanned official text read by character recognition, the rate in words and in figures, and the same rate
for non-residents in art. 48 (2.4)). Input `adults[].laServiceFees`: the gross fees of an individual who is not a
registered enterprise; fees entered as `selfEmployment` stay the profit of a micro-enterprise. -/
def feesTax (fees : Int) : Int := divR .down (1000 * pos fees) BP

def feesFamily26 : Family :=
  { name := "1100 Income tax on fees of an individual", covers := [.pit],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let adultsJ := ((g.household.raw.getObjValAs? (Array Lean.Json) "adults").toOption.getD #[]).toList
      g.household.adults.zipIdx.filterMap fun (_, i) =>
        let fees := ((adultsJ.getD i Lean.Json.null).getObjValAs? Int "laServiceFees").toOption.getD 0
        if fees ≤ 0 then none else
        some (charge .pit "Income tax on brokerage, consultancy and service fees (10 %)" fees pos feesTax
          (event := s!"adult {i + 1}") (level := .central)
          (statute := "Law on Income Tax (amended 2025) art. 38 (5.6): 10 % of the whole income from brokerage, consultancy and service fees")) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard feesTax 90000000 == 9000000

/-- Law on Land Tax, No. 35/NA of 17 July 2023, in force 1 January 2024 (scanned official text read by character
recognition). Art. 9: the yearly tax is due from the holder of the land-use right, the user or the possessor;
art. 12: tax = base x rate; art. 13: the base is the area of the plot in square metres times the assessed price of
land per square metre of its zone, set by decision of the provincial governor or the mayor of the capital; art. 14,
table: residential construction land 0.02 % for 2024-2026 (0.03 % for 2027-2029, 0.04 % from 2030; the figures of the
table are read once each, the rows and columns forming one regular progression). Art. 11 (2): no general exemption of
an owner-occupied home (poor households certified by the district are exempt: not tested). Input
`assets[].landValue`: the assessed value of the plot (area times the zone price); without it nothing is charged. -/
def landTax26 (v : Int) : Int := divR .down (2 * pos v) 10000

def landFamily26 : Family :=
  { name := "4100 Land tax", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      let raws := ((g.raw.getObjValAs? (Array Lean.Json) "assets").toOption.getD #[]).toList
      g.assets.zipIdx.filterMap fun (a, i) =>
        let lv := ((raws.getD i Lean.Json.null).getObjValAs? Int "landValue").toOption.getD 0
        if !a.kind.isRealEstate || lv ≤ 0 then none else
        some (charge .propertyRecurrent "Land tax (residential construction land, 0.02 %)" lv pos landTax26
          (event := s!"asset {i + 1}") (level := .local)
          (statute := "Law on Land Tax No. 35/NA of 17 July 2023 arts. 9, 12, 13, 14: 0.02 % (2024-2026) of the assessed value of residential construction land (area x zone price)")) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard landTax26 500000000 == 100000

def model : GlobalModel :=
  { LaGlobal.model.forYear plan with
    families := (LaGlobal.model.forYear plan).families ++ [businessFamily26, feesFamily26, landFamily26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (LaGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

/-! PIT guards (PATTERN.md 7): the 2026 line (`pitLine26`) against the 1.x 2025 line (`origLine`). -/
def hhLa (w : Nat) : Lean.Json :=
  let b : List (String × Lean.Json) := [("id", Lean.Json.str "a"), ("adults", Lean.Json.arr #[Lean.Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
  Lean.Json.mkObj b
-- LAK 2 000 000 a month: 5 % of 700 000 in January-August 2025 (Law 67/NA) = 280 000; nothing in 2026 (0 % to 2 500 000)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [jsonIncomeTax (pitLine26 [] (hhLa 24000000)), jsonIncomeTax (origLine [] (hhLa 24000000))] == [0, 280000]
-- LAK 10 000 000 a month: 12 x 625 000 in 2026; 8 x 685 000 + 4 x 625 000 in 2025
#guard [jsonIncomeTax (pitLine26 [] (hhLa 120000000)), jsonIncomeTax (origLine [] (hhLa 120000000))] == [7500000, 7980000]
-- LAK 1 000 000 a month: exempt in both years; social security 5.5 % in both
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [jsonIncomeTax (pitLine26 [] (hhLa 12000000)), jsonIncomeTax (origLine [] (hhLa 12000000))] == [0, 0]
-- social security: the insured wage is capped at LAK 4 500 000 a month in 2026 (12 x 247 500) and in 2025 (LA 2025-FIX-B17); the 1.x line has no ceiling (12 x 550 000)
#guard (pitLine26 [] (hhLa 120000000)).getObjValD TaxKernel.K.«employeeSocial».name == Lean.toJson (2970000 : Int)
#guard (origLine [] (hhLa 120000000)).getObjValD TaxKernel.K.«employeeSocial».name == Lean.toJson (6600000 : Int)
#guard (pitLine26 [] (hhLa 36000000)).getObjValD TaxKernel.K.«employeeSocial».name == (origLine [] (hhLa 36000000)).getObjValD TaxKernel.K.«employeeSocial».name

end LaGlobal.Y2026

namespace LaGlobal
open TaxKernel TaxKernel.Global

/-- LA with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end LaGlobal
