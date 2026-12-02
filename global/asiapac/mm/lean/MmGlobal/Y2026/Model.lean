import MmGlobal.Model
import MmGlobal.Y2026.Consumption

/-!
# Myanmar: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT (1.x) | same: UTL 2026 ss. 19-28 equal to UTL 2025 (mm pit) |
| 5112 Commercial tax; 5121 specific goods tax | replace (A): commercial tax same (UTL 2026 ss. 14-15); specific goods tax: UTL 2025 table to 31.3.2026, UTL 2026 s. 11 from 1.4.2026 (`Y2026/Consumption.lean`) |
| Withholding on non-residents | same: IRD pamphlet served unchanged 22.11.2026 |
| all other families | unknown (incomplete): research/mm.json read nothing for 2026 (CIT: PwC only for 2025-26, the 2026-27 Union Tax Law not read) |
-/

namespace MmGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((MmGlobal.model.families.filter fun f => ["Withholding on non-residents"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Income tax on companies", "Social security contribution (employer 3 %, wage base capped at MMK 300,000 a month)", "Stamp duty on conveyances of immovable property (2 %)", "Commercial tax", "Customs import duty (applied tariff, WTO IDB 2025)", "Specific goods tax (beer)", "Specific goods tax (cigarettes)", "Specific goods tax (liquor)", "Specific goods tax (wine)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "Withholding on non-residents" => .replace ((MmGlobal.model.families.filter (·.name == "Withholding on non-residents")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Income tax on companies", "Social security contribution (employer 3 %, wage base capped at MMK 300,000 a month)", "Stamp duty on conveyances of immovable property (2 %)", "Commercial tax", "Customs import duty (applied tariff, WTO IDB 2025)", "Specific goods tax (beer)", "Specific goods tax (cigarettes)", "Specific goods tax (liquor)", "Specific goods tax (wine)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: IRD pamphlet 'Withholding Tax - WHT' (20.6.2024) still served by ird.gov.mm on 22.11.2026, same sha256 as archived copies of 19.5.2025, 19.12.2025 and 9.1.2026; ird.gov.mm search lists no later WHT notification (entry 3)" } })
  | "5112 Commercial tax; 5121 specific goods tax" => .replace MmGlobal.Y2026.Consumption.families
  | "4400 transfer duties on property" =>
    .same "UTL 2026 s. 34 (e) leaves court fees and stamp duty to the existing law (as UTL 2025); the IRD stamp-duty laws page (23.11.2026) lists the Myanmar Stamp Act consolidated update (uploaded 11.2024) and amending laws to 22.11.2019 only; the 2026 notifications touch stamp duty only for fertiliser pu ..."
  | "1200 corporate income tax and withholding" => .same "Union Taxation Law 2026 (NDSC Law No. 18/2026, in force 1.4.2026) s. 23 (a) 22 % on companies, non-resident aliens (non-salary), MIC businesses and SEEs, (b) 22 % cooperatives, (c) 17 % YSX-listed companies, s. 24 (a) 25 % oil and gas: same as UTL 2025 (research/src/mm/r4/utl2026.txt; A); the family books only the company income tax"
  | "5123 customs import duty (WTO IDB 2025)" =>
    .same "WTO IDB applied tariff notified for 2026 (HS 2022, member C104) read --year 2026 (cache customs/cache/idb/C104_2026, 186 requests) for the 22 HS6 of customs/packs/mm.json and compared row by row with the 2025 notification the model uses (research_r/cmp_all_r6.py C104): 16 ..."
  | "2200 employer social contributions" =>
    .same "PwC Worldwide Tax Summaries Myanmar, corporate other taxes, last reviewed 9 September 2026: employer 3 % (employee 2 %) of total salaries, maximum MMK 9,000 a month for the employer (MMK 6,000 employee), employers with five or more employees: the 2025 model values."
  | "1100 Capital gains tax of individuals (Union Taxation Law s. 27 (b)) (Y3)" => .replace [MmGlobal.Y3Income5.family26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    -- UTL 2026 s. 19(a): “လစာမှ နှစ်တစ်နှစ်အတွင်း ဝင်ငွေကျပ်ငွေ ၄၈ သိန်းအထိ”.
    -- Official original:, PDF p. 24, effective 2026-04-01,
    -- SHA256 7633e46e26dc6d59147ccbe3264d6a8ff40908b524ee0160f4d6df2af35c29d3; URL in owners/MM/SOURCES.md.
    -- The 2025 s. 19(a) citation is already recorded in the shared MmTax/Basic.lean source.
    pit := .same "Union Taxation Law 2026 (NDSC Law No. 18/2026 of 15.3.2026, in force 1.4.2026; IRD PDF) ss. 19 (a) (annual individual salary up to MMK 4 800 000 exempt), 19 (b) (salary above that limit taxed), 19 (c) (0/5/10/15/20/25 % at 2 000 000 / 10 000 000 / 30 000 000 / 50 000 000 / 70 000 000), 21-22 reliefs, 24, 27 (b) (gains 10 %), 28 (10 000 000): equal to UTL 2025, which the 1.x model encodes (no year branch in the 1.x) (mm pit, A)",
    families := familyYear,
    absent := [{ oecd := .payroll, why := "V-IX hold every Union tax and rate for FY 2026-27 and s. 34 (a)-(u) lists the other Union taxes left to existing law; the s. 34 list is the same 21 items as UTL 2025 s. 34 (excise, licence fees, l ... (apply_same)" }, { oecd := .wealth, why := "V-IX hold every Union tax and rate for FY 2026-27 and s. 34 (a)-(u) lists the other Union taxes left to existing law; the s. 34 list is the same 21 items as UTL 2025 s. 34 (excise, licence fees, l ... (apply_same)" }, { oecd := .estate, why := "V-IX hold every Union tax and rate for FY 2026-27 and s. 34 (a)-(u) lists the other Union taxes left to existing law; the s. 34 list is the same 21 items as UTL 2025 s. 34 (excise, licence fees, l ... (apply_same)" }],
    notes := ["Myanmar 2026: kernel 2.10.0 dated model; family statuses in MmGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => MmGlobal.Y3Income5.notes26 g ++ [] ++ droppedNotes args g ++ MmGlobal.Y2026.Consumption.unsupported26 args g }

/-- Additional stamp duty on a conveyance of immovable property (3 Dec 2026). The Myanmar Stamp Act (India Act II,
1899) as modified up to date (Internal Revenue Department, ird.gov.mm, read 3 Dec 2026): Schedule I art. 23,
conveyance: «Two per centum on the amount or value» (the duty the model already books; the Act confirms the rate);
s. 3-A (1) (amending Law 19/2017): for a conveyance of immovable property «situated wheresoever in the whole of the
Republic of the Union of Myanmar», the duty of art. 23 «shall be increased by an additional stamp duty of 2 per
centum for a consideration equal to the market-value of the property»; s. 29 (c): in the absence of agreement the
stamp is borne, for a conveyance, «by the grantee». The Union Taxation Law 2026 s. 34 (e) keeps stamp duty under
the existing law. This family books the additional 2 % on the purchaser, so that a purchase bears 4 % in all. The
carve-out for the Nay Pyi Taw Development Law was not read: a purchase with `region` nay pyi taw is not given the
addition and is listed. -/
def mmNayPyiTaw (region : String) : Bool :=
  let r := region.toLower
  r == "nay pyi taw" || r == "naypyitaw" || r == "naypyidaw"

def additionalStampDuty26 : Family :=
  { name := "4400 Additional stamp duty on a conveyance of immovable property (Stamp Act s. 3-A)", covers := [.transactions],
    run := fun _ g _ =>
      g.purchases.zipIdx.filterMap fun (p, i) =>
        if !p.kind.isRealEstate || mmNayPyiTaw p.region then none else
        let v := max p.price p.assessed
        let due := divR .down (2 * v) 100
        if due ≤ 0 then none else
        some (flatCharge .transactions "Additional stamp duty, conveyance of immovable property" due (event := s!"purchase {i + 1}") (base := v)
          (statute := "Myanmar Stamp Act s. 3-A (1) (Law 19/2017): 2 % of the market value added to the 2 % of Schedule I art. 23; s. 29 (c): borne by the grantee")) }

def additionalStampNotes26 (g : CanonGlobal) : List String :=
  if g.purchases.any (fun p => p.kind.isRealEstate && mmNayPyiTaw p.region) then
    ["4400 Additional stamp duty (Stamp Act s. 3-A): not applied to property in Nay Pyi Taw (the Nay Pyi Taw Development Law was not read)"] else []

#guard ((additionalStampDuty26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 500000 }] } []).map (·.due)) == [10000]

def model : GlobalModel :=
  { MmGlobal.model.forYear plan with
    families := (MmGlobal.model.forYear plan).families ++ [additionalStampDuty26],
    unsupported := fun args g => (MmGlobal.model.forYear plan).unsupported args g ++ additionalStampNotes26 g }

#guard (MmGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end MmGlobal.Y2026

namespace MmGlobal
open TaxKernel TaxKernel.Global

/-- Myanmar with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end MmGlobal
