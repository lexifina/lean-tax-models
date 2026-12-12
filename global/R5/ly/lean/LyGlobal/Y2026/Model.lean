import LyGlobal.Model
import TaxKernel.Global2
import LyGlobal.Y2026.Pit
import LyGlobal.Y2026.Corporate

/-!
# Libya: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/ly.json` (reviewer R5 rows ly pit, 1; RESEARCH_ERRATA correction row 'ly pit, 1') by builder B6. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ly_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x out copied) | Law 7/2010 ordinary tax retained; Law 44/1970 amount uncomputed because the reported 2025 cancellation and 2026 status lack a read primary instrument |
| 1200 company income tax and Law 44/1970 | basic company income tax retained; Law 44 amount uncomputed pending primary 2025 cancellation and 2026 status |
| 4400 stamp duty on real-property transfers | unknown (grade C): not read for 2026 |
-/

namespace LyGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((LyGlobal.model.families.filter fun f => ["1200 ضريبة الدخل على الشركات وضريبة الجهاد"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ([] : List String).any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "2200 social security (employer)" =>
    .same "Social Security Fund contribution table (ssf.gov.ly/?page_id=654, read 26.11.2026): 'من 1991/06/01 م الى الآن' (from 1 June 1991 until now); national employer 10.500 % of salary, non-national employer 11.250 % when input lyEmployerForeign = true (Fund decision 182/1991 art. 1(b)-(c), effective for wage contributions under art. 2; owner 26.11.2026, B)"
  | "1200 ضريبة الدخل على الشركات وضريبة الجهاد" => .replace (([LyGlobal.Y2026.corporate26]).map fun f => { f with run := fun a g p => (f.run a g p).filter fun ch => !(([] : List String).any fun t => ch.tax.startsWith t) })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (LyGlobal.Y2026.Pit.k26.computeWith args c).toJson) LyGlobal.Y2026.Pit.evidence,
    families := familyYear,
    absent := [],
    notes := ["Libya 2026: kernel 2.10.0 dated model; family statuses in LyGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => LyGlobal.Y2026.unsupported26 g ++ droppedNotes args g }

/-- Stamp duty on the purchase of immovable property (2 Dec 2026). Stamp Duty Law No. 12 of 1372 (2004), table,
part Second, item 21 (dispositions for consideration of an original real right over immovable property: 5 %, on the
person who receives the right), as replaced by Law No. 8 of 1378 (2010) amending items of that table, item 1:
«التصرفات بعوض التي محلها حق من الحقوق العينية الأصلية على العقار: 3 % على من تلقي الحق». Both are read in the Tax
Authority's 2016 compilation (tax.gov.ly m2016.pdf, PDF pp. 140-146, held; a scan read through its OCR text);
amendments after that compilation were not found on the Tax Authority's lists. The base is the price, or the
assessed value where higher. Not applied: the exemptions of the 2010 item (dispositions between lending banks and
persons of limited income or basic-pension recipients; between ascendants, descendants and spouses) and the gift
item (2 %). -/
def stampTransfer26 : Family :=
  { name := "4400 ضريبة الدمغة (stamp duty on the transfer of immovable property)", covers := [.transactions],
    run := fun _ g _ =>
      g.purchases.zipIdx.filterMap fun (p, i) =>
        if !p.kind.isRealEstate then none else
        let v := max p.price p.assessed
        let due := divR .down (3 * v) 100
        if due ≤ 0 then none else
        some (flatCharge .transactions "Stamp duty, transfer of immovable property for consideration (3 %)" due (event := s!"purchase {i + 1}") (base := v)
          (statute := "Stamp Duty Law No. 12 of 2004 table item 21 as replaced by Law No. 8 of 2010 item 1 (Tax Authority compilation 2016): 3 % of the value of the right, on the person who receives it")) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((stampTransfer26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 400000 }] } []).map (·.due)) == [12000]

def model : GlobalModel :=
  { LyGlobal.model.forYear plan with
    families := (LyGlobal.model.forYear plan).families ++ [stampTransfer26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (LyGlobal.model.families.filter plan.isUnknown).map (·.name) == ["4400 ضريبة الدمغة (التصرفات العقارية)"]
#guard model.year == "2026"

end LyGlobal.Y2026

namespace LyGlobal
open TaxKernel TaxKernel.Global

/-- Libya with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end LyGlobal
