import PgGlobal.Model
import PgGlobal.Y2026.Corporate
import TaxKernel.Global2

/-!
# Papua New Guinea: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: (PG s.25(8), identified goods zero-rated).

| 2025 family | 2026 |
|---|---|
| 5111 Goods and Services Tax | 10 % ordinary rate; s.25(8) zero-rates identified goods throughout 2026 |
-/

namespace PgGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((PgGlobal.model.families.filter fun f => ["5111 Goods and Services Tax"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Withholding tax on payments to non-residents", "Income tax on companies"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Goods and Services Tax" => .replace ((PgGlobal.model.families.filter (·.name == "5111 Goods and Services Tax")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Withholding tax on payments to non-residents", "Income tax on companies"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Goods and Services Tax Act 2003 s.8; s.25(8), 2025 Budget Act s.2 and 2026 Budget Act s.2: listed goods zero-rated 1 June 2025 through 31 December 2026; unclassified food not separated." } })
  | "1200 corporate income tax and withholding" =>
    .replace PgGlobal.Y2026.Corporate.families
  | "5121 Excise duty (petroleum) (F1)" => .replace [PgGlobal.F1Excise1.family26]
  | "1100 Withholding on resident individuals' dividends and interest (Y3)" => .replace [PgGlobal.Y3Income4.family26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "PwC (23.9.2026) prints the resident scale under ITA 2025: 0 to 20,000 nil; 30 % to 33,000; 35 % to 70,000; 40 % to 250,000; 42 % above (tax 3,900 / 16,850 / 88,850 at the thresholds), the same as table1 of the 2025 model.",
    families := familyYear,
    absent := [{ oecd := .sscEmployer, why := "PwC WTS Papua New Guinea pages, last reviewed 23 September 2026 (after ITA 2025 took effect 1.1.2026), and the 2026 National Budget Vol. 1 ch. 5, the complete list of 2026 revenue measures (househ ..." }, { oecd := .payroll, why := "PwC WTS Papua New Guinea pages, last reviewed 23 September 2026 (after ITA 2025 took effect 1.1.2026), and the 2026 National Budget Vol. 1 ch. 5, the complete list of 2026 revenue measures (househ ..." }, { oecd := .wealth, why := "PwC WTS Papua New Guinea pages, last reviewed 23 September 2026 (after ITA 2025 took effect 1.1.2026), and the 2026 National Budget Vol. 1 ch. 5, the complete list of 2026 revenue measures (househ ..." }, { oecd := .estate, why := "PwC WTS Papua New Guinea pages, last reviewed 23 September 2026 (after ITA 2025 took effect 1.1.2026), and the 2026 National Budget Vol. 1 ch. 5, the complete list of 2026 revenue measures (househ ..." }],
    notes := ["Papua New Guinea 2026: kernel 2.10.0 dated model; family statuses in PgGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => PgGlobal.Y3Income4.notes26 g ++ PgGlobal.F1Excise1.notes26 g ++ (PgGlobal.Consumption.unsupported args g).filter (fun t => !t.startsWith "excise (") ++ droppedNotes args g ++ (PgGlobal.Y2026.Corporate.unsupported26 g) }

/-- First-time home buyer (3 Dec 2026). Stamp Duties (2025 Budget) (Amendment) Act 2024 (No. 20 of 2024, in
operation 1 January 2025; certified copy on treasury.gov.pg, read through OCR), Schedule 1 Item 5 (a) (i): where
«neither he nor (if he is married) his spouse has previously owned a residential property in Papua New Guinea or
elsewhere and he is purchasing the property for use solely as his or their ... principal residence»: «Does not
exceed K700,000.00: Nil. Exceeds K700,000.00: 5% of the value in excess of K700,000.00». The 2026 National Budget
keeps the K700,000 threshold. Read on a `home` purchase marked `firstHome`. The rest of Schedule 1 Item 5 (the
general bands) could still not be read in the Act itself: those rates stay as the Commission states them. -/
def pgStampFirstHome (v : Int) : Int := divR .down (5 * max 0 (v - 700000)) 100

/-- Stamp duty on the transfer of real property (2 Dec 2026). Stamp Duties Act, as stated by the Internal Revenue
Commission (irc.gov.pg, Tax information, Stamp duty): «The stamp on the transfer of real property valued at over
K140,000, is 5% of the value of the property»; 3 % for a value from K35,000 to K70,000 and 4 % from K70,000 to
K140,000; «Duty is calculated on the market value of the property»; «Duty is payable by the purchaser or the person
deemed to be the purchaser»., and the Act's schedule was not read. The rate of the band applies to the whole value;
the base is the price, or the assessed value where higher. A transfer below K35,000 is not computed (its rate is
not in the text held) and is listed. The 2 % rate for development licences is not applied. -/
def pgStampRate (v : Int) : Int := if v > 140000 then 5 else if v > 70000 then 4 else if v ≥ 35000 then 3 else 0

def stampTransfer26 : Family :=
  { name := "4400 Stamp duty on the transfer of real property", covers := [.transactions],
    run := fun _ g _ =>
      g.purchases.zipIdx.filterMap fun (p, i) =>
        if !p.kind.isRealEstate then none else
        let v := max p.price p.assessed
        let first := p.kind == .home && p.firstHome
        let due := if first then pgStampFirstHome v else divR .down (pgStampRate v * v) 100
        if due ≤ 0 then none else
        some (flatCharge .transactions "Stamp duty, transfer of real property" due (event := s!"purchase {i + 1}") (base := v)
          (statute := "Stamp Duties Act (Internal Revenue Commission, Stamp duty): 5 % of the value above K140,000, 4 % from K70,000, 3 % from K35,000; payable by the purchaser")) }

def stampNotes26 (g : CanonGlobal) : List String :=
  if g.purchases.any (fun p => p.kind.isRealEstate && max p.price p.assessed < 35000 && !(p.kind == .home && p.firstHome)) then
    ["4400 Stamp duty on the transfer of real property: a transfer below K35,000 is not computed (rate not in the text held)"] else []

#guard pgStampFirstHome 400000 == 0
#guard pgStampFirstHome 1000000 == 15000

#guard ((stampTransfer26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 400000 }] } []).map (·.due)) == [20000]
#guard ((stampTransfer26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 100000 }] } []).map (·.due)) == [4000]

def model : GlobalModel :=
  { PgGlobal.model.forYear plan with
    families := (PgGlobal.model.forYear plan).families ++ [stampTransfer26],
    unsupported := fun args g => (PgGlobal.model.forYear plan).unsupported args g ++ stampNotes26 g }

#guard (PgGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end PgGlobal.Y2026

namespace PgGlobal
open TaxKernel TaxKernel.Global

/-- Papua New Guinea with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end PgGlobal
