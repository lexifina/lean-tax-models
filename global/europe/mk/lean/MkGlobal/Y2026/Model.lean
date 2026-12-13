import MkGlobal.Model
import TaxKernel.Global2
import MkGlobal.Y2026.Consumption
import MkGlobal.Y2026.PitLine
import TaxKernel.Global2.Benefits
import MkGlobal.Y2026.Benefits
import TaxKernel.Keys
import TaxKernel.KeyRead
import MkGlobal.FamilyIds

/-!
# MK: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: y2026/research/mk.json. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/mk_cfg.json`.

| 2025 family | 2026 |
|---|---|
| DDV, profit tax, withholding on services | unchanged (B) | same |
| PIT | unchanged (B) | |
| others | unknown | |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).
-/

namespace MkGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((MkGlobal.model.families.filter fun f => ["5111 Данок на додадена вредност", "1200 Данок на добивка", "1200 Данок по одбивка (технички услуги) (pass 8)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ([] : List String).any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Данок на додадена вредност" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "withholding tax on payments abroad" then "; 2026: Закон за данокот на добивка чл. 21-22: north-macedonia-law has no 2025-26 amending act (latest 2023-09-25) (errata reviewer L3 mk 4, A)" else "") ++ "; 2026: DDV rates unchanged for 2026: amendment 267/2025 (in force 30.12.2025) touches art. 14, 38 and a 199/23 deadline, not rates (research mk.json, reviewer C2, B)" } })
  | "1200 Данок на добивка" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "withholding tax on payments abroad" then "; 2026: Закон за данокот на добивка чл. 21-22: north-macedonia-law has no 2025-26 amending act (latest 2023-09-25) (errata reviewer L3 mk 4, A)" else "") ++ "; 2026: Danok na dobivka 10 % unchanged for 2026: north-macedonia-law lists no amending act of the profit tax law dated 2025-26 (repodiff find; repo coverage not proven) (research mk.json, reviewer C2, B)" } })
  | "1200 Данок по одбивка (технички услуги) (pass 8)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "withholding tax on payments abroad" then "; 2026: Закон за данокот на добивка чл. 21-22: north-macedonia-law has no 2025-26 amending act (latest 2023-09-25) (errata reviewer L3 mk 4, A)" else "") ++ "; 2026: Withholding on technical services (profit tax law) unchanged for 2026: north-macedonia-law lists no amending act of the profit tax law dated 2025-26 (research mk.json entry 3, reviewer C2; repo coverage not proven) (B)" } })
  | "5121 Акциза (цигари)" => .replace MkGlobal.Y2026.Consumption.families
  | "1100 Данок на личен доход: капитална добивка (reviewer F2)" => .same "Reviewer R8: north-macedonia-law ACTS.md screened for 2024-2026 acts (as R7 did for excise): no act amends the Закон за данокот на личен доход or the Закон за даноците на имот in 2024-26; tax/contribution acts of the period are excise (2024), global minimum tax (2025), motor-vehicle tax (amendment in force 11.1.2025), VAT (247/2025, 267/2025) and contributions (3/2025, 267/2025, 148/2026). Grade B (repo index screen; coverage of the Службен весник not proven complete). Capital gains of individuals (ЗДЛД) not amended in 2024-26. (reviewer F2)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitOfCanon26 args c) "PIT 10 % and the tax reduction: no amending act of the ЗДЛД dated 2024-26 in north-macedonia-law (reviewer C2; reviewer R8 ACTS.md screen, B). Employee contributions (Закон за придонеси): for pay of July-December 2026 the rates of Службен весник 148/2026 член 5 (in force 6.7.2026): pension and disability 19,9 %, disability and injury at work 4 % (new), health 7,5 %, additional health 0,5 %, unemployment 0,1 % (28 % -> 32 %); January-June at the 2025 rates; the year's pay split evenly (errata MK pit, reviewer R8; builder B9, B). 1.x copy MkGlobal/Y2026/Pit (build/bB9/mk_patch26.py)",
    families := familyYear,
    absent := [{ oecd := .sscEmployer, why := "Reviewer R8: north-macedonia-law ACTS.md screened for 2024-2026 acts (as R7 did for excise): no act amends the Закон за данокот на личен доход or the Закон за даноците на имот in 2024-26; tax/contribution acts of the period are excise (2024), global minimum tax (2025), motor-vehicle tax (amendment in force 11.1.2025), VAT (247/2025, 267/2025) and contributions (3/2025, 267/2025, 148/2026). Grade B (repo index screen; coverage of the Службен весник not proven complete). Contributions remain calculated on the insured person s gross pay (withheld by the employer); the 2025-26 amendments (267/2025: seasonal workers, pensioners health 13 % -> 11,8 %; 148/2026: July-December 2026 rates) add no contribution borne by the employer: not levied, as in 2025. (reviewer R8; builder B9, B)" }] ++ [{ oecd := .wealth, why := "4200: not levied in 2025 and 2026: NEEDS25 (reviewer R22): Not levied in 2025 and 2026: Zakon za danocite na imot cl. 1 (the property taxes are the property tax, the inheritance and gift tax and the real-estate transfer tax) and the north-macedonia-law act list at HEAD 16.11.2026, which holds no act creating a net wealth tax; PwC North Macedonia 2025 and 2026 list no such tax. (reviewer F1)" }],
    notes := ["MK 2026: kernel 2.10.0 dated model; family statuses in MkGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => (if g.consumption.any (fun z => z.good == .beer || z.good == .wine || z.good == .spirits) then ["MK standardalcohol: read Customs arts57-59 and full265/2024 amendment; official Ministry49251/68706 records active26Nov2026 list no later amendment. Standard rates continuity supported at gradeB; consolidated/current-register coverage is not a full Gazette audit. Art59(2) ABV rounding deferred to EU accession byart126, not applied. Fermented/intermediate products, producer-specific relief and release facts remain qualified."] else []) ++ MkGlobal.F2Gains0.notes26 g ++ MkGlobal.Consumption.excNotes g ++ droppedNotes args g }

/-- Данок на имот, the yearly property tax (3 Dec 2026). Закон за даноците на имот, as quoted by the Constitutional
Court (decision У.бр.75/2022 of 18 September 2024, ustavensud.mk, read 3 Dec 2026): art. 6 (1): «стапките на
данокот на имот ... се пропорционални и изнесуваат од 0,10% до 0,20%», fixed by decision of the municipal council
(in Skopje by the councils of its municipalities and of the City). As restated in a council decision under the Act
(Municipality of Kumanovo, 2026, kumanovo.gov.mk): the taxpayer is the owner; for the dwelling and yard «во кој
живее» the owner «има право на намалување на пресметаниот данок на имот во висина од 50%».
The rate is `localRates.propertyTax` (percent; on the line, in the household or on the asset) kept within 0.10 to
0.20; where it is not given the statutory minimum of 0.10 % is used, because the decision of the City of Skopje
for 2026 could not be read. The base is the asset's `assessed` value (the municipal assessment of market value),
else its market value. A `home` is the dwelling the owner lives in: half the tax. -/
def mkAssetJson (g : CanonGlobal) (i : Nat) : Lean.Json := (TaxKernel.K.«assets».arr g.raw).toList.getD i Lean.Json.null

/-- The rate in hundredths of a percent (10 to 20). -/
def mkPropertyRate (g : CanonGlobal) (i : Nat) : Int :=
  let pick (j : Lean.Json) : Option LocalRateDecl := (localEntry? j "propertyTax").join
  match (pick (localRatesOf (mkAssetJson g i))).orElse (fun _ => pick (localRatesJson g)) with
  | some r => min 20 (max 10 (divR .down (100 * r.num) r.den))
  | none => 10

def danokNaImot26 : Family :=
  { name := "4100 Данок на имот", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.assets.zipIdx.filterMap fun (a, i) =>
        if !a.kind.isRealEstate then none else
        let full := divR .down (mkPropertyRate g i * a.statutoryValue) 10000
        let due := if a.kind == .home then divR .down full 2 else full
        if due ≤ 0 then none else
        some (flatCharge .propertyRecurrent "Данок на имот" due (event := s!"asset {i + 1}") (level := .local) (base := a.statutoryValue)
          (statute := "Закон за даноците на имот art. 6: 0.10 % to 0.20 % by council decision (0.10 % where no rate is given); half for the dwelling the owner lives in")) }

/-- Данок на промет на недвижности. Закон за даноците на имот art. 22 (1) (same decision of the Constitutional
Court): «стапките на данокот на промет на недвижности се пропорционални и изнесуваат од 2% до 4%», fixed by the
council; the taxpayer is «продавач на недвижноста», and by exception the buyer «доколку во договорот за
купопродажба на недвижноста, е договорено данокот да го плати купувачот»; the base is the price where it is higher
than the assessed market value, else that value. On a purchase nothing therefore falls on the buyer by law; where
the contract puts the tax on the buyer (`purchases[].mkBuyerPaysTransferTax`), it is booked at
`localRates.transferTax` (percent, kept within 2 to 4), else at the statutory minimum of 2 %. -/
def mkPurchaseJson (g : CanonGlobal) (i : Nat) : Lean.Json := (TaxKernel.K.«purchases».arr g.raw).toList.getD i Lean.Json.null

def danokNaPromet26 : Family :=
  { name := "4400 Данок на промет на недвижности (купувач по договор)", covers := [.transactions],
    run := fun _ g _ =>
      g.purchases.zipIdx.filterMap fun (p, i) =>
        if !p.kind.isRealEstate || !TaxKernel.K.«mkBuyerPaysTransferTax».bool (mkPurchaseJson g i) then none else
        let bp : Int := match (localEntry? (localRatesJson g) "transferTax").join with
          | some r => min 400 (max 200 (divR .down (100 * r.num) r.den))
          | none => 200
        let v := max p.price p.assessed
        some (flatCharge .transactions "Данок на промет на недвижности" (divR .down (bp * v) 10000) (event := s!"purchase {i + 1}") (level := .local) (base := v)
          (statute := "Закон за даноците на имот art. 22: 2 % to 4 % by council decision; on the buyer only where the contract so provides")) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((danokNaImot26.run [] { id := "h", household := { id := "h" }, assets := [{ kind := .home, value := 6000000 }] } []).map (·.due)) == [3000]

def model : GlobalModel :=
  ({ MkGlobal.model.forYear plan with
    families := (MkGlobal.model.forYear plan).families ++ [danokNaImot26, danokNaPromet26] }).withBenefits
    [MkGlobal.Y2026.Benefits.detskiDodatokRule]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (MkGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["5111 Данок на додадена вредност", "1200 Данок на добивка", "1200 Данок по одбивка (технички услуги) (pass 8)"].all fun n => (MkGlobal.model.families.filter (·.name == n)).length == 1
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard MkGlobal.model.families.all fun f => (f.name == "1100 Данок на личен доход: капитална добивка (reviewer F2)") == (f.id == some MkGlobal.FamilyIds.fam1100AgentF2)
#guard model.families.all fun f => (f.name == "1100 Данок на личен доход: капитална добивка (reviewer F2)") == (f.id == some MkGlobal.FamilyIds.fam1100AgentF2)
end MkGlobal.Y2026

namespace MkGlobal
open TaxKernel TaxKernel.Global

/-- MK with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end MkGlobal
