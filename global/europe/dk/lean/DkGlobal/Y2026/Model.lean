import DkGlobal.Model
import DkGlobal.Y2026.PitLine
import DkGlobal.Y2026.Wealth
import DkGlobal.Y2026.Property
import TaxKernel.Keys
import TaxKernel.KeyRead
import DkGlobal.FamilyIds
import DkGlobal.ChargeIds

/-!
# Denmark: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/dk.json`. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/dk_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | changed (Y2026/PitLine.lean): 1.x DKTax.p2026, year forced to 2026 | lov 482/2024 |
| moms | kept (filter), excises dropped C | |
| selskabsskat, begrænset skattepligt, tinglysning | unchanged | |
| boafgift | changed (Y2026/Wealth.lean): bundfradrag 392 300 | § 6 |
| others | unknown | |
| ejendomsværdiskat | changed (Y2026/Property.lean): progressionsgrænse 9 007 000 | SKM 2026 |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).
-/

namespace DkGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((DkGlobal.model.families.filter fun f => ["5111 Merværdiafgift (moms)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => [].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Selskabsskat" =>
    .same "SKM selskabsskatteloven table 2026: § 17, stk. 1 22 pct."
  | "1200 Begrænset skattepligt (udbytte, renter, royalty) (pass 8)" =>
    .same "SKM selskabsskatteloven table 2026: § 2, stk. 3 kildeskat 22 / 15 / 22 pct."
  | "4400 Tinglysningsafgift (ejerskifte)" =>
    .same "SKM tinglysningsafgiftsloven table 2026: ejerskifte 0,6 pct. + 1 850 kr."
  | "4300 Boafgift og tillægsboafgift" => .replace DkGlobal.Y2026.Wealth.families
  | "4100 Ejendomsværdiskat" => .replace DkGlobal.Y2026.Property.families
  | "5111 Merværdiafgift (moms)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch =>
          if ([DkGlobal.ChargeIds.EnergiafgiftOgCo2AfgiftBlyfriBenzin98Pct, DkGlobal.ChargeIds.EnergiafgiftOgCo2AfgiftFyringsgasolie, DkGlobal.ChargeIds.EnergiafgiftOgCo2AfgiftSvovlfriDiesel68P].any ch.isId) then ch
          else { ch with statute := ch.statute ++ (if ([DkGlobal.ChargeIds.ExciseDutyOnBeer, DkGlobal.ChargeIds.ExciseDutyOnCigarettes, DkGlobal.ChargeIds.ExciseDutyOnEthylAlcohol, DkGlobal.ChargeIds.ExciseDutyOnStillWine].any ch.isId) then "; 2026: Excise on tobacco and alcohol unchanged in 2026: cigarettes 193,54 øre/stk. + 1 pct. and spiritus 150,00 kr./l ren alkohol in the Skatteministeriet 2026 rate tables of 22.5.2026 (research/src/dk/skm_tobaksafgiftsloven.html, skm_spiritusafgiftsloven.html), equal to the 2025 values 1 935,4 DKK per 1 000 + 1 % and 15 000 DKK per hl; beer and still wine: EC TEDB tax 4065 identical on 1.7.2025 and 1.7.2026 (research/src/tedb/DK)" else "; 2026: SKM momsloven table 2026: § 33 25 pct.; registreringsgrænse 50 000 kr.; TEDB VAT 2026 rate categories identical to 2025.") } })
  | "1200 Kildeskat, personer (udbytte, renter, royalty, tjenesteydelser) (pass 9)" =>
    .same "None touches § 2 stk. 1 nr. 6-8, § 65 stk. 1 (27 %) or the 22 % of § 65 C stk. 1. (Reviewer R1; builder B1, A)"
  | "3000 Lønsumsafgift financial sector" => .replace []
  | "2200/3000 employer contributions" =>
    .same "ATP-loven § 15 and borger.dk ATP-satser for 2026: employer contribution for declared monthly A/C/E/F by 39/78/117 credited hours, constant for 12 months. C/E/F require final public-sector classification; otherwise full-time A remains the default."
  | "4100 Grundskyld (Københavns Kommune)" =>
    .same "No amendment of par. 17 or par. 28 was located (the 2024-26 amending acts L 562/2025 and others were not read in full), hence B. (reviewer RW1; builder Y1, B)"
  | "5200 Brændstofforbrugsafgift (grøn ejerafgift) (pass 11)" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "PSL as amended by lov nr. 482 af 22/05/2024 Section 1 (mellemskat 7,5 % > 641 200, topskat 7,5 % > 777 900, toptopskat 5 % > 2 592 700, skatteloft 44,57 %, personfradrag 54 100) and LL Section 9 J (12,75 %, 63 300): SKM personskatteloven table 2026 (research dk.json pit, A); the 1.x model DKTax.p2026 (paramsFor 2026) holds these values; ATP and Koebenhavn 23,39 % per 1.x p2026 (ATP assumed unchanged, B)",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "Formueskat not levied in 2026 (abolished from 1997): the PSL / SKM 2026 rate tables show no formueskat (research dk.json entry 15, B)" }],
    notes := ["Denmark 2026: kernel 2.10.0 dated model; family statuses in DkGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => DkGlobal.Corporate.unsupported args g ++ DkGlobal.Property.unsupported args g ++ DkGlobal.Y2026.Wealth.unsupported g ++ droppedNotes args g }

/-- Pensionsafkastskat (PAL) 15.3% (LBK nr. 12 af 06/01/2023, PAL § 2) and aktiesparekontoskat 17%
(LBK nr. 281 af 13/03/2025, Aktiesparekontoloven §§ 13-14; 2026 deposit ceiling DKK 174 200 per § 9, stk. 1 / SKM 2026). -/
def savingYield26 : Family :=
  { name := "1100 Pensionsafkastskat (PAL) og aktiesparekontoskat", covers := [.pit],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let palBase := pos (TaxKernel.K.«dkPalTaxableReturn».int g.household.raw)
      let askBase := pos (TaxKernel.K.«dkAskTaxableReturn».int g.household.raw)
      let pal := if palBase == 0 then [] else
        [flatCharge .pit "Pensionsafkastskat (PAL)" (divR .halfUp (palBase * 153) 1000) (base := palBase)
          (statute := "Pensionsafkastbeskatningsloven (LBK nr. 12 af 06/01/2023) § 2: 15,3 pct. af det skattepligtige afkast (2026)")]
      let ask := if askBase == 0 then [] else
        [flatCharge .pit "Aktiesparekontoskat" (divR .halfUp (askBase * 17) 100) (base := askBase)
          (statute := "Aktiesparekontoloven (LBK nr. 281 af 13/03/2025) §§ 13-14: 17 pct. af beskatningsgrundlaget (2026; indskudsloft 174 200 kr. efter § 9, stk. 1)")]
      pal ++ ask }

def model : GlobalModel :=
  let base := DkGlobal.model.forYear plan
  { base with
    route := fun g =>
      let c := base.route g
      if g.entity == .company then c else
      match c.raw with
      | .obj _ =>
        let raw := if TaxKernel.K.«dkAtpMonthlyHoursKnown».bool g.raw then c.raw.setObjVal! TaxKernel.K.«_dkAtpHoursKnownRoot».name (Lean.Json.bool true) else c.raw
        let raw := if TaxKernel.K.«oecd».bool g.raw then raw.setObjVal! TaxKernel.K.«_dkGlobalOecd».name (Lean.Json.bool true) else raw
        { c with raw := raw }
      | _ => c,
    families := base.families ++ [savingYield26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (DkGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["5111 Merværdiafgift (moms)"].all fun n => (DkGlobal.model.families.filter (·.name == n)).length == 1
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard DkGlobal.model.families.all fun f => (f.name == "2200/3000 employer contributions") == (f.id == some DkGlobal.FamilyIds.fam22003000EmployerContributions)
#guard model.families.all fun f => (f.name == "2200/3000 employer contributions") == (f.id == some DkGlobal.FamilyIds.fam22003000EmployerContributions)
end DkGlobal.Y2026

namespace DkGlobal
open TaxKernel TaxKernel.Global

/-- Denmark with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end DkGlobal
