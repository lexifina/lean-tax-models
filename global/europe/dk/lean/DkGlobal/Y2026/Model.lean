import DkGlobal.Model
import DkGlobal.Y2026.PitLine
import DkGlobal.Y2026.Wealth
import DkGlobal.Y2026.Property

/-!
# Denmark: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT | changed (Y2026/PitLine.lean): 1.x DKTax.p2026, year forced to 2026 | lov 482/2024 |
| moms | kept (filter), excises dropped C | |
| selskabsskat, begrænset skattepligt, tinglysning | unchanged | |
| boafgift | changed (Y2026/Wealth.lean): bundfradrag 392 300 | § 6 |
| others | unknown | |
| ejendomsværdiskat | changed (Y2026/Property.lean): progressionsgrænse 9 007 000 | SKM 2026 |
-/

namespace DkGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((DkGlobal.model.families.filter fun f => ["5111 Merværdiafgift (moms)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => [].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Selskabsskat" =>
    .same "SKM selskabsskatteloven table 2026: § 17, stk. 1 22 pct."
  | "1200 Begrænset skattepligt (udbytte, renter, royalty) (8)" =>
    .same "SKM selskabsskatteloven table 2026: § 2, stk. 3 kildeskat 22 / 15 / 22 pct."
  | "4400 Tinglysningsafgift (ejerskifte)" =>
    .same "SKM tinglysningsafgiftsloven table 2026: ejerskifte 0,6 pct. + 1 850 kr."
  | "4300 Boafgift og tillægsboafgift" => .replace DkGlobal.Y2026.Wealth.families
  | "4100 Ejendomsværdiskat" => .replace DkGlobal.Y2026.Property.families
  | "5111 Merværdiafgift (moms)" => .replace ((DkGlobal.model.families.filter (·.name == "5111 Merværdiafgift (moms)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !([].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "Excise" then "; 2026: Excise on the model goods unchanged in 2026: cigarettes 193,54 øre/stk. + 1 pct. and spiritus 150,00 kr./l ren alkohol in the Skatteministeriet 2026 rate tables of 22.5.2026 (research/src/dk/skm_tobaksafgiftsloven.html, skm_spiritusafgiftsloven.html), equal to the 2025 values 1 935,4 DKK per 1 000 + 1 % and 15 000 DKK per hl; beer and still wine: EC TEDB tax 4065 identical on 1.7.2025 and 1.7.2026 (research/src/tedb/DK). The 2026 change is the indexation of the energy and CO2 rates (gasolie 6 522 -> 6 588 DKK per 1 000 l), on fuels the model charges in neither year (B; comparison)" else "; 2026: SKM momsloven table 2026: § 33 25 pct.; registreringsgrænse 50 000 kr.; TEDB VAT 2026 rate categories identical to 2025.") } })
  | "1200 Kildeskat, personer (udbytte, renter, royalty, tjenesteydelser) (9)" =>
    .same "None touches § 2 stk. 1 nr. 6-8, § 65 stk. 1 (27 %) or the 22 % of § 65 C stk. 1."
  | "3000 Lønsumsafgift financial sector" => .replace []
  | "2200/3000 employer contributions" =>
    .same "ATP-loven § 15 stk. 6 (employer 2/3); BEK 1621/2023 § 2 (A-sats 3.564 kr. a year) valid until 11.11.2026; borger.dk ATP-satser for 2026: 99,00 + 198,00 kr. a month = 3.564 kr. a year, as 2025 (the BEK from 12.11.2026 not read: B)"
  | "4100 Grundskyld (Københavns Kommune)" =>
    .same "No amendment of par. 17 or par. 28 was located (the 2024-26 amending acts L 562/2025 and others were not read in full), hence B."
  | "5200 Brændstofforbrugsafgift (grøn ejerafgift) (11)" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "PSL as amended by lov nr. 482 af 22/05/2024 Section 1 (mellemskat 7,5 % > 641 200, topskat 7,5 % > 777 900, toptopskat 5 % > 2 592 700, skatteloft 44,57 %, personfradrag 54 100) and LL Section 9 J (12,75 %, 63 300): SKM personskatteloven table 2026 (pit); the 1.x model DKTax.p2026 (paramsFor 2026) holds these values; ATP and Koebenhavn 23,39 % per 1.x p2026 (ATP assumed unchanged)",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "Formueskat not levied in 2026 (abolished from 1997): the PSL / SKM 2026 rate tables show no formueskat" }],
    notes := ["Denmark 2026: kernel 2.10.0 dated model; family statuses in DkGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => DkGlobal.Corporate.unsupported args g ++ DkGlobal.Property.unsupported args g ++ DkGlobal.Y2026.Wealth.unsupported g ++ droppedNotes args g ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel || s.good == .heatingOil) then ["5121 DK 2026: excise on petrol, diesel and heating oil not charged, as in 2025 (incomplete); the 2026 energy and CO2 rates are indexed (gasolie 6 588 DKK per 1 000 l, TEDB)"] else []) }

def model : GlobalModel := DkGlobal.model.forYear plan

#guard (DkGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end DkGlobal.Y2026

namespace DkGlobal
open TaxKernel TaxKernel.Global

/-- Denmark with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end DkGlobal
