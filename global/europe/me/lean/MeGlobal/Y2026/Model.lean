import MeGlobal.Sub
import MeGlobal.Model
import TaxKernel.Global2
import TaxKernel.Global2.Benefits
import TaxKernel.Keys
import TaxKernel.KeyRead
import MeGlobal.FamilyIds

/-!
# ME: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: y2026/research/me.json. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/me_cfg.json`.

| 2025 family | 2026 |
|---|---|
| CIT, withholding on services | unchanged (A/B) | same |
| PIT | 160/2025: supplementary enterprise and qualifying Fund awards assessed separately | .line |
| others | unknown | |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): in 2 reworked arm(s) the tax-prefix drop was vacuous and is gone: each dropped tax is made only in defs the arm's 2025 family does not reach (agentD12/vac3.py R1-R7), so the filter kept every charge.
-/

namespace MeGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((MeGlobal.model.families.filter fun f => ["1200 Porez na dobit pravnih lica", "1200 Porez po odbitku (usluge) (pass 9)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Doprinos za Fond rada (poslodavac)", "Doprinos za osiguranje od nezaposlenosti (poslodavac)", "Porez na promet nepokretnosti", "Porez na dodatu vrijednost"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Porez na dobit pravnih lica" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "withholding tax on payments abroad" then "; 2026: Zakon o porezu na dobit pravnih lica čl. 29(1), (4); individual loan payments and extensions are separate under čl. 28a (152/22 and 28/23)" else "; 2026: Zakon o porezu na dobit pravnih lica čl. 28, profit scale; 104/26 čl. 19 applies from 1 January 2027") } })
  | "1200 Porez po odbitku (usluge) (pass 9)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ (if ch.tax == "Akontacija poreza na prihode od sportske djelatnosti" then "; 2026: ZPDFL čl. 37i–37k, 50b; Sl. list CG 67/19 i 146/21; 2026 izmjena čl. 10 tač. 4 i 50f ne mijenja ovaj prihod." else if ch.tax == "Porez po odbitku na povremenu samostalnu djelatnost" then "; 2026: ZPDFL čl. 16(5), 20(2), 48a(1); Sl. list CG 160/25 od 1.1.2026." else "; 2026: Zakon o porezu na dobit pravnih lica čl. 29 i 29b; Sl. list CG 125/23 čl. 19, 28 (od 1.1.2024); 104/26 čl. 19 primjenjuje se od 1.1.2027.") } })
  | "2200 employer contributions (gap pass)" =>
    .same "employer contributions: Zakon o doprinosima za obavezno socijalno osiguranje čl. 13, 18 left unchanged by 160/2025 (montenegro-law acts as enacted, preambles list prior amendments) (errata reviewer L me 11, A)"
  | "4400 Porez na promet nepokretnosti" =>
    .same "Zakon o porezu na promet nepokretnosti: the 2026 amendment 33/2026 changes čl. 6 only; čl. 11 rates unchanged (montenegro-law) (errata reviewer L me 10, A)"
  | "5111 Porez na dodatu vrijednost" =>
    .same "ZPDV čl. 24, 24a, 25: Sl. list CG 50/17 čl. 3, 5; 94/24 čl. 1, 6. Sl. list CG 12/26 amends place-of-supply and other provisions; the new ZPDV, 104/26 čl. 213, applies from EU accession. (builder B8, B)"
  | "1100 Gains of individuals on shares and property (reviewer G1)" => .same "Zakon o porezu na dohodak fizičkih lica as amended 19.11.2025, 30.12.2025 (art. 10 restates 15 % for art. 12 (2) income from 1.1.2026) and 21.5.2026; PwC Montenegro 7.8.2026: 15 % (agents R8, R19, B; reviewer G1)"
  | "5200 Porez na upotrebu putnickih motornih vozila (reviewer G3)" => .same "unchanged in 2026: no amendment of clan 4 in 2024-26 (reviewer RW1, A) (reviewer G3)"
  | "6000 Porez na kafu (coffee tax) (reviewer W1)" => .same "unchanged in 2026: not amended 2024-26 (R19 screen of all laws to Sluzbeni list 27.10.2026; PwC 7.8.2026 states the same rates) (reviewer RW1, A) (reviewer W1)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line MeGlobal.Social.assessedPit "ZPDFL amending acts 2025-26 read in montenegro-law (A): 160/2025 (zakon/2025/389429, 12b05b00e80e, applies from 1.1.2026) restates čl. 10 with the wage scale 0 % to 700,00 / 9 % to 1.000,00 / 15 %, the primary self-employment scale 8.400 / 12.000 and 15 % on čl. 12 (2) 3-9 unchanged; the 2026 law (zakon/2026/394390, 6be89f1cc4f9) sets 12 % only on games-of-chance winnings (čl. 12 (2) 10) from 22.5.2026; contributions amendment (zakon/2025/389470) leaves the employee rates of čl. 15 and 18; no Žabljak prirez decision after 2018. Not modelled (as in 2025): winnings, čl. 5a exemptions (2.000 EUR, newborn payment), religious officials. Supplementary enterprise: 15% on assessed profit under ZPDFL čl. 10(3), 12(2)(2), 16(4) and 17; separate PIO under Sl. list CG 160/25. Domestic own-right Officials’ Pay Act Fund pension: gross other receipt, ZPDFL čl. 37n(1)(1a),(3), 10(3), 46a; not municipal surtax income under local finance čl. 8(3)",
    families := familyYear,
    extra := [MeGlobal.Social.enterpriseFamily],
    absent := [] ++ [{ oecd := .wealth, why := "4200: not levied in 2025 and 2026: NEEDS25 (reviewer R22): Not levied in 2025 and 2026: montenegro-law ACTS.md at HEAD 16.11.2026, the complete list of acts (36,001, Sluzbeni list to 27.10.2026), screened by title: no act in force levies a net wealth tax; the only porezi na imovinu acts are 1994-1999 amendments of a Yugoslav-era law superseded by the Zakon o porezu na nepokretnosti (4100) and the Zakon o porezu na promet nepokretnosti (4400); R8 and R19 screens of 2024-26 found none. (reviewer F1)" }],
    notes := ["ME 2026: kernel 2.10.0 dated model; family statuses in MeGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => MeGlobal.K4Excise8.notes26 g ++ MeGlobal.G3Vehicles7.notes26 g ++ [] ++ droppedNotes args g ++ MeGlobal.Consumption.waterNotes g ++ MeGlobal.Social.unsupported args g ++ MeGlobal.Property.unsupported args g ++ MeGlobal.Capital.unsupported args g }

/-- Porez na nepokretnosti on a dwelling the owner lives in (2 Dec 2026). Zakon o porezu na nepokretnosti (Sl. list
CG 25/2019 ... 133/2025; Ministry of Finance consolidated text published 30.03.2026, gov.me, read 2 Dec 2026):
član 4 the owner entered in the cadastre on 1 January; član 5 «Osnovica poreza na nepokretnosti je tržišna
vrijednost nepokretnosti»; član 9 «Stopa poreza na nepokretnosti je proporcionalna i iznosi od 0,25% do 1,00%
tržišne vrijednosti nepokretnosti»; član 12 (1) «Porez na nepokretnosti na stambenom objektu, odnosno stanu koji je
prebivalište ili mjesto stalnog boravka poreskog obveznika, umanjuje se za 20% za poreskog obveznika i po 10% za
svakog člana njegovog domaćinstva, a najviše do 50% poreske obaveze». The rate is the municipality's:
`localRates.propertyTax` (percent of the market value; on the line, in the household or on the asset). The decision
of the capital in force for 2026 (Odluka o porezu na nepokretnosti, Sl. list CG - Opštinski propisi 54/19, 03/20,
49/22) was not readable, so without a rate the statutory minimum, 0,25 %, is used. A `home` asset is the taxpayer's
residence: the taxpayer's own 20 % reduction is applied (the further 10 % for each household member is not).
Not applied: the secondary-dwelling rates of član 10, the coefficients and depreciation of član 6a-6f, and the
exemption of a total base up to 5.000 euros (član 13). -/
def porezNepokretnosti : LocalTax :=
  { key := "propertyTax", name := "Porez na nepokretnosti (stan, prebivalište)", base := .assets [.home],
    unit := .percent, ratioNum := 4, ratioDen := 5, minNum := 25, minDen := 100, maxNum := 1, maxDen := 1,
    default := some { municipality := "", num := 25, den := 100, source := "Zakon o porezu na nepokretnosti čl. 9: statutory minimum 0,25 % (no municipal decision read)", date := "2026-12-02" },
    statute := "Zakon o porezu na nepokretnosti čl. 4, 5, 9 (0,25 % to 1,00 % of the market value), 12 (1) (20 % reduction for the taxpayer's residence)" }

def porezNepokretnosti26 : Family := porezNepokretnosti.family

private def isNonResidentRecord (raw : Lean.Json) : Bool :=
  (raw.getObjVal? TaxKernel.K.«nonResident».name).toOption == some (.bool true) ||
  ["resident", "taxResident"].any (fun k => (raw.getObjVal? k).toOption == some (.bool false)) ||
  ["residence", "residenceCountry"].any fun k =>
    match (raw.getObjVal? k).toOption with
    | some (.str s) => !s.isEmpty && s.toUpper != "ME"
    | _ => false

private def isResidentMe (g : CanonGlobal) : Bool :=
  if isNonResidentRecord g.raw || isNonResidentRecord g.household.raw then false
  else
    let adults := (TaxKernel.K.«adults».arr g.household.raw).toList
    if adults.isEmpty then true else adults.any (fun a => !isNonResidentRecord a)

/-- Universal child allowance (dodatak za djecu) for tax year 2026.

Sources (official Službeni list Crne Gore & Government of Montenegro):
1. Zakon o socijalnoj i dječjoj zaštiti, as amended by Sl. list CG br. 145/2021
   (https://www.sluzbenilist.me/propisi/330331, published 31.12.2021, effective 01.10.2022;
   official gazette scans sha256 p1 791fb05e8f93ca6e..., p2 101fa8ede856ecee...):
   - čl. 42 st. 1 tač. 1: «Pravo na dodatak za djecu može ostvariti dijete: 1) do navršene 18. godine života;»
   - čl. 42 st. 2: «Pravo na dodatak za djecu imaju petoro djece u porodici.»
   - čl. 44 st. 1 tač. 1: «Visina dodatka za djecu iznosi mjesečno, za dijete: 1) do navršene 18. godine života 30,00 eura;»
2. Odluka o usklađivanju visine osnova za ostvarivanje prava na materijalno obezbjeđenje i visine materijalnih davanja
   iz socijalne i dječje zaštite:
   - H1 2026: Sl. list CG br. 13/2026 (https://www.sluzbenilist.me/propisi/390431, adopted 05.02.2026, eff. 01.01.2026;
     scans sha256 p1 023024920d6e857e..., p2 f76d1f7a460e3366...), čl. 1 tač. 3 podtač. c:
     «visina dodatka za djecu iznosi mjesečno, za dijete: - do navršene 18. godine života 30,00 eura».
   - H2 2026: Sl. list CG br. 119/2026 (https://www.sluzbenilist.me/propisi/397063, pub. 11.08.2026, eff. 01.07.2026;
     scans sha256 p1 f28dcc60e66ad164..., p2 4f8e995df69f57c6...), čl. 1 tač. 3 podtač. c:
     «visina dodatka za djecu iznosi mjesečno, za dijete: - do navršene 18. godine života 30,00 eura».
   (Član 2 of both decisions indexes al. 2-6 only; universal rate stays 30,00 EUR/month = 360 EUR/year across all 12 months of 2026.)
3. Ministry of Finance and Social Welfare guidance (https://www.gov.me/clanak/dodatak-za-djecu, pub. 24.08.2021):
   residence in Montenegro («prebivalište djeteta i roditelja/staratelja»).

Conditions:
- Child under age 18 (čl. 42 st. 1 tač. 1): modelled (`c.age < 18`).
- Cap of 5 children per family (čl. 42 st. 2): modelled (`min eligible 5`).
- Household/parent residence in Montenegro: input flag (`isResidentMe`, defaults to resident when unstated).
- Not a company-only entity: modelled (`!g.companyOnly`).
- Twins/triplets cap exception (čl. 42 st. 3), disability/care/material-security higher tiers (čl. 42 st. 1 tač. 2-5,
  čl. 42 st. 4, čl. 44 st. 1 tač. 2-5), and formal application to Centar za socijalni rad: not modelled. -/
def dodatakZaDjecuAmount26 (g : CanonGlobal) : Option Int :=
  if g.companyOnly || !isResidentMe g then none
  else
    let eligible := (g.household.children.filter (·.age < 18)).length
    if eligible == 0 then none
    else some (Int.ofNat (min eligible 5) * 360)

def dodatakZaDjecu26 : BenefitRule :=
  { name := "Dodatak za djecu",
    statute := "Zakon o socijalnoj i dječjoj zaštiti čl. 42, 44 (Sl. list CG 145/2021); Odluka o usklađivanju (Sl. list CG 13/2026, 119/2026): 30,00 EUR/mjesečno (360 EUR/godišnje) po djetetu do navršene 18. godine života, za najviše petoro djece u porodici",
    amount := dodatakZaDjecuAmount26 }

def model : GlobalModel :=
  ({ MeGlobal.model.forYear plan with
    families := (MeGlobal.model.forYear plan).families ++ [porezNepokretnosti26],
    unsupported := fun args g => (MeGlobal.model.forYear plan).unsupported args g ++ porezNepokretnosti.unknown g }).withBenefits
    [dodatakZaDjecu26]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (MeGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

def svcInd26 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"b9-me-6\", \"entity\": \"company\", \"year\": 2026, \"company\": {\"profit\": 100000, \"turnover\": 500000, \"paymentsAbroad\": [{\"kind\": \"services\", \"amount\": 10000, \"toCompany\": false}]}}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((model.families.filter (·.name == "1200 Porez po odbitku (usluge) (pass 9)")).flatMap fun family => family.run [] svcInd26 []).isEmpty

private def parseCg (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (model.computeGlobal [] (parseCg "{\"id\":\"g0\",\"year\":2026,\"adults\":[{\"wages\":12000}]}")).benefits == 0
#guard (model.computeGlobal [] (parseCg "{\"id\":\"g1\",\"year\":2026,\"adults\":[{\"wages\":12000}],\"children\":[{\"age\":5}]}")).benefits == 360
#guard (model.computeGlobal [] (parseCg "{\"id\":\"g17\",\"year\":2026,\"adults\":[{\"wages\":12000}],\"children\":[{\"age\":17}]}")).benefits == 360
#guard (model.computeGlobal [] (parseCg "{\"id\":\"g18\",\"year\":2026,\"adults\":[{\"wages\":12000}],\"children\":[{\"age\":18}]}")).benefits == 0
#guard (model.computeGlobal [] (parseCg "{\"id\":\"g5\",\"year\":2026,\"adults\":[{\"wages\":12000}],\"children\":[{\"age\":1},{\"age\":3},{\"age\":5},{\"age\":7},{\"age\":9}]}")).benefits == 1800
#guard (model.computeGlobal [] (parseCg "{\"id\":\"g6\",\"year\":2026,\"adults\":[{\"wages\":12000}],\"children\":[{\"age\":1},{\"age\":3},{\"age\":5},{\"age\":7},{\"age\":9},{\"age\":11}]}")).benefits == 1800
#guard (model.computeGlobal [] (parseCg "{\"id\":\"gnr\",\"year\":2026,\"nonResident\":true,\"adults\":[{\"wages\":12000}],\"children\":[{\"age\":5}]}")).benefits == 0
#guard (model.computeGlobal [] (parseCg "{\"id\":\"gco\",\"entity\":\"company\",\"year\":2026,\"company\":{\"profit\":10000},\"children\":[{\"age\":5}]}")).benefits == 0
#guard (MeGlobal.model.computeGlobal [] (parseCg "{\"id\":\"g25\",\"year\":2025,\"adults\":[{\"wages\":12000}],\"children\":[{\"age\":5}]}")).benefits == 0

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["1200 Porez na dobit pravnih lica", "1200 Porez po odbitku (usluge) (pass 9)"].all fun n => (MeGlobal.model.families.filter (·.name == n)).length == 1
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard MeGlobal.model.families.all fun f => (f.name == "5200 Porez na upotrebu putnickih motornih vozila (reviewer G3)") == (f.id == some MeGlobal.FamilyIds.fam5200PorezNaUpotrebuPutnickihMotornihV)
#guard model.families.all fun f => (f.name == "5200 Porez na upotrebu putnickih motornih vozila (reviewer G3)") == (f.id == some MeGlobal.FamilyIds.fam5200PorezNaUpotrebuPutnickihMotornihV)
#guard MeGlobal.model.families.all fun f => (f.name == "6000 Porez na kafu (coffee tax) (reviewer W1)") == (f.id == some MeGlobal.FamilyIds.fam6000PorezNaKafuCoffeeTaxAgentW1)
#guard model.families.all fun f => (f.name == "6000 Porez na kafu (coffee tax) (reviewer W1)") == (f.id == some MeGlobal.FamilyIds.fam6000PorezNaKafuCoffeeTaxAgentW1)
end MeGlobal.Y2026

namespace MeGlobal
open TaxKernel TaxKernel.Global

/-- ME with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

def municipalPit (prior : GlobalModel) (args : List String) (household : HouseholdLine) : Lean.Json := Id.run do
  let output := prior.pit args household
  if !MeGlobal.Social.knownLocality household then
    return output.setObjVal! TaxKernel.K.«localIncomeTax».name (Lean.toJson (0 : Int))
  if household.capitalGains ≤ 0 then return output
  let other := { household with capitalGains := 0, raw := household.raw.setObjVal! TaxKernel.K.«capitalGains».name (Lean.toJson (0 : Int)) }
  return output.setObjVal! TaxKernel.K.«localIncomeTax».name (Lean.toJson (TaxKernel.K.«localIncomeTax».int (prior.pit args other)))

def municipalNotes (context : CanonGlobal) (notes : List String) : List String :=
  if context.companyOnly || MeGlobal.Social.knownLocality context.household ||
      notes.any (·.startsWith "1100 municipal surtax") then notes else
  let household := context.household
  if household.adults.any (fun adult => MeTax.wageTaxC adult.wages > 0 || adult.selfEmployment > 0) ||
      household.interest > 0 || household.dividends > 0 || household.rentalIncome > 0 || household.capitalGains > 0 ||
      context.incomes.any (fun item => [.interest, .dividend, .rent].contains item.kind && item.amount > 0) ||
      context.disposals.any (fun sale => sale.proceeds > sale.cost + sale.costs) then
    notes ++ ["1100 municipal surtax: not computed for the stated municipality or combination of municipalities; the Žabljak decision applies only within its territory (čl. 1, 3)"] else notes

def localGainScope (prior : GlobalModel) : GlobalModel :=
  { prior with pit := municipalPit prior, unsupported := fun args context => municipalNotes context (prior.unsupported args context) }

def seatCount (value : Lean.Json) : Option Nat := do
  let number ← value.getNum?.toOption
  if number.mantissa < 0 then none else
  let digits := number.mantissa.toNat
  if digits == 0 then return 0
  if number.exponent > (toString digits).length then none else
  let divisor := 10 ^ number.exponent
  if digits % divisor == 0 then some (digits / divisor) else none

def vehicleScopeReason (vehicle : Vehicle) (record : Lean.Json) : Option String := Id.run do
  if vehicle.kind != .car then return none
  let seats := (record.getObjVal? TaxKernel.K.«seats».name).toOption
  if seats.any (fun value => (seatCount value).any (· > 9)) then return some "outside the passenger-car class: more than nine seats including the driver"
  let capacity := (record.getObjVal? TaxKernel.K.«payloadKg».name).toOption
  if capacity.any (fun value => value.getNum?.toOption.any (fun number => number.mantissa > 0 && Lean.JsonNumber.lt 250 number)) then
    return some "outside the passenger-car class: permitted cargo payload exceeds 250 kg"
  if seats.any (fun value => (seatCount value).isNone) || capacity.any (fun value => !(value.getNum?.toOption.any (·.mantissa ≥ 0))) then
    return some "passenger-car classification unresolved: invalid seat count or permitted cargo payload"
  return none

def scopedVehicles (context : CanonGlobal) : List (Vehicle × Option String) :=
  let assets := context.assets.zipIdx.filterMap fun (asset, index) =>
    if asset.kind == .vehicle then some (assetJson context index) else none
  let company := if context.entity == .company then (TaxKernel.K.«vehicles».arr (context.raw.getObjValD TaxKernel.K.«company».name)).toList else []
  (context.vehicles.zip (assets ++ company)).map fun (vehicle, record) => (vehicle, vehicleScopeReason vehicle record)

def passengerFamily (tables : List VehicleTax) (original : Family) : Family :=
  if (original.id != some MeGlobal.FamilyIds.fam5200PorezNaUpotrebuPutnickihMotornihV) then original else
  { original with run := fun args context previous =>
    let vehicles := scopedVehicles context
    if !vehicles.any (fun row => row.2.isSome) then original.run args context previous else
    vehicles.zipIdx.flatMap fun ((vehicle, reason), index) =>
      if reason.isSome then [] else
      (tables.filter (·.computesIn context vehicle)).map (·.toChargeIn context vehicle index) }

def passengerNotes (context : CanonGlobal) (prior : List String) : List String :=
  let exclusions := (scopedVehicles context).zipIdx.filterMap fun ((vehicle, reason), index) => do
    let message ← reason
    return (s!"5200 Porez na upotrebu putnickih motornih vozila: vehicle {index + 1} ({vehicle.source},",
      s!"5200 vehicle {index + 1} ({vehicle.source}): {message}; passenger-car use tax not assessed (Zakon o porezu na upotrebu putničkih motornih vozila čl. 3)")
  if exclusions.isEmpty then prior else
  (prior.filter fun message => !exclusions.any (fun row => message.startsWith row.1)) ++ exclusions.map Prod.snd

def withPassengerScope (tables : List VehicleTax) (prior : GlobalModel) : GlobalModel :=
  { prior with
    families := prior.families.map (passengerFamily tables)
    unsupported := fun args context => passengerNotes context (prior.unsupported args context) }

inductive CoffeeMeasure where
  | unchanged
  | measured (grams : Int)
  | unresolved (reason : String)

def coffeeMeasure (spend : Spend) (extra : SpendX) (record : Lean.Json) : CoffeeMeasure :=
  if K4Excise8.empty spend then .unchanged else
  let legacy := spend.good == .food && MeGlobal.MeSub.ofText extra.sub == MeGlobal.MeSub.«coffeeProducts»
  let food := spend.good == .food && (MeGlobal.MeSub.ofText extra.sub == MeGlobal.MeSub.«coffeeSubstitute09019090» || MeGlobal.MeSub.ofText extra.sub == MeGlobal.MeSub.«coffeePreparation210112»)
  let drink := (spend.good == .nonAlcoholic || spend.good == .food) && MeGlobal.MeSub.ofText extra.sub == MeGlobal.MeSub.«coffeeBeverage2202»
  if spend.good == .nonAlcoholic && MeGlobal.MeSub.ofText extra.sub == MeGlobal.MeSub.«coffeeProducts» then
    .unresolved "finished beverage tariff class not identified" else
  if !(legacy || food || drink) then .unchanged else
  let value := (record.getObjVal? TaxKernel.K.«coffeeContentG».name).toOption
  let grams := value.bind (fun field => field.getInt?.toOption)
  if legacy && (value.isNone || grams == some 0) then .unchanged else
  match grams with
  | some amount =>
    if amount ≤ 0 then .unresolved "positive contained coffee mass not established" else
    match (record.getObjVal? TaxKernel.K.«massG».name).toOption with
    | none => .measured amount
    | some mass => match mass.getInt?.toOption with
      | some total => if total == -1 || amount ≤ total then .measured amount else .unresolved "contained coffee exceeds the declared net product mass"
      | none => .unresolved "net product mass is invalid"
  | none => .unresolved "contained coffee mass in grams not established"

def coffeeRun (original : Family) (args : List String) (context : CanonGlobal) (prior : List Charge) : List Charge :=
  let items := (consumptionX context).zipIdx.map fun ((spend, extra), index) =>
    let record := Consumption.itemRecord context.raw "consumption" index
    (spend, record, coffeeMeasure spend extra record)
  let unchanged := items.all fun (_, _, measure) => match measure with | .unchanged => true | _ => false
  if unchanged then original.run args context prior else
  items.flatMap fun (spend, record, measure) =>
    let assess := fun (item : Spend) (line : Lean.Json) => original.run args
      { context with consumption := [item], raw := context.raw.setObjVal! TaxKernel.K.«consumption».name (.arr #[line]) } prior
    match measure with
    | .unchanged => assess spend record
    | .unresolved _ => []
    | .measured grams =>
      let line := ((record.setObjVal! TaxKernel.K.«good».name (.str "food")).setObjVal! TaxKernel.K.«sub».name (.str "coffeeProducts")).setObjVal! TaxKernel.K.«massG».name (Lean.toJson grams)
      (assess { spend with good := .food } line).map fun row =>
        { row with statute := row.statute ++ "; Zakon o porezu na kafu čl. 3(2)(5–7), 5(2): 2,50 Eura za jedan kilogram neto mase kafe sadržane u gotovom proizvodu" }

def coffeeFamily (original : Family) : Family :=
  if (original.id != some MeGlobal.FamilyIds.fam6000PorezNaKafuCoffeeTaxAgentW1) then original else { original with run := coffeeRun original }

def coffeeContentNotes (context : CanonGlobal) (prior : List String) : List String :=
  let changes := (consumptionX context).zipIdx.filterMap fun ((spend, extra), index) =>
    let remove := s!"6000 Porez na kafu: gotovi proizvodi: not computed: input absent (\"consumption\"[{index}].\"massG\")"
    match coffeeMeasure spend extra (Consumption.itemRecord context.raw "consumption" index) with
    | .unchanged => none
    | .measured _ => some (remove, none)
    | .unresolved reason => some (remove, some s!"6000 Porez na kafu: consumption[{index}]: {reason}; coffee tax component not computed (čl. 3, 5)")
  if changes.isEmpty then prior else
    (prior.filter fun message => !message.startsWith "6000 Other taxes: not modelled" && !changes.any (fun item => message == item.1)) ++ changes.filterMap Prod.snd

def withCoffeeContent (prior : GlobalModel) : GlobalModel :=
  { prior with families := prior.families.map coffeeFamily
               unsupported := fun args context => coffeeContentNotes context (prior.unsupported args context) }

def municipalDated : DatedModel := { dated with
  base := withCoffeeContent (withPassengerScope G3Vehicles7.taxes25 (localGainScope dated.base)),
  years := dated.years.map fun model => withCoffeeContent (withPassengerScope G3Vehicles7.taxes26 (localGainScope model)) }

end MeGlobal
