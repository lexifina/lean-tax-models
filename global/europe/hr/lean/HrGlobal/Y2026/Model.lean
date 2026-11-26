import HrGlobal.Model
import HrGlobal.Y2026.Consumption
import HrGlobal.Y2026.PitLine

/-!
# Croatia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PDV | unchanged, gas 5 % to 31.3.2027 | Y2026/Consumption.lean |
| cigarettes | changed 1.1.2026 | Y2026/Consumption.lean |
| alcohol | unchanged (TEDB) | |
| fuels | C | |
| CIT | unchanged | |
| PIT, others | unknown | |
-/

namespace HrGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def carriedRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j
def carriedInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := carriedRaw g.raw, household := { g.household with year := 2025, raw := carriedRaw g.household.raw } }
def carriedExcise : Family :=
  { name := "5121 carried forward entries", covers := [.excise],
    run := fun a g p =>
      ((HrGlobal.model.families.flatMap fun f => f.run a (carriedInput g) p).filter fun ch => ch.oecd == .excise && ["Excise duty on unleaded petrol", "Excise duty on gas oil used as propellant", "Excise duty on gas oil used as heating fuel (non-business use)"].contains ch.tax).map fun ch =>
        { ch with statute := ch.statute ++ "; carried forward, 2026 unverified" } }

def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Porez na dobit" =>
    .same "Zakon o porezu na dobit: 10 % / 18 % (TEDB CIT situation 2026, secondary B)"
  | "5111 Porez na dodanu vrijednost" => .replace (HrGlobal.Y2026.Consumption.families ++ [carriedExcise])
  | "1200 withholding on payments abroad (6)" => .same "Zakon o porezu na dobit čl. 31 unchanged: NN 151/2025 (in force 1.1.2026) does not touch it; no other 2025-26 amendment in croatia-law"
  | "1200 Porez po odbitku (usluge) (8)" => .same "Zakon o porezu na dobit čl. 31 unchanged: NN 151/2025 (in force 1.1.2026) does not touch it; no other 2025-26 amendment in croatia-law"
  | "1100 Porez na dohodak od kapitalnih dobitaka" =>
    .same "Zakon o porezu na dohodak last amended NN 152/24 (basis of Pravilnik NN 157/2025); no 2026 amendment in croatia-law"
  | "5200 Posebni porez na motorna vozila" => .same "Zakon o posebnom porezu na motorna vozila čl. 5, 10, 12: croatia-law zakon/2013/241 HEAD is the NN 121/19 consolidation; a consolidation index through NN 95/26 lists no later amendment (research entry 7)"
  | "2200/3000 employer contributions" =>
    .same "the croatia-law registry (Narodne novine acts to 5.11.2026) lists the amending acts of Zakon o doprinosima (NN 84/08): the latest is NN 152/2024 (zakon/2024/2506, in force 1.1.2025), whose arts. 1-4 change čl. 7 t. 22 and 31, delete čl. 20 st. 4-5 and čl. 36 st. 4-5, and replace kuna with euro i ..."
  | "4400 Porez na promet nekretnina" =>
    .same "Zakon o porezu na promet nekretnina last amended NN 106/2018 (croatia-law zakoni.json); PwC 27.8.2026: RETT on transfers of real estate not subject to VAT (3 %, as in 2025)."
  | "4300 Porez na nasljedstva i darove" =>
    .same "inheritance and gift tax 4 % on cash, claims, securities and movables above EUR 6 700 (PwC 27.8.2026); Zakon o lokalnim porezima not amended after NN 152/2024."
  | "5200 Porez na cestovna motorna vozila (11)" =>
    .same "Zakon o lokalnim porezima not amended after NN 152/2024 (croatia-law zakoni.json amendment list, NN to 7.10.2026): road motor vehicle tax (čl. 11-12) as in 2025; TEDB 3213 new 2026 version without content change shown."
  | "4100 Porez na nekretnine (local rate input, framework pass)" =>
    .same "2026-11-23: Zakon o lokalnim porezima cl. 26-27 (in croatia-law, not amended after NN 152/2024): porez na nekretnine is paid yearly at EUR 0.60-8.00 per m2 of useful area, the exact amount set by the municipal or city council, on owners at 31 March; no tax on a permanent residence or a dwelling ..."
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "Naredba o iznosima osnovica za obračun doprinosa za 2026. (NN 150/2025): najviša mjesečna osnovica 11 958, obrt 1 295,45, paušal 797,20; Grad Zagreb 23 % / 33 % unchanged (Porezna uprava 2026); osobni odbitak 600, band 60 000 unchanged (secondary); 1.x copy HrGlobal/Y2026/Pit + (yp2026), 6 guards",
    families := familyYear,
    absent := [{ oecd := .other, why := "TEDB lists the same other direct and other indirect taxes on 2026-07-01 as on 2025-07-01 (taxIds 3181, 3201-3213, 3221, 3222; none added or removed), so the 2025 heading-6000 reading carries over ..." }, { oecd := .wealth, why := "\"There are no net wealth/worth taxes in Croatia\" (PwC individual other taxes 27.8.2026)." }],
    notes := ["Croatia 2026: kernel 2.10.0 dated model; family statuses in HrGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => HrGlobal.Other.ppmvNotes g ++ HrGlobal.Y2026.Consumption.unsupported args g ++ HrGlobal.Corporate.unsupported args g ++ HrGlobal.Capital.unsupported args g }

def model : GlobalModel := HrGlobal.model.forYear plan

#guard (HrGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end HrGlobal.Y2026

namespace HrGlobal
open TaxKernel TaxKernel.Global

/-- Croatia with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end HrGlobal
