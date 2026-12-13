import HrGlobal.Model
import HrGlobal.Y2026.Consumption
import HrGlobal.Y2026.PitLine
import TaxKernel.Keys
import TaxKernel.KeyRead
import HrGlobal.ChargeIds

/-!
# Croatia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/hr.json`. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/hr_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PDV | unchanged (B), gas 5 % to 31.3.2027 | Y2026/Consumption.lean |
| cigarettes | changed 1.1.2026 (B) | Y2026/Consumption.lean |
| alcohol | unchanged (B, TEDB) | |
| fuels | C | |
| CIT | unchanged (B) | |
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
      ((HrGlobal.model.families.flatMap fun f => f.run a (carriedInput g) p).filter fun ch => ch.oecd == .excise && (ch.isId HrGlobal.ChargeIds.ExciseDutyOnUnleadedPetrol || ch.isId HrGlobal.ChargeIds.ExciseDutyOnGasOilUsedAsPropellant || ch.isId HrGlobal.ChargeIds.ExciseDutyOnGasOilUsedAsHeatingFuelNonBu)).map fun ch =>
        { ch with statute := ch.statute ++ "; carried forward, 2026 unverified" } }

def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Porez na dobit" =>
    .same "Zakon o porezu na dobit: 10 % / 18 % (TEDB CIT situation 2026, research hr.json, secondary B)"
  | "5111 Porez na dodanu vrijednost" => .replace (HrGlobal.Y2026.Consumption.families ++ [carriedExcise])
  | "1200 withholding on payments abroad (pass 6)" => .same "Zakon o porezu na dobit čl. 31 unchanged: NN 151/2025 (in force 1.1.2026) does not touch it; no other 2025-26 amendment in croatia-law (errata reviewer L hr 5, 6, A)"
  | "1200 Porez po odbitku (usluge) (pass 8)" => .same "Zakon o porezu na dobit čl. 31 unchanged: NN 151/2025 (in force 1.1.2026) does not touch it; no other 2025-26 amendment in croatia-law (errata reviewer L hr 5, 6, A)"
  | "1100 Porez na dohodak od kapitalnih dobitaka" =>
    .same "Zakon o porezu na dohodak last amended NN 152/24 (basis of Pravilnik NN 157/2025); no 2026 amendment in croatia-law (errata reviewer L hr 0, A)"
  | "5200 Posebni porez na motorna vozila" => .same "Zakon o posebnom porezu na motorna vozila čl. 5, 10, 12: croatia-law zakon/2013/241 HEAD is the NN 121/19 consolidation; a consolidation index through NN 95/26 lists no later amendment (research c2025/hr.json entry 7, B)"
  | "2200/3000 employer contributions" =>
    .same "the croatia-law registry (Narodne novine acts to 5.11.2026) lists the amending acts of Zakon o doprinosima (NN 84/08): the latest is NN 152/2024 (zakon/2024/2506, in force 1.1.2025), whose arts. 1-4 change čl. 7 t. 22 and 31, delete čl. 20 st. 4-5 and čl. 36 st. 4-5, and replace kuna with euro i ... (Reviewer R2; builder B2, A)"
  | "4400 Porez na promet nekretnina" =>
    .same "Zakon o porezu na promet nekretnina last amended NN 106/2018 (croatia-law zakoni.json); PwC 27.8.2026: RETT on transfers of real estate not subject to VAT (3 %, as in 2025). (Reviewer R15; builder B13, B)"
  | "4300 Porez na nasljedstva i darove" =>
    .same "inheritance and gift tax 4 % on cash, claims, securities and movables above EUR 6 700 (PwC 27.8.2026); Zakon o lokalnim porezima not amended after NN 152/2024. (Reviewer R15; builder B13, B)"
  | "5200 Porez na cestovna motorna vozila (pass 11)" =>
    .same "Zakon o lokalnim porezima not amended after NN 152/2024 (croatia-law zakoni.json amendment list, NN to 7.10.2026): road motor vehicle tax (čl. 11-12) as in 2025; TEDB 3213 new 2026 version without content change shown. (Reviewer R15; builder B13, B)"
  | "4100 Porez na nekretnine (local rate input, framework pass)" =>
    .same "2026-11-23: Zakon o lokalnim porezima cl. 26-27 (in croatia-law, not amended after NN 152/2024): porez na nekretnine is paid yearly at EUR 0.60-8.00 per m2 of useful area, the exact amount set by the municipal or city council, on owners at 31 March; no tax on a permanent residence or a dwelling ... (reviewer RW1; builder Y1, B)"
  | _ => .unknown

/-- Shares or company stakes given or sold cheaply by the employer (2 Dec 2026). Zakon o porezu na dohodak čl. 21
st. 4 t. 3 (NN 106/18 čl. 9; NN 114/23 čl. 10 adds «te udjela u društvu»): «primici u naravi po osnovi dodjele ili
opcijske kupnje vlastitih dionica po povoljnijim uvjetima koje poslodavci ... daju radnicima» are not employment
income; čl. 21 st. 5: they are «dohotkom od kapitala iz članka 68.». čl. 68 st. 2 and 7 (NN 106/18 čl. 18, NN 114/23
čl. 27): the receipt is «u visini tržišne vrijednosti ili razlike između tržišne vrijednosti dodijeljenih dionica i
plaćene naknade». čl. 70 st. 18 (NN 114/23 čl. 28: «od 20 %» replaced by «od 24 %»): tax at 24 %, withheld by the
company, final. NN 152/24 does not change these articles. Adult keys: `employerSharesValue` (market value of the
shares or stakes received from the employer in the year) and `employerSharesPricePaid` (what the worker paid; absent:
nothing). No key: no charge. The value must not also be entered in `wages`. Whole euros, rounded down. -/
def ownSharesFamily : Family :=
  { name := "1100 dohodak od kapitala: dodjela dionica i udjela (čl. 68)", covers := [],
    run := fun _ g _ =>
      (TaxKernel.K.«adults».arr g.household.raw).toList.zipIdx.flatMap fun (a, i) =>
        let inc := max (TaxKernel.K.«employerSharesValue».int a - max (TaxKernel.K.«employerSharesPricePaid».int a) 0) 0
        if inc ≤ 0 then [] else
        [flatCharge .pit "Porez na dohodak od kapitala: dodjela ili opcijska kupnja dionica i udjela (24 %)" (24 * inc / 100)
          (event := s!"adult {i + 1}") (base := inc)
          (statute := "Zakon o porezu na dohodak čl. 21 st. 4 t. 3, čl. 68 st. 2 i 7, čl. 70 st. 18 (NN 106/18, NN 114/23): 24 % of the market value less the price paid; not employment income")] }

/-- Associated companies used only to stay under the lower profit-tax rate (2 Dec 2026). Opći porezni zakon čl. 12.a
(NN 121/19 čl. 1) st. 1 t. 3: «poduzetnik koristi povezana društva s isključivom svrhom korištenja niže porezne stope
radi izbjegavanja plaćanja poreza ili smanjenja porezne obveze»; st. 4: the tax is computed «kao da tih opisanih
korištenja poreznih pogodnosti protivno svrsi zakona nije bilo». Zakon o porezu na dobit čl. 28: 10 % with revenue up
to 1.000.000,00 eura, 18 % above. Company key `associatedCompanies`: a list of records {`revenue`, `artificialSplit`};
the revenue of the records with `artificialSplit` true (the finding of čl. 12.a st. 1 t. 3) is added to the company's
own revenue for the rate test, and the profit bears 18 % when the total is above 1,000,000. Without a flagged record
nothing changes: association alone does not move the rate. -/
def associatedFamily : Family :=
  { name := "1200 Porez na dobit: povezana društva (Opći porezni zakon čl. 12.a)", covers := [],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let co := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Lean.Json.null
      let extra := isum ((TaxKernel.K.«associatedCompanies».arr co).toList.map fun r =>
        if TaxKernel.K.«artificialSplit».bool r then max (TaxKernel.K.«revenue».int r) 0 else 0)
      let own := g.company.turnover
      let p := max g.company.profit 0
      if extra ≤ 0 || own > 1000000 || own + extra ≤ 1000000 || p ≤ 0 then [] else
      [flatCharge .cit "Porez na dobit: 18 % umjesto 10 % (povezana društva, čl. 12.a)" (1800 * p / 10000 - 1000 * p / 10000) (base := p)
        (statute := s!"Opći porezni zakon čl. 12.a st. 1 t. 3 i st. 4; Zakon o porezu na dobit čl. 28: revenue {own} with the associated companies' {extra} is above 1.000.000,00 eura, so 18 %")] }

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "Naredba o iznosima osnovica za obračun doprinosa za 2026. (NN 150/2025, A): najviša mjesečna osnovica 11 958, obrt 1 295,45, paušal 797,20; Grad Zagreb 23 % / 33 % unchanged (Porezna uprava 2026, A); osobni odbitak 600, band 60 000 unchanged (B, secondary); 1.x copy HrGlobal/Y2026/Pit + build/b2/hr_patch26.py (yp2026), 6 guards",
    families := familyYear,
    extra := [ownSharesFamily, associatedFamily],
    absent := [{ oecd := .other, why := "TEDB lists the same other direct and other indirect taxes on 2026-07-01 as on 2025-07-01 (taxIds 3181, 3201-3213, 3221, 3222; none added or removed), so the 2025 heading-6000 reading carries over ... (builder B13)" }, { oecd := .wealth, why := "\"There are no net wealth/worth taxes in Croatia\" (PwC individual other taxes 27.8.2026). (builder B13)" }],
    notes := ["Croatia 2026: kernel 2.10.0 dated model; family statuses in HrGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => HrGlobal.Other.ppmvNotes g ++ HrGlobal.Y2026.Consumption.unsupported args g ++ HrGlobal.Corporate.unsupported args g ++ HrGlobal.Capital.unsupported args g }

def model : GlobalModel := HrGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (HrGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

end HrGlobal.Y2026

namespace HrGlobal
open TaxKernel TaxKernel.Global

/-- Croatia with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end HrGlobal
