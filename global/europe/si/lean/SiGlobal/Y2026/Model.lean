import SiGlobal.Model
import TaxKernel.Global2
import SiGlobal.Y2026.PitLine
import SiGlobal.Y2026.Social
import TaxKernel.Keys
import TaxKernel.KeyRead
import SiGlobal.HistoricalEmployer
import SiGlobal.Social
import SiGlobal.Y2026.Pit.Params
import SiGlobal.FamilyIds

namespace SiGlobal.Y2026.Excise
open TaxKernel TaxKernel.Global SiGlobal.Consumption
/-! Key 2026 (builder 5, research c2025/si.json entry 3, B): energy decrees of 2026 per the FURS overview (last change
22. 9. 2026): Ur. l. RS 38/26 (10. 3.), 108/26 (24. 3.), and the references the sheet prints as 599/26 (12. 5.), 953/26
(16. 6.), 1458/26 (20. 9.), 1464/26 (22. 9.); alcohol and cigarettes unchanged since 1. 6. 2025 (ALK/TOB sheets).
Natural gas as motor fuel 8,54 EUR/MWh from 1. 1. 2026 (0 in 2025) not modelled (no canonical motor gas). 

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).
-/
def petrolWin26 : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × String × Int) :=
  [(none, (some (TaxKernel.Global.CalDay.ymd 2026 3 10)), "Ur. l. RS 106/25", 49934), ((some (TaxKernel.Global.CalDay.ymd 2026 3 10)), (some (TaxKernel.Global.CalDay.ymd 2026 5 12)), "Ur. l. RS 38/26", 47457),
   ((some (TaxKernel.Global.CalDay.ymd 2026 5 12)), (some (TaxKernel.Global.CalDay.ymd 2026 6 16)), "ref. 599/26", 42625), ((some (TaxKernel.Global.CalDay.ymd 2026 6 16)), none, "ref. 953/26", 41759)]
def dieselWin26 : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × String × Int) :=
  [(none, (some (TaxKernel.Global.CalDay.ymd 2026 3 10)), "Ur. l. RS 106/25", 43869), ((some (TaxKernel.Global.CalDay.ymd 2026 3 10)), (some (TaxKernel.Global.CalDay.ymd 2026 3 24)), "Ur. l. RS 38/26", 36277), ((some (TaxKernel.Global.CalDay.ymd 2026 3 24)), none, "Ur. l. RS 108/26", 33000)]
def heatWin26 : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × String × Int) :=
  [(none, (some (TaxKernel.Global.CalDay.ymd 2026 3 10)), "Ur. l. RS 106/25", 17700), ((some (TaxKernel.Global.CalDay.ymd 2026 3 10)), (some (TaxKernel.Global.CalDay.ymd 2026 3 24)), "Ur. l. RS 38/26", 11180), ((some (TaxKernel.Global.CalDay.ymd 2026 3 24)), (some (TaxKernel.Global.CalDay.ymd 2026 9 20)), "Ur. l. RS 108/26", 7875),
   ((some (TaxKernel.Global.CalDay.ymd 2026 9 20)), (some (TaxKernel.Global.CalDay.ymd 2026 9 22)), "ref. 1458/26", 4200), ((some (TaxKernel.Global.CalDay.ymd 2026 9 22)), none, "ref. 1464/26", 2100)]
def si26 : List ExciseRule :=
  siRules petrolWin26 dieselWin26 heatWin26 [(none, none, "Ur. l. RS 35/25, unchanged in 2026", 1295, 14124)]
    [(none, none, "Ur. l. RS 34/25, unchanged in 2026", 970900, 2160, 150)]
-- guards: each 2026 window (100 000 l); alcohol and cigarettes as from 1. 6. 2025
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (siFuel .petrol "p" "" petrolWin26).map (fun e => e.dutyOn { good := .petrol, amount := 170000, quantity := 100000000 } {}) == [49934, 47457, 42625, 41759]
#guard (siFuel .diesel "d" "" dieselWin26).map (fun e => e.dutyOn { good := .diesel, amount := 160000, quantity := 100000000 } {}) == [43869, 36277, 33000]
#guard (siFuel .heatingOil "h" "" heatWin26).map (fun e => e.dutyOn { good := .heatingOil, amount := 120000, quantity := 100000000 } {}) == [17700, 11180, 7875, 4200, 2100]
#guard ((si26.filter (·.good == .cigarettes)).map fun e => e.dutyOn { good := .cigarettes, amount := 250, quantity := 1000000 } {}) == [151]
#guard ((si26.filter (·.good == .spirits)).map fun e => e.dutyOn { good := .spirits, amount := 5000, quantity := 250000, abvBp := 4000 } {}) == [1412]
end SiGlobal.Y2026.Excise

/-!
# Slovenia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/si.json`. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/si_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | changed (FURS Lestvica 2026, A; OZP, child benefit from 1.3.2026 C) | Y2026/PitLine.lean, Y2026/Pit/ |
| DDV, wine excise | unchanged (B) | filter |
| excises (fuel, beer, spirits, cigarettes) | changed: 2026 fuel decrees (B; builder 5, c2025 si 3) | Excise above, 5111 .replace |
| employer SSC | unchanged (B), LTC C | filter |
| CIT | unchanged (B) | |
| capital gains, WHT x2 | unchanged (A; builder 5, errata L2 si 0, 5, 6) | filter / same |
| employer LTC | changed: 1,00 % of 2026 pay (A; si 16) | Y2026/Social.lean |
| others | unknown | |
-/

namespace SiGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((SiGlobal.model.families.filter fun f => ["5111 Davek na dodano vrednost", "2200/3000 employer contributions"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ([] : List String).any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Davek od dohodkov pravnih oseb" =>
    .same "ZORZFS 64. člen (1): 22 % 'za leta 2024, 2025, 2026, 2027 in 2028' (as read for 2025) and TEDB CIT situation 2026: 22 % unchanged (B)"
  | "5111 Davek na dodano vrednost" => .replace [{ (SiGlobal.Consumption.vatExFamily []) with
      run := fun a g p => ((SiGlobal.Consumption.vatExFamily []).run a g p).map (fun ch => { ch with statute := ch.statute ++ "; 2026: VAT 22 / 9,5 / 5 % unchanged (TEDB VAT 2026, B); wine excise 0 EUR: TEDB SI 4150 alcohol section 1. 7. 2026 identical to 1. 7. 2025 (B)" })
        ++ exciseRuleCharges SiGlobal.Y2026.Excise.si26 g }]
  | "2200/3000 employer contributions" => .replace SiGlobal.Y2026.Social.families
  | "1100 Dohodnina od dobička iz kapitala" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with event := (if ch.event == "disposals 2025" then "disposals 2026" else ch.event), statute := ch.statute ++ "; 2026: ZDoh-2 132. člen (25/20/15/0 % by holding period) unchanged (slovenia-law NPB version from 5.6.2025; errata reviewer L2 si 0, A)" } })
  | "1200 withholding on payments abroad (pass 6)" =>
    .same "ZDDPO-2 70. člen 15 % unchanged (slovenia-law NPB version from 21.11.2025; errata reviewer L2 si 5, A)"
  | "1200 Davčni odtegljaj (storitve) (pass 8)" =>
    .same "ZDDPO-2 70. člen 15 % unchanged (slovenia-law NPB version from 21.11.2025; errata reviewer L2 si 6, A)"
  | "5200 Letna dajatev za uporabo vozil v cestnem prometu" => .same "Uredba o letni dajatvi za uporabo vozil v cestnem prometu: PIS register URED7631 read 2026-11-22, citation Uradni list RS 23/18 in 52/24, Veljaven predpis, consolidation NPB 1 in use from 1.1.2025, no later amending decree; ZDajMV 6.-8. člen at slovenia-law zakon/2017/zako6437 (research c2025/si.json entry 7, A)"
  | "4400 Davek na promet nepremičnin" =>
    .same "real estate transfer tax 2 % unless VAT is charged (PwC corporate other taxes 15.7.2026) = 2025 model. (Reviewer R15; builder B13, B)"
  | "4300 Davek na dediščine in darila (reviewer F2)" => .same "NEEDS25 (reviewer R22): Davek na dediscine in darila (ZDDD), FURS official guidance (56th edition, November 2024), the edition the FURS area page (refreshed 16.12.2025) still serves on 23.11.2026, so it states the law for 2025 and 2026: the recipient pays on the value received net of debts, costs and charges; first-order heirs and donees (spouse, children; also children-in-law and stepchildren) are exempt (ZDDD art. 9); for movables the base is reduced by EUR 5,000 and gifts of movables below EUR 5,000 are not taxed; marginal rates by band (art. 8): second order (parents, brothers and sisters and their descendants) 5 % to EUR 10,000, 6 % to 50,000, 7 % to 100,000, 8 % to 200,000, 10 % to 300,000, 12 % to 400,000, 14 % above; third order (grandparents) 8, 9, 10, 11, 13, 15, 17 %; all others 12, 16, 20, 25, 30, 35, 39 % (the table gives the cumulative amounts, e.g. EUR 500 + 6 % above 10,000). FURS example: EUR 28,333.33 inherited by a second-order heir: 500 + 6 % of 18,333.33 = EUR 1,600. (reviewer F2)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "FURS Obvestilo o lestvici za odmero dohodnine in olajšave za leto 2026 (15. 12. 2025; Pravilnik Ur. l. RS 104/25): brackets 9 721,43 / 28 592,44 / 57 184,88 / 82 346,23, general/child/dependant/70+/young allowances (A); employee 22,10 % + LTC 1 % all year (ZDOsk-1, B); 1.x copy SiGlobal/Y2026/Pit (build/b2/si_patch26.py); child benefit: official2026 March tables, January-February2025 tables; reference-income and application history remain incomplete. OZP from 1.3.2026 (Ur. l. RS 16/2026), 2026 minimum wage (1.481,88 EUR), s.p. 40,20 % rate & 2026 PP bases/lump sums, and ZPZR (Ur. l. RS 91/25, 32/26) čl. 6-7 flat-rate s.p. schedule read (ownsi, A)",
    families := familyYear,
    absent := [{ oecd := .other, why := "TEDB lists the same other direct and other indirect taxes on 2026-07-01 as on 2025-07-01 (taxIds 812, 6880, 536, 537, 543, 545, 714, 811, 813, 814, 3741; none added or removed), so the 2025 headin ... (builder B13)" }],
    notes := ["Slovenia 2026: kernel 2.10.0 dated model; family statuses in SiGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => SiGlobal.F2Gifts17.notes26 g ++ SiGlobal.Consumption.unsupported args g ++ droppedNotes args g ++ SiGlobal.Y2026.Social.unsupported args g ++ SiGlobal.Capital.unsupported args g ++ SiGlobal.Other.dvNotes [] g }

/-- Davek od premoženja na posest stavb (2 Dec 2026). Zakon o davkih občanov (ZDO), kept in force by the
Constitutional Court decision U-I-313/13-86 (Uradni list RS 22/2014), read 2 Dec 2026 in the Financial
Administration's consolidated text and its description «Obdavčitev z davkom od premoženja» (12th edition, January
2026, fu.gov.si). Art. 14 (156): «Davek od premoženja plačujejo fizične osebe, ki posedujejo» buildings, parts of
buildings, dwellings and garages; art. 15 (157): the taxpayer is «lastnik oziroma uživalec»; art. 16 (158): «Osnova
za davek od premoženja ... je vrednost stavbe», found by the ministry's criteria in the way the municipality
fixes, and «se zniža za znesek, ki ustreza vrednosti 160 m2 stanovanjske površine» where the owner or close family
lived there permanently in the year before. Art. 17 (159) as valorised for 2026 (Pravilnik o valorizaciji zneskov
za odmero davkov po zakonu o davkih občanov za leto 2026), buildings: 0.10 % to 10,879.18; 10.88 + 0.20 % to
60,439.88; 110.00 + 0.30 % to 120,879.73; 291.32 + 0.45 % to 181,319.65; 563.30 + 0.65 % to 241,759.50;
956.16 + 0.85 % to 311,697.04; 1,550.63 + 1.00 % above.
The value is the asset's `assessed` figure (the points valuation of the municipality), never the market value.
A `home` is the owner's permanent residence: its base is cut in the proportion of 160 m2 to its `areaM2`, so a home
of up to 160 m2 owes nothing; a larger home, or one without `areaM2`, needs `assessed` and `areaM2`, else nothing
is booked and the line is listed. Other dwellings (`realEstate`) are taxed on the whole assessed value.
Not applied: the scale for holiday premises (0.20 % to 1.50 %), the ten-year exemption of the first owner of a new
dwelling (art. 20), the 10 % reduction for each family member beyond three (art. 21). -/
def siAssetJson (g : CanonGlobal) (i : Nat) : Lean.Json := (TaxKernel.K.«assets».arr g.raw).toList.getD i Lean.Json.null

/-- Tax in euros on a value in euros, scale for buildings, 2026. -/
def siPremozenje (value : Int) : Int :=
  let v := 100 * value
  let sl (lo hi : Int) : Int := max 0 (min v hi - lo)
  divR .halfUp (10 * sl 0 1087918 + 20 * sl 1087918 6043988 + 30 * sl 6043988 12087973 + 45 * sl 12087973 18131965
    + 65 * sl 18131965 24175950 + 85 * sl 24175950 31169704 + 100 * max 0 (v - 31169704)) 1000000

/-- The taxable base of an asset in euros; `none`: not computable from the facts given. -/
def siPremozenjeBase (a : Asset) (area : Int) : Option Int :=
  if a.kind == .home then
    if 0 < area && area ≤ 160 then some 0
    else if a.assessed < 0 || area ≤ 0 then none
    else some (divR .down (a.assessed * (area - 160)) area)
  else if a.assessed < 0 then none else some a.assessed

def davekOdPremozenja26 : Family :=
  { name := "4100 Davek od premoženja (stavbe)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.assets.zipIdx.filterMap fun (a, i) =>
        if !(a.kind == .home || a.kind == .realEstate) then none else
        match siPremozenjeBase a (TaxKernel.K.«areaM2».int (siAssetJson g i)) with
        | none => none
        | some b =>
          let tax := siPremozenje b
          if tax ≤ 0 then none else
          some (flatCharge .propertyRecurrent "Davek od premoženja (stavbe)" tax (event := s!"asset {i + 1}") (base := b)
            (statute := "ZDO arts. 14-17 (156-159), 2026 valorised scale 0.10 % to 1.00 %; the owner's residence less the value of 160 m2")) }

def davekOdPremozenjaNotes26 (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  if (g.assets.zipIdx.any fun (a, i) => (a.kind == .home || a.kind == .realEstate)
      && (siPremozenjeBase a (TaxKernel.K.«areaM2».int (siAssetJson g i))).isNone) then
    ["4100 Davek od premoženja: a building without its assessed value (and, for the home, areaM2) is not computed"] else []

/-- Nadomestilo za uporabo stavbnega zemljišča (NUSZ). Zakon o stavbnih zemljiščih (ZSZ-84, consolidated text of
the Financial Administration, fu.gov.si, read 2 Dec 2026) art. 61: «Nadomestilo za uporabo stavbnega zemljišča
določi občinska skupščina»; art. 62: it is paid by «neposredni uporabnik zemljišča oziroma stavbe ali dela stavbe
(imetnik pravice razpolaganja oziroma lastnik, najemnik stanovanja ...)»; art. 60: on the net floor area of the
dwelling. Each municipality fixes points and a point value; the decision of Ljubljana for 2026 was not readable,
so the yearly amount per square metre is an input without a default: `localRates.nusz` (euros per m2 a year =
points x yearly point value; on the line, in the household or on the asset) applied to the asset's `areaM2`.
Without either nothing is booked and the line is listed. The five-year exemption of art. 59 is not applied. -/
def nusz : LocalTax :=
  { key := "nusz", name := "Nadomestilo za uporabo stavbnega zemljišča", base := .area [.home, .realEstate],
    unit := .perUnit,
    statute := "ZSZ-84 arts. 58-62: charge per m2 of net floor area, points and point value fixed by the municipality" }

def nusz26 : Family := nusz.family

def siPropertyNotes26 (g : CanonGlobal) : List String := davekOdPremozenjaNotes26 g ++ nusz.unknown g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard siPremozenje 300000 == 1451
#guard siPremozenje 60440 == 110
#guard siPremozenjeBase { kind := .home, value := 300000, assessed := 80000 } 200 == some 16000
#guard siPremozenjeBase { kind := .home, value := 300000 } 100 == some 0

def model : GlobalModel :=
  { SiGlobal.model.forYear plan with
    families := (SiGlobal.model.forYear plan).families ++ [davekOdPremozenja26, nusz26],
    unsupported := fun args g => (SiGlobal.model.forYear plan).unsupported args g ++ siPropertyNotes26 g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (SiGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["1100 Dohodnina od dobička iz kapitala"].all fun n => (SiGlobal.model.families.filter (·.name == n)).length == 1
-- provenance: property (L057 reviewer D13: on every contribution def and static contribution list of the model, picking a contribution by its typed id (`isContrib`) selects exactly the contributions its name did)
#guard [SiGlobal.Social.c0, SiGlobal.Social.c1, SiGlobal.Social.c2, SiGlobal.Social.c3, SiGlobal.Social.c4, SiGlobal.Social.c5, SiGlobal.Y2026.Social.c5_26, SiTax26.employeeSSC].all fun c => (c.name == SiGlobal.Social.c0.name) == c.isContrib SiGlobal.Social.c0
#guard (SiGlobal.HistoricalEmployer.contribs.map (·.1)).all fun c => (c.name == SiGlobal.Social.c0.name) == c.isContrib SiGlobal.Social.c0
#guard (SiGlobal.Social.contribs.map (·.1)).all fun c => (c.name == SiGlobal.Social.c0.name) == c.isContrib SiGlobal.Social.c0
#guard (SiGlobal.Y2026.Social.contribs26.map (·.1)).all fun c => (c.name == SiGlobal.Social.c0.name) == c.isContrib SiGlobal.Social.c0
#guard SiGlobal.Social.c0.id.isSome
#guard [SiGlobal.Social.c0, SiGlobal.Social.c1, SiGlobal.Social.c2, SiGlobal.Social.c3, SiGlobal.Social.c4, SiGlobal.Social.c5, SiGlobal.Y2026.Social.c5_26, SiTax26.employeeSSC].all fun c => (c.name == SiGlobal.Social.c5.name) == c.isContrib SiGlobal.Social.c5
#guard (SiGlobal.HistoricalEmployer.contribs.map (·.1)).all fun c => (c.name == SiGlobal.Social.c5.name) == c.isContrib SiGlobal.Social.c5
#guard (SiGlobal.Social.contribs.map (·.1)).all fun c => (c.name == SiGlobal.Social.c5.name) == c.isContrib SiGlobal.Social.c5
#guard (SiGlobal.Y2026.Social.contribs26.map (·.1)).all fun c => (c.name == SiGlobal.Social.c5.name) == c.isContrib SiGlobal.Social.c5
#guard SiGlobal.Social.c5.id.isSome
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard SiGlobal.model.families.all fun f => (f.name == "1100 Dohodnina od dobička iz kapitala") == (f.id == some SiGlobal.FamilyIds.fam1100DohodninaOdDobickaIzKapitala)
#guard model.families.all fun f => (f.name == "1100 Dohodnina od dobička iz kapitala") == (f.id == some SiGlobal.FamilyIds.fam1100DohodninaOdDobickaIzKapitala)
end SiGlobal.Y2026

namespace SiGlobal
open TaxKernel TaxKernel.Global

/-- Slovenia with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end SiGlobal
