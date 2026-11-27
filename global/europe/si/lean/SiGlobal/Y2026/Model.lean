import SiGlobal.Model
import TaxKernel.Global2
import SiGlobal.Y2026.PitLine
import SiGlobal.Y2026.Social

namespace SiGlobal.Y2026.Excise
open TaxKernel TaxKernel.Global SiGlobal.Consumption
/-! Key 2026 (research entry 3): energy decrees of 2026 per the FURS overview (last change
22. 9. 2026): Ur. l. RS 38/26 (10. 3.), 108/26 (24. 3.), and the references the sheet prints as 599/26 (12. 5.), 953/26
(16. 6.), 1458/26 (20. 9.), 1464/26 (22. 9.); alcohol and cigarettes unchanged since 1. 6. 2025 (ALK/TOB sheets).
Natural gas as motor fuel 8,54 EUR/MWh from 1. 1. 2026 (0 in 2025) not modelled (no canonical motor gas). -/
def petrolWin26 : List (String × String × String × Int) :=
  [("", "2026-03-10", "Ur. l. RS 106/25", 49934), ("2026-03-10", "2026-05-12", "Ur. l. RS 38/26", 47457),
   ("2026-05-12", "2026-06-16", "ref. 599/26", 42625), ("2026-06-16", "", "ref. 953/26", 41759)]
def dieselWin26 : List (String × String × String × Int) :=
  [("", "2026-03-10", "Ur. l. RS 106/25", 43869), ("2026-03-10", "2026-03-24", "Ur. l. RS 38/26", 36277), ("2026-03-24", "", "Ur. l. RS 108/26", 33000)]
def heatWin26 : List (String × String × String × Int) :=
  [("", "2026-03-10", "Ur. l. RS 106/25", 17700), ("2026-03-10", "2026-03-24", "Ur. l. RS 38/26", 11180), ("2026-03-24", "2026-09-20", "Ur. l. RS 108/26", 7875),
   ("2026-09-20", "2026-09-22", "ref. 1458/26", 4200), ("2026-09-22", "", "ref. 1464/26", 2100)]
def si26 : List ExciseRule :=
  siRules petrolWin26 dieselWin26 heatWin26 [("", "", "Ur. l. RS 35/25, unchanged in 2026", 1295, 14124)]
    [("", "", "Ur. l. RS 34/25, unchanged in 2026", 970900, 2160, 150)]
-- guards: each 2026 window (100 000 l); alcohol and cigarettes as from 1. 6. 2025
#guard (siFuel .petrol "p" "" petrolWin26).map (fun e => e.dutyOn { good := .petrol, amount := 170000, quantity := 100000000 } {}) == [49934, 47457, 42625, 41759]
#guard (siFuel .diesel "d" "" dieselWin26).map (fun e => e.dutyOn { good := .diesel, amount := 160000, quantity := 100000000 } {}) == [43869, 36277, 33000]
#guard (siFuel .heatingOil "h" "" heatWin26).map (fun e => e.dutyOn { good := .heatingOil, amount := 120000, quantity := 100000000 } {}) == [17700, 11180, 7875, 4200, 2100]
#guard ((si26.filter (·.good == .cigarettes)).map fun e => e.dutyOn { good := .cigarettes, amount := 250, quantity := 1000000 } {}) == [151]
#guard ((si26.filter (·.good == .spirits)).map fun e => e.dutyOn { good := .spirits, amount := 5000, quantity := 250000, abvBp := 4000 } {}) == [1412]
end SiGlobal.Y2026.Excise

/-!
# Slovenia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT | changed (FURS Lestvica 2026, A; OZP, child benefit from 1.3.2026 C) | Y2026/PitLine.lean, Y2026/Pit/ |
| DDV, wine excise | unchanged | filter |
| excises (fuel, beer, spirits, cigarettes) | changed: 2026 fuel decrees (c2025 si 3) | Excise above, 5111 .replace |
| employer SSC | unchanged, LTC C | filter |
| CIT | unchanged | |
| capital gains, WHT x2 | unchanged (errata L2 si 0, 5, 6) | filter / same |
| employer LTC | changed: 1,00 % of 2026 pay (A; si 16) | Y2026/Social.lean |
| others | unknown | |
-/

namespace SiGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((SiGlobal.model.families.filter fun f => ["5111 Davek na dodano vrednost", "2200/3000 employer contributions"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ([] : List String).any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Davek od dohodkov pravnih oseb" =>
    .same "ZORZFS 64. člen (1): 22 % 'za leta 2024, 2025, 2026, 2027 in 2028' (as read for 2025) and TEDB CIT situation 2026: 22 % unchanged"
  | "5111 Davek na dodano vrednost" => .replace [{ (SiGlobal.Consumption.vatExFamily []) with
      run := fun a g p => ((SiGlobal.Consumption.vatExFamily []).run a g p).map (fun ch => { ch with statute := ch.statute ++ "; 2026: VAT 22 / 9,5 / 5 % unchanged (TEDB VAT 2026); wine excise 0 EUR: TEDB SI 4150 alcohol section 1. 7. 2026 identical to 1. 7. 2025" })
        ++ exciseRuleCharges SiGlobal.Y2026.Excise.si26 g }]
  | "2200/3000 employer contributions" => .replace SiGlobal.Y2026.Social.families
  | "1100 Dohodnina od dobička iz kapitala" => .replace ((SiGlobal.model.families.filter (·.name == "1100 Dohodnina od dobička iz kapitala")).map fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with event := (if ch.event == "disposals 2025" then "disposals 2026" else ch.event), statute := ch.statute ++ "; 2026: ZDoh-2 132. člen (25/20/15/0 % by holding period) unchanged (slovenia-law NPB version from 5.6.2025)" } })
  | "1200 withholding on payments abroad (6)" =>
    .same "ZDDPO-2 70. člen 15 % unchanged (slovenia-law NPB version from 21.11.2025)"
  | "1200 Davčni odtegljaj (storitve) (8)" =>
    .same "ZDDPO-2 70. člen 15 % unchanged (slovenia-law NPB version from 21.11.2025)"
  | "5200 Letna dajatev za uporabo vozil v cestnem prometu" => .same "Uredba o letni dajatvi za uporabo vozil v cestnem prometu: PIS register URED7631 read 2026-11-22, citation Uradni list RS 23/18 in 52/24, Veljaven predpis, consolidation NPB 1 in use from 1.1.2025, no later amending decree; ZDajMV 6.-8. člen at slovenia-law zakon/2017/zako6437 (research entry 7)"
  | "4400 Davek na promet nepremičnin" =>
    .same "real estate transfer tax 2 % unless VAT is charged (PwC corporate other taxes 15.7.2026) = 2025 model."
  | "4300 Davek na dediščine in darila (F2)" => .same "Davek na dediscine in darila (ZDDD), FURS official guidance (56th edition, November 2024), the edition the FURS area page (refreshed 16.12.2025) still serves on 23.11.2026, so it states the law for 2025 and 2026: the recipient pays on the value received net of debts, costs and charges; first-order heirs and donees (spouse, children; also children-in-law and stepchildren) are exempt (ZDDD art. 9); for movables the base is reduced by EUR 5,000 and gifts of movables below EUR 5,000 are not taxed; marginal rates by band (art. 8): second order (parents, brothers and sisters and their descendants) 5 % to EUR 10,000, 6 % to 50,000, 7 % to 100,000, 8 % to 200,000, 10 % to 300,000, 12 % to 400,000, 14 % above; third order (grandparents) 8, 9, 10, 11, 13, 15, 17 %; all others 12, 16, 20, 25, 30, 35, 39 % (the table gives the cumulative amounts, e.g. EUR 500 + 6 % above 10,000). FURS example: EUR 28,333.33 inherited by a second-order heir: 500 + 6 % of 18,333.33 = EUR 1,600."
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "FURS Obvestilo o lestvici za odmero dohodnine in olajšave za leto 2026 (15. 12. 2025; Pravilnik Ur. l. RS 104/25): brackets 9 721,43 / 28 592,44 / 57 184,88 / 82 346,23, general/child/dependant/70+/young allowances (A); employee 22,10 % + LTC 1 % all year (ZDOsk-1); 1.x copy SiGlobal/Y2026/Pit; child benefit: official2026 March tables, January-February2025 tables; reference-income and application history remain incomplete. OZP from 1.3.2026 (Ur. l. RS 16/2026), 2026 minimum wage (1.481,88 EUR), s.p. 40,20 % rate & 2026 PP bases/lump sums, and ZPZR (Ur. l. RS 91/25, 32/26) čl. 6-7 flat-rate s.p. schedule read (ownsi)",
    families := familyYear,
    absent := [{ oecd := .other, why := "TEDB lists the same other direct and other indirect taxes on 2026-07-01 as on 2025-07-01 (taxIds 812, 6880, 536, 537, 543, 545, 714, 811, 813, 814, 3741; none added or removed), so the 2025 headin ..." }],
    notes := ["Slovenia 2026: kernel 2.10.0 dated model; family statuses in SiGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => SiGlobal.F2Gifts17.notes26 g ++ SiGlobal.Consumption.unsupported args g ++ droppedNotes args g ++ SiGlobal.Y2026.Social.unsupported args g ++ SiGlobal.Capital.unsupported args g ++ SiGlobal.Other.dvNotes [] g }

def model : GlobalModel := SiGlobal.model.forYear plan

#guard (SiGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end SiGlobal.Y2026

namespace SiGlobal
open TaxKernel TaxKernel.Global

/-- Slovenia with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end SiGlobal
