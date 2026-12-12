import LtGlobal.Model
import TaxKernel.Global2
import TaxKernel.Global2.MultiYear
import LtGlobal.Y2026.PitLine
import LtGlobal.Y2026.Consumption
import LtGlobal.Y2026.Corporate
import LtGlobal.Y2026.Capital

/-!
# Lithuania: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/lt.json`. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/lt_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | changed (three rates, B) | Y2026/PitLine.lean |
| PVM | changed 1.1.2026 (12 % hotels/transport, books 5 %; B) | Y2026/Consumption.lean |
| excise | changed (TEDB 1.7.2026, B) | Y2026/Consumption.lean |
| CIT | 17 % (A/B) | Y2026/Corporate.lean |
| 1100 gains | changed 1.1.2026 (15/20/25/32 % on gains, lower bound; builder 5, B) | Y2026/Capital.lean |
| others | unknown | |
-/

namespace LtGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Pridėtinės vertės mokestis" => .replace LtGlobal.Y2026.Consumption.families
  | "1200 Pelno mokestis" => .replace LtGlobal.Y2026.Corporate.families
  | "1200 withholding on payments abroad (pass 6)" =>
    .replace (LtGlobal.Y2026.Corporate.whtFamilies.take 1)
  | "1200 Pelno mokestis prie šaltinio (paslaugos) (pass 8)" =>
    .replace (LtGlobal.Y2026.Corporate.whtFamilies.drop 1)
  | "2200/3000 employer contributions" =>
    .replace LtGlobal.Social.families2026
  | "1100 GPM nuo turto pardavimo pajamų" => .replace LtGlobal.Y2026.Capital.families
  | "4300 Paveldimo turto mokestis" =>
    .same "Inheritance tax 5 % up to EUR 150 000 of taxable value, 10 % above; spouse, children, parents, grandparents, grandchildren, siblings exempt; EUR 3 000 untaxed; no gift tax (PwC 1.10.2026) = the 2025 model. (Reviewer R15; builder B13, B)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "GPMĮ 6, 18², 20 str. from 2026-01-01 (XV-343 / XV-680 / XV-681; VMI 2026 guides, A): 20 / 25 / 32 % at 36 and 60 VDU (83 237,40 / 138 729 EUR, VDU 2 312,15 EUR), non-employment ≤ 12 VDU at 15 %, IA credit to 42 500 EUR, NPD 747, MMA 1 153 EUR; child benefits at 2026 BSI 74 EUR / VRP 233 EUR (EC 2026, A)", 
    families := familyYear,
    absent := [{ oecd := .other, why := "TEDB 2026-07-01 lists the same other direct and other indirect taxes as on 2025-07-01 (taxIds 379, 387, 663, 867, 1521, 1581, 5740, 384, 385, 661, 5519; none added), none of them heading 6000: sti ... (builder B13)" }, { oecd := .transactions, why := "No real-estate transfer tax or stamp duty; only state and notary fees (PwC corporate other taxes 1.10.2026: \"There are no stamp duties applied in Lithuania\"). (builder B13)" }, { oecd := .wealth, why := "\"There are no net wealth/worth taxes in Lithuania\" (PwC individual other taxes 1.10.2026). (builder B13)" }],
    notes := ["Lithuania 2026: kernel 2.10.0 dated model; family statuses in LtGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => LtGlobal.Consumption.unsupported args g ++ LtGlobal.Corporate.unsupported args g ++ LtGlobal.Social.unsupported args g ++ LtGlobal.Y2026.Capital.unsupported args g }

/-- Nekilnojamojo turto mokestis of natural persons (3 Dec 2026). Nekilnojamojo turto mokesčio įstatymas Nr. X-233,
consolidated edition in force from 1 May 2026 (Register of Legal Acts, open-data copy, read 3 Dec 2026), as amended
by the law Nr. XV-344 of 26 June 2025 for the tax periods of 2026 and later. Art. 3 (1): «Mokestį moka
nekilnojamojo turto savininkai»; art. 8 (1): the taxable value is the average market value of the latest mass
valuation. Main home (art. 2 (8), the dwelling where the owner has declared residence): art. 6 (4): the municipal
council fixes a tax-free amount «ne mažesnį (ne mažesnius) negu 450 000 eurų»; art. 6 (5): and a rate «nuo 0,1 iki
1 procento» on the part above it; law XV-344 art. 2 (5): where the council fixed none by 1 December 2025, «2026
metais jos teritorijoje pagrindiniam gyvenamajam būstui galioja 0,1 procento mokesčio tarifas pagrindinio
gyvenamojo būsto mokestinės vertės daliai, viršijančiai 450 000 eurų». Vilnius adopted no such decision (its
decision Nr. 1-1551 of 19 November 2025 fixes other rates), so 0.1 % above 450,000 applies there in 2026 and is
this model's rule for a `home`. Other dwellings, garden houses and garages of natural persons (art. 6 (6)), on
their total taxable value: «neviršijančiai 50 000 eurų, taikomas 0 procentų»; 0,2 % to 200 000; 0,4 % to 400 000;
0,6 % to 600 000; 0,8 % to 1 000 000; 1 % above: applied to the `realEstate` assets of the line together.
The base is the asset's `assessed` value (the mass valuation), else its market value. Not applied: a municipality
that fixed a higher tax-free amount or rate for the main home; the reliefs of art. 7. -/
def ltNtmOther (v : Int) : Int :=
  let sl (lo hi : Int) : Int := max 0 (min v hi - lo)
  divR .down (2 * sl 50000 200000 + 4 * sl 200000 400000 + 6 * sl 400000 600000 + 8 * sl 600000 1000000 + 10 * max 0 (v - 1000000)) 1000

def nekilnojamojoTurtoMokestis26 : Family :=
  { name := "4100 Nekilnojamojo turto mokestis (fiziniai asmenys)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let homes := g.assets.zipIdx.filterMap fun (a, i) =>
        if a.kind != .home then none else
        let due := divR .down (max 0 (a.statutoryValue - 450000)) 1000
        if due ≤ 0 then none else
        some (flatCharge .propertyRecurrent "Nekilnojamojo turto mokestis, pagrindinis gyvenamasis būstas" due (event := s!"asset {i + 1}") (level := .local)
          (base := a.statutoryValue)
          (statute := "Nekilnojamojo turto mokesčio įstatymas art. 6 (4)-(5); law XV-344 art. 2 (5): 0.1 % of the main home's taxable value above 450,000 euros in 2026"))
      let other := ((g.assets.filter fun a => a.kind == .realEstate).map (·.statutoryValue)).foldl (· + ·) 0
      let dueO := ltNtmOther other
      homes ++ (if dueO ≤ 0 then [] else
        [flatCharge .propertyRecurrent "Nekilnojamojo turto mokestis, kitas gyvenamasis turtas" dueO (event := "year") (level := .local) (base := other)
          (statute := "Nekilnojamojo turto mokesčio įstatymas art. 6 (6): 0 % to 50,000 euros of total taxable value, then 0.2 / 0.4 / 0.6 / 0.8 / 1 % by slice")]) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ltNtmOther 300000 == 700
#guard ltNtmOther 50000 == 0

def model : GlobalModel :=
  { LtGlobal.model.forYear plan with
    families := (LtGlobal.model.forYear plan).families ++ [nekilnojamojoTurtoMokestis26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (LtGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end LtGlobal.Y2026

namespace LtGlobal
open TaxKernel TaxKernel.Global

/-- Lithuania with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end LtGlobal
