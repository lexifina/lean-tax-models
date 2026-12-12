import AlGlobal.Model
import TaxKernel.Global2

namespace AlGlobal.Y2026.Excise
open TaxKernel TaxKernel.Global
/-! Key 2026 (builder 5, research c2025/al.json entry 2): cigarettes 7 750 lekë per 1 000 on 1 January 2026 (Shtojca 1
calendar, versions 5-7 identical, A). Non-tobacco amounts: the biennial indexation of 2026 (neni 18 p. 3) and the 80 %
fuel rule of neni 109 p. 10-11 (akt normativ 1/2026, 4/2026: periods set by Board decisions) not read: not charged, C.
Builder B8 (reviewer R7 row al 2): petrol and gasoil at the full 2026 level 39,376 lekë/l (implied by the 80 % level
31,50098 of neni 109); the 80 % level depends on the Board's retail price cap (not an input): listed, not applied. -/
def ak26 : List ExciseRule :=
  [{ good := .cigarettes, name := "Akciza (cigare)", perUnitNum := 775, perUnitDen := 100, validFrom := "2026-01-01",
     statute := "Ligji 61/2012 për akcizat, Shtojca 1 T200: 7750 lekë/1000 fije më 1 janar 2026 (qbz.gov.al versions 6-7)" },
   { good := .petrol, name := "Akciza (benzinë)", perUnitNum := 39376, perUnitDen := 1000, validFrom := "2026-01-01",
     statute := "Ligji 61/2012 neni 18 p. 3 (biennial indexation) and neni 109 p. 10-11 (version 6 of 3.4.2026, version 7 of 25.9.2026): the 80 % level 31,50098 lekë/l implies a full 2026 level of 39,376 lekë/l (38,8 x 1,014851; indexation instruction not read; reviewer R7, B): benzinë pa plumb 39,376 lekë/litri (full level; the 80 % level is not applied)" },
   { good := .diesel, name := "Akciza (gazoil)", perUnitNum := 39376, perUnitDen := 1000, validFrom := "2026-01-01",
     statute := "Ligji 61/2012 neni 18 p. 3 (biennial indexation) and neni 109 p. 10-11 (version 6 of 3.4.2026, version 7 of 25.9.2026): the 80 % level 31,50098 lekë/l implies a full 2026 level of 39,376 lekë/l (38,8 x 1,014851; indexation instruction not read; reviewer R7, B): gazoil 39,376 lekë/litri (full level; the 80 % level is not applied)" }]
def akNotes26 (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .beer || s.good == .spirits) then ["5121 akciza 2026 on beer and spirits: the 2026 indexed amounts (neni 18 p. 3) not read: carried forward, 2026 unverified"] else [])
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel) then ["5121 akciza 2026 on petrol and gasoil: full level 39,376 lekë/l charged; neni 109 p. 10-11 (from 3.4.2026) lowers it to 80 % (31,50098 lekë/l) while the Board's retail price cap exceeds 200 (petrol) / 220 (gasoil) lekë/l: the cap is not an input and the decisions were not read (an upper bound)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ak26.filter (·.good == .cigarettes)).map (fun e => e.dutyOn { good := .cigarettes, amount := 100000, quantity := 1000000 } {}) == [7750]
-- 100 l petrol / gasoil: 3 937 in 2026 (39,376 x 100 = 3 937,6), 3 880 in 2025
#guard (ak26.filter fun e => e.good == Good.petrol || e.good == Good.diesel).map (fun e => e.dutyOn { good := e.good, amount := 20000, quantity := 100000 } {}) == [3937, 3937]
#guard (AlGlobal.Consumption.ak25.filter fun e => e.good == Good.petrol || e.good == Good.diesel).map (fun e => e.dutyOn { good := e.good, amount := 20000, quantity := 100000 } {}) == [3880, 3880]
#guard (akNotes26 { id := "h", household := { id := "h" }, consumption := [{ good := .petrol, amount := 1000 }] }).length == 1
-- the year boundary: the same 1 000 sticks under the 2025 rule
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (AlGlobal.Consumption.ak25.filter (·.good == .cigarettes)).map (fun e => e.dutyOn { good := .cigarettes, amount := 100000, quantity := 1000000 } {}) == [7500]
end AlGlobal.Y2026.Excise

/-!
# AL: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: y2026/research/al.json. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/al_cfg.json`.

| 2025 family | 2026 |
|---|---|
| TVSH, CIT, withholding on services | unchanged (B/A) | same |
| PIT | unchanged (B: scale A, contributions not re-read) | |
| others | unknown | |
-/

namespace AlGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((AlGlobal.model.families.filter fun f => ["5111 Tatimi mbi vlerën e shtuar", "1200 Tatimi mbi fitimin", "1200 Withholding tax (services) (pass 8)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Tatimi mbi ndërtesat", "Tatimi mbi trashëgiminë dhe dhuratat"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Tatimi mbi vlerën e shtuar" => .replace ((AlGlobal.model.families.filter (·.name == "5111 Tatimi mbi vlerën e shtuar")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Tatimi mbi ndërtesat", "Tatimi mbi trashëgiminë dhe dhuratat"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "withholding tax on payments abroad" then "; 2026: Ligji 29/2023 neni 58-59 (8 % dividends, 15 % other) unchanged (albania-law per-provision history, errata reviewer L2 al 4, A)" else "") ++ "; 2026: TVSH rates unchanged for 2026: Ligji 80/2025 (albania-law 2026-01-30) amends VAT law 92/2014 neni 148-150 only (special scheme), no rate (research al.json, reviewer C2, B)" } })
  | "1200 Tatimi mbi fitimin" => .replace ((AlGlobal.model.families.filter (·.name == "1200 Tatimi mbi fitimin")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Tatimi mbi ndërtesat", "Tatimi mbi trashëgiminë dhe dhuratat"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "withholding tax on payments abroad" then "; 2026: Ligji 29/2023 neni 58-59 (8 % dividends, 15 % other) unchanged (albania-law per-provision history, errata reviewer L2 al 4, A)" else "") ++ "; 2026: Tatimi mbi fitimin unchanged for 2026: diff of Ligji 29/2023 2025-03-13 -> 2026-01-30 (Ligji 81/2025, the only version since) changes neni 3, 4, 8, 11-13, 15, 16, 40, 50 and Shtojca 1, no rate article (research al.json, reviewer C2)" } })
  | "1200 Withholding tax (services) (pass 8)" => .replace ((AlGlobal.model.families.filter (·.name == "1200 Withholding tax (services) (pass 8)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Tatimi mbi ndërtesat", "Tatimi mbi trashëgiminë dhe dhuratat"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "withholding tax on payments abroad" then "; 2026: Ligji 29/2023 neni 58-59 (8 % dividends, 15 % other) unchanged (albania-law per-provision history, errata reviewer L2 al 4, A)" else "") ++ "; 2026: Withholding on services unchanged for 2026: the albania-law diff of Ligji 29/2023 2025-03-13 -> 2026-01-30 (Ligji 81/2025) changes no rate article (research al.json entry 3, reviewer C2); this entry itself not researched (B)" } })
  | "4100 Tatimi mbi ndërtesat" =>
    .same "Ligji 9632 (local taxes) amended in 2025-26 only by Ligji 82/2025, neni 27 (albania-law; errata reviewer L2 al 9, A)"
  | "4300 Tatimi mbi trashëgiminë dhe dhuratat" =>
    .same "Ligji 29/2023 neni 60 (9) 15 % unchanged (albania-law per-provision history; errata reviewer L2 al 12, A)"
  | "5121 Akciza" => .replace [AlGlobal.Consumption.akF (AlGlobal.Y2026.Excise.ak26 ++ (AlGlobal.Consumption.ak25.filter (fun r => r.good == .beer || r.good == .wine || r.good == .spirits)).map fun r => { r with validFrom := "2026-01-01", validTo := "", statute := r.statute ++ "; carried forward, 2026 unverified" })]
  | "2200 employer contributions (gap pass)" => .same "Udhëzimi 23/2014 pika 10 (punëdhënësi 15 % + 1,7 %): the same blob e13d4ac06 in the QBZ versions of 2024-12-30, 2025-05-02 and 2026-07-21 (Udhëzimi 16/2026 changes pika 11 only); Ligji 7703 last version 2023-07-21 (albania-law; reviewer R3 al 10, A); the 2026 minimum and maximum bases (VKM) not read, not applied as in 2025 (builder B3)"
  | "1100 Gains of individuals on shares and property (reviewer G1)" => .same "PwC Albania 22.7.2026 (after Ligji 81/2025 amending Ligji 29/2023, in force 30.1.2026): 15 % on gains on shares and real estate, unchanged (reviewer R19, B; reviewer G1)"
  | "2300 self-employed contributions (minimum)" => .same "VKM Nr. 77/2015 Kreu III pika 6-7; the rule reads the event year: minimum wage 50,000 lekë from 1 January 2026 (Tax Administration notice 14.1.2026)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Tatimi mbi te ardhurat (Ligji 29/2023) scale unchanged for 2026: diff 2025-03-13 -> 2026-01-30 (Ligji 81/2025) changes no rate article (research al.json, A); employee social and health contributions (Ligji 7703/1993) not re-read, kept at 2025 values (B)",
    families := familyYear,
    absent := [{ oecd := .transactions, why := "PwC corporate other taxes 22.7.2026: \"There are no stamp duties on the sale contract of land or other properties\"; notary tax ALL 1,000 on immovable-property sale contracts, ALL 700 on movable (fees). (builder B15)" }] ++ [{ oecd := .wealth, why := "4200: not levied in 2025 and 2026: NEEDS25 (reviewer R22): Not levied in 2025 and 2026: Deloitte Albania Highlights 2025 (updated February 2025) and 2026 (updated January 2026), Other taxes, same wording. (reviewer F1)" }],
    notes := ["AL 2026: kernel 2.10.0 dated model; family statuses in AlGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => AlGlobal.Consumption.akNotes g ++ AlGlobal.Y2026.Excise.akNotes26 g ++ droppedNotes args g ++ AlGlobal.Property.unsupported args g ++ AlGlobal.Wealth.unsupported args g ++ AlGlobal.Capital.unsupported args g }

def model : GlobalModel := AlGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard AlGlobal.model.families.all (fun f => !plan.isUnknown f)
#guard model.year == "2026"

end AlGlobal.Y2026

namespace AlGlobal
open TaxKernel TaxKernel.Global

/-- AL with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end AlGlobal
