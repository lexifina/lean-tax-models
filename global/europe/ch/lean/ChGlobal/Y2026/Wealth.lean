import ChGlobal.Wealth
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# CH 2026: Vermögenssteuer and Kapitalsteuer, Kanton and Stadt Zürich (4200) (builder 2, y2026 S3)

Sources: research `y2026/research/ch.json` entry 20 and RESEARCH_ERRATA 2026-11-22 ch (A): StG ZH § 47 tariff indexed
by the VO über den Ausgleich der kalten Progression ab 1.1.2026 (Finanzdirektion ZH 30.6.2025, OS 80 273, zhlex
631.1): Grundtarif 0 ‰ on the first Fr. 81 000, 1/2 ‰ the next 241 000, 1 ‰ 404 000, 1 1/2 ‰ 645 000, 2 ‰ 968 000,
2 1/2 ‰ 965 000, 3 ‰ over 3 304 000; Verheiratetentarif 161 000 / 242 000 / 402 000 / 646 000 / 967 000 / 967 000,
3 ‰ over 3 385 000. Steuerfuss Kanton 95 % (2025: 98 %; zh.ch press release 2026-06, A), Stadt Zürich 119 % (B,
not re-read). Kapitalsteuer: StG ZH § 82 (0,75 ‰) not re-read (B). Rounding and the net-wealth rules as the 2025 family.
-/

namespace ChGlobal.Y2026.Wealth
open TaxKernel TaxKernel.Global ChGlobal.Wealth

def vermGrund26 : WealthTax := { vermGrund with sched := Schedule.ofList [(0, 0), (81000, 5), (322000, 10), (726000, 15), (1371000, 20), (2339000, 25), (3304000, 30)] }

-- provenance: property (well-formedness of the parameter record)
theorem vermGrund26_valid : TaxKernel.Global.WealthTax.wf vermGrund26 = true := by decide
def vermVerh26 : WealthTax := { vermGrund with sched := Schedule.ofList [(0, 0), (161000, 5), (403000, 10), (805000, 15), (1451000, 20), (2418000, 25), (3385000, 30)] }

-- provenance: property (well-formedness of the parameter record)
theorem vermVerh26_valid : TaxKernel.Global.WealthTax.wf vermVerh26 = true := by decide
def vermTarif26 (married : Bool) : WealthTax := if married then vermVerh26 else vermGrund26
/-- Current StGZH47(1)/(2), independently fetched26Nov2026; ESTV2026 simple-tax
responses verify CHF1000 base truncation, full tariff fraction through95/119% and
final wholeCHF half-up: taxable500000 gives284cantonal/355City;82999gives0/1.
§47(2)/(2bis) child tariff: declared qualifying household child/custody; shared-custody
eligibility requires wealthChildTariff. Source URLs/hashes in audit/PARITY_FIXES/LAW2026.jsonl. -/
def vermBase26 (married : Bool) (as : List Asset) : Int :=
  toMultiple .down 1000 ((vermTarif26 married).base as)
def vermSteuer26 (married : Bool) (pct : Int) (as : List Asset) : Int :=
  divR .halfUp (pct * (vermTarif26 married).sched.ticks (vermBase26 married as)) (100 * BP)

def st26 : String := "StG ZH § 47 (1)/(2) as indexed by the VO über den Ausgleich der kalten Progression ab 1.1.2026 (OS 80 273)"

def wealthCharges26 (g : CanonGlobal) : List Charge :=
  if g.entity == .company then
    [charge .wealth "Kapitalsteuer Zürich (Staat)" g.company.equity id (fun e => kapitalsteuer e 95) (level := .state) (statute := "StG ZH § 82 (1) (0,75 ‰); Steuerfuss Kanton 95 % (2026)"),
     charge .wealth "Kapitalsteuer Stadt Zürich (Gemeinde)" g.company.equity id (fun e => kapitalsteuer e 119) (level := .local) (statute := "StG ZH § 82 (1) (0,75 ‰); Steuerfuss Stadt Zürich 119 % (2026)")]
  else if ChGlobal.RegionalWealth.bsAssessedRequested g then ChGlobal.RegionalWealth.bsAssessedCharges g
  else if ChGlobal.RegionalWealth.bsZeroYieldEnabled g then ChGlobal.RegionalWealth.bsZeroYieldCharges g
  -- BS StG640.100 §50; GE LIPP Art.59/RCEPF Art.18, annual2026 ordinary tariff.
  -- TG StG§54/StV§48(1), read2025/2026; published2026Frauenfeld/Kreuzlingen units.
  else if (TaxKernel.K.«canton».str g.raw == "BS" || TaxKernel.K.«canton».str g.raw == "GE" ||
      TaxKernel.K.«canton».str g.raw == "TG") &&
    ChGlobal.RegionalWealth.enabled g then ChGlobal.RegionalWealth.charges g
  else if ChGlobal.RegionalWealth.szEnabled g then ChGlobal.RegionalWealth.szCharges g
  else if ChGlobal.RegionalWealth.vdOrdinaryEnabled g then ChGlobal.RegionalWealth.vdOrdinaryCharges g
  else if ChGlobal.RegionalWealth.owEnabled26 g then ChGlobal.RegionalWealth.owCharges26 g
  else if ChGlobal.RegionalWealth.beEnabled26 g then ChGlobal.RegionalWealth.beCharges26 g
  else if ChGlobal.RegionalWealth.luEnabled26 g then ChGlobal.RegionalWealth.luCharges26 g
  else if g.assets.isEmpty || !wealthZurichRequested g then [] else
    let m := wealthMarried25 g
    [charge .wealth "Vermögenssteuer Zürich (Staat)" ((vermTarif26 m).netWealth g.assets) (fun _ => vermBase26 m g.assets) (fun _ => vermSteuer26 m 95 g.assets)
       (event := "31 December 2026") (level := .state) (statute := st26 ++ "; Steuerfuss Kanton 95 % (2026)"),
     charge .wealth (zhMunicipalName g) ((vermTarif26 m).netWealth g.assets) (fun _ => vermBase26 m g.assets) (fun _ => vermSteuer26 m (zhMunicipalPct g) g.assets)
       (event := "31 December 2026") (level := .local) (statute := st26 ++ s!"; StG ZH §§2,187-188; municipal coefficient {zhMunicipalPct g}% (2026); BFS{TaxKernel.K.«municipality».str g.raw}; official Kanton Zürich STFUSS2026, no church tax")]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4200 Vermögenssteuer, Kapitalsteuer (Kanton, Stadt Zürich)", covers := [.wealth],
     run := fun args g prev => wealthCharges26 g }]

def unsupported (g : CanonGlobal) : List String :=
  ChGlobal.Wealth.wealthUncomputedNotes g (wealthCharges26 g) ++
  ChGlobal.Wealth.eschgUncomputedNotes g ++
  ChGlobal.Wealth.grAssessedNotes g ++
  ChGlobal.Wealth.beEstateSourceNotes g ++
  ChGlobal.Wealth.aiSgEstateSourceNotes g ++
  ChGlobal.Wealth.standingEstateSourceNotes g ++
  ChGlobal.Wealth.soGiftSourceNotes g ++
  -- The dated model drops shared unsupported notes; expose the unresolved GR source flag here.
  -- GR indexed StG, Stand1January2025, art114(1)(c): "von jeder anderen Zuwendung: Fr. 7700.–"
  -- Official annual PDF and hash: Y26D/sources/ch_gr_indexed_law2025.pdf.meta.json; no amount is changed.
  (if g.year == 2026 && ChGlobal.Wealth.statedGrEstate25 g && !ChGlobal.Wealth.grAssessedRequested g then
    ["4300 Graubünden inheritance and gift tax: the existing CHF7500 allowance is CARRIED FORWARD to the 2026 key; the applicable 2026 indexed amount is unverified. Official indexed 2025 StG art.114(1)(c) states CHF7700; the amount discrepancy remains unresolved."] else []) ++
  (if ChGlobal.RegionalWealth.bsAssessedRequested g then ChGlobal.RegionalWealth.bsAssessedNotes g
  else if ChGlobal.RegionalWealth.owEnabled26 g then
    ["OW 2026 wealth: full-year ordinary resident assessment with final taxable wealth; Sarnen; art.56 non-replacement confirmed; property minimum calculation, church tax, partial-year and cross-cantonal allocation not computed"]
  else if ChGlobal.RegionalWealth.beEnabled26 g then
    ["BE 2026 wealth: full-year resident, final taxable wealth and art.66 non-reduction certified; City of Bern; church tax, cap calculation, partial-year and cross-cantonal allocation not computed"]
  else if ChGlobal.RegionalWealth.luEnabled26 g then
    ["LU 2026 wealth: full-year ordinary resident assessment with supplied taxable wealth after statutory valuations and deductions; Luzern/Horw state and municipal units; church tax, partial-year and cross-cantonal allocation not computed"]
  else if !g.assets.isEmpty && g.entity != .company then
    ["Vermögenssteuer2026: §47(2)/(2bis) qualifying sole-adult dependent minor-child household or wealthChildTariff=true uses married tariff; shared custody/main-provider facts must be resolved; supplied net statutory wealth, CHF1000 truncation and final wholeCHF rounding match fresh ESTV2026 responses; church tax excluded and real estate requires statutory valuation"] else [])

-- single, 1 000 000: 241 000 x 0,5 ‰ + 404 000 x 1 ‰ + 274 000 x 1,5 ‰ = 120,5 + 404 + 411 = 935,5 -> 935 (2025: 942)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vermGrund26.gross [{ kind := .listedShares, value := 1000000 }] == 935 && vermGrund.gross [{ kind := .listedShares, value := 1000000 }] == 942
-- married: 242 000 x 0,5 + 402 000 x 1 + 195 000 x 1,5 = 121 + 402 + 292,5 -> 815 (2025: 824)
#guard vermVerh26.gross [{ kind := .listedShares, value := 1000000 }] == 815
-- Freibetrag boundary: 100 000 single: 19 000 x 0,5 ‰ = 9,5 -> 9 (2025: 20 000 -> 10); 81 000 -> 0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vermGrund26.gross [{ kind := .listedShares, value := 100000 }] == 9 && vermGrund.gross [{ kind := .listedShares, value := 100000 }] == 10
#guard vermGrund26.gross [{ kind := .listedShares, value := 81000 }] == 0
-- top: 3 ‰ above 3 304 000 (2025: 3 262 000)
#guard vermGrund26.gross [{ kind := .listedShares, value := 4000000 }] - vermGrund26.gross [{ kind := .listedShares, value := 3304000 }] == 2088
-- Steuerfuss 95 %: 935 x 0,95 = 888,25 -> 888
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vermSteuer26 false 95 [{ kind := .listedShares, value := 1000000 }] == 889
#guard kapitalsteuer 10000000 95 == 7125
#guard kapitalsteuer 10000000 98 == 7350

end ChGlobal.Y2026.Wealth
