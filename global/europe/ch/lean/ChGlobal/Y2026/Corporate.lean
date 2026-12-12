import ChGlobal.Corporate

/-!
# CH 2026: profit tax, ordinary capital companies in the reference City of Zurich

Generated through Y26D/generator_inputs/ch_zh_corporate2026.json.
Primary law read 2026-11-27: StG ZH, LS 631.1, Nachtrag 132 (footer 1.4.2026),
§71: "Die Gewinnsteuer der Kapitalgesellschaften und Genossenschaften beträgt
7 Prozent des steuerbaren Gewinns." Footnote96: effective 1.1.2021; same words in
Nachtrag127 (2025). Official text:
https://www.notes.zh.ch/appl/zhlex_r.nsf/WebView/A1B72A220CD6E747C1258DC4002A921E/$File/631.1_8.6.97_132.pdf

StG §2(2): "Der Kantonsrat setzt für je zwei Kalenderjahre den Steuerfuss in
Prozenten der einfachen Staatssteuer fest." KR6044a I: "Der Steuerfuss für die
Jahre 2026 und 2027 wird auf 95% der einfachen Staatssteuer festgesetzt."
Adopted 15.12.2025, final vote7 (100:75), minutes p18; proposal and adoption:
https://parlzhcdws.cmicloud.ch/parlzh5/cdws/Files/667ec72ce11a43c8a0d86eff3188728e-332/1/pdf
https://parlzhcdws.cmicloud.ch/parlzh5/cdws/Files/674d98114a2f4cb3a3d4770f22f78171-332/5/pdf
The separate 2025 module retains 98%, KR5931a I adopted 12.12.2023:
"Der Steuerfuss für die Jahre 2024 und 2025 wird auf 98% der einfachen Staatssteuer festgesetzt."

The existing calculation is preserved, including joint tax deductibility.
StG §65(1)(a): "die eidgenössischen, kantonalen und kommunalen Steuern".
The annual official municipality data identify City Zurich, BFS261: in both
2025 and 2026 STF_O_KIRCHE1=119 and JUR_PERS=129.03; difference=10.03 percentage
points of simple tax. Original CSV columns/rows and source hashes are recorded in
Y26D/sources/ch_zh_corporate2026_primary_read.json; source:
https://www.web.statistik.zh.ch/ogd/data/steuerfuesse/kanton_zuerich_stf_timeseries.csv

Scope: ordinary City Zurich reference profile. StG §§55-57 nexus and allocation,
§201(2)/§203 religious-purpose qualification, exemptions and special relief are
not established by entity=company or region alone. Those conditions and rounding
remain outside this source refresh. Existing federal and withholding rules are
preserved; no new claim about their currentness is made here.
-/

namespace ChGlobal.Y2026.Corporate
open TaxKernel TaxKernel.Global ChGlobal.Corporate

def bundessteuer26 (p : Int) : Int := divR .down (85000 * pos p) 1241821
def einfacheGewinnsteuer26 (p : Int) : Int := divR .down (70000 * pos p) 1241821
def staatssteuer26 (p : Int) : Int := divR .down (95 * einfacheGewinnsteuer26 p) 100
def gemeindesteuer26 (p : Int) : Int := divR .down (119 * einfacheGewinnsteuer26 p) 100
def kirchensteuer26 (p : Int) : Int := divR .down (1003 * einfacheGewinnsteuer26 p) 10000

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1200 direkte Bundessteuer, Verrechnungssteuer, Gewinnsteuer Kanton/Stadt Zürich", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then [charge .cit "Direkte Bundessteuer (Gewinnsteuer)" g.company.profit id (fun p => bundessteuer26 p) (statute := "DBG Art. 68, Art. 59 (1) lit. a; StG ZH §65 (1) lit. a; ordinary City Zurich joint tax basis, including apportioned church tax (2026)")] else [])
       ++ (if g.entity == .company then wht.charges (ChGlobal.Corporate.vstCompany g) else [])
       ++ (if g.entity == .company then
            [charge .cit "Staatssteuer Zürich (Gewinnsteuer)" g.company.profit id (fun p => staatssteuer26 p) (level := .state) (statute := "StG ZH §§2, 65 (1) lit. a, 71 (7 %, Nachtrag132); KR6044a I, adopted 15.12.2025: Kanton 95 % for 2026-2027"),
             charge .cit "Gemeindesteuer Stadt Zürich (Gewinnsteuer)" g.company.profit id (fun p => gemeindesteuer26 p) (level := .local) (statute := "StG ZH §§65 (1) lit. a, 71 (7 %, Nachtrag132); official annual municipality table, BFS261: Stadt Zürich 119 % (2026)"),
             charge .cit "Kirchensteuer Zürich (juristische Personen)" g.company.profit id (fun p => kirchensteuer26 p) (level := .local) (statute := "StG ZH §§ 201, 203; official Gemeinde-Steuerfuss 2026: juristische Personen 129.03 %, city 119 %, church 10.03 %")] else []) }]

-- Existing arithmetic checks; unchanged by the primary-source citation refresh.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard bundessteuer26 1000000 == 68447
#guard bundessteuer 1000000 == 68332
#guard staatssteuer26 1000000 == 53549
#guard staatssteuer 1000000 == 55147
#guard gemeindesteuer26 1000000 == 67077
#guard gemeindesteuer 1000000 == 66964

end ChGlobal.Y2026.Corporate
