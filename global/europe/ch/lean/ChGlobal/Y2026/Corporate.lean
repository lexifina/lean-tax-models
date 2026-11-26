import ChGlobal.Corporate

/-!
# CH 2026: Gewinnsteuer Bund, Kanton and Stadt Zürich; Verrechnungssteuer (1200) (y2026 S3)

Source: research entries 6-8: DBG Art. 68 (8,5 %) and VStG Art. 4, 13 (35 %) unchanged
(switzerland-law); Steuerfuss Kanton Zürich 2026 95 % (2025: 98 %), Stadt Zürich 119 % unchanged (ESTV calculator
2026); StG ZH § 71 (7 %) not re-read for 2026 (ZH law not in a local clone).
Because the taxes are deductible from the profit (DBG Art. 59 (1) lit. a, StG ZH § 65 (1) lit. a), every rate in the
family depends on the Steuerfüsse: 8,5 % + 7 % x (95 % + 119 %) = 23,48 %, so the profit after taxes is
P x 10 000 / 12 348 (2025: 12 369).
-/

/-! Official 2026 rates: canton 95 %, City of Zurich 119 % and ordinary legal-entity
church tax 10.03 % of simple tax. Joint nominal rate 24.1821 %, deductible jointly.
StG ZH §§ 65, 71, 201-203; official table:
https://www.web.statistik.zh.ch/ogd/data/steuerfuesse/kanton_zuerich_stf_timeseries.csv -/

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
       (if g.entity == .company then [charge .cit "Direkte Bundessteuer (Gewinnsteuer)" g.company.profit id (fun p => bundessteuer26 p) (statute := "DBG Art. 68 (8,5 % des Reingewinns), Art. 59 (1) lit. a (2026: taxes deductible at Steuerfuss 95 % + 119 %)")] else [])
       ++ (if g.entity == .company then wht.charges (ChGlobal.Corporate.vstCompany g) else [])
       ++ (if g.entity == .company then
            [charge .cit "Staatssteuer Zürich (Gewinnsteuer)" g.company.profit id (fun p => staatssteuer26 p) (level := .state) (statute := "StG ZH § 71 (7 %), § 65 (1) lit. a; Steuerfuss Kanton 95 % (2026)"),
             charge .cit "Gemeindesteuer Stadt Zürich (Gewinnsteuer)" g.company.profit id (fun p => gemeindesteuer26 p) (level := .local) (statute := "StG ZH § 71 (7 %), § 65 (1) lit. a; Steuerfuss Stadt Zürich 119 % (2026)"),
             charge .cit "Kirchensteuer Zürich (juristische Personen)" g.company.profit id (fun p => kirchensteuer26 p) (level := .local) (statute := "StG ZH §§ 201, 203; official Gemeinde-Steuerfuss 2026: juristische Personen 129.03 %, city 119 %, church 10.03 %")] else []) }]

-- profit before taxes 1 000 000: 2026 Bund 68 837, einfache 56 689, Kanton 53 854, Stadt 67 459
#guard bundessteuer26 1000000 == 68447
#guard bundessteuer 1000000 == 68332
#guard staatssteuer26 1000000 == 53549
#guard staatssteuer 1000000 == 55147
#guard gemeindesteuer26 1000000 == 67077
#guard gemeindesteuer 1000000 == 66964

end ChGlobal.Y2026.Corporate
