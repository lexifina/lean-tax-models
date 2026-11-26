import NgGlobal.Corporate

/-! # Nigeria 2026: 1200 Companies income tax and the development levy (Nigeria Tax Act 2025)

56: "(a) small company:
0 %; (b) any other company: 30 %" (the cut to 25 % needs a presidential order: none read); small company = gross
turnover not above N100 m and total fixed assets not above N250 m (s. 201); the medium band is gone. The CITA s. 33
minimum tax (0,5 % of turnover) is not in the NTA as read (research: "confirm": for its absence); the s. 57
minimum effective rate (15 %, large groups and turnover of N50 bn or more) is not modelled. NTA s. 59 (1): development
levy of 4 % of the assessable profits of every company other than a small or non-resident company (replaces the
tertiary education tax, repealed by s. 196 (5)). The input has total assets only: fixed assets are taken as the total
(flagged when it decides). -/

namespace NgGlobal.Y2026.Corporate
open TaxKernel TaxKernel.Global

def small26 (co : Company) : Bool := decide (co.turnover ≤ 100000000) && decide (co.assets ≤ 250000000)

def citSmall : CorpRegime := { NgGlobal.citB0 with name := "Companies income tax (small company: 0 %, NTA 2025 s. 56 (a))" }
def citOther : CorpRegime := { NgGlobal.citB2 with name := "Companies income tax (30 %, NTA 2025 s. 56 (b))" }

def pick26 (co : Company) : CorpRegime × R4.MinTax := (if small26 co then citSmall else citOther, NgGlobal.minB0)

def citStatute : String :=
  "Nigeria Tax Act 2025 s. 56 (a) 0 % small company, (b) 30 % any other company; s. 201 'small company' (turnover ≤ N100 m, fixed assets ≤ N250 m); in force 1.1.2026 (commencement printed in Act heading; CITA repealed, s. 195); actual current official NASS download11249 read 26November2026, SHA256 41abf6887bc58a3c97116fd9a048aa91ad49c1cab156f39065a58401c0fce94f. This version has N100 m turnover/N250 m fixed assets and s.57 N50 bn threshold; different held vf4 print SHA256 f15edd3bc428d03fddbac7dae9d5c7025c161bc02a04e42e3123975553965b91 has different thresholds/numbering. No later presidential rate order read. Fixed-asset input proxy and minimum-rate coverage are qualified in unsupported output"

def devLevy (co : Company) : List Charge :=
  if small26 co then [] else
  [charge .cit "Development levy (4 % of assessable profits)" co.profit id (fun x => divR .down (400 * pos x) BP)
    (event := "year") (statute := "Nigeria Tax Act 2025 s. 59 (1): 4 % of assessable profits, companies other than small and non-resident companies; from 1.1.2026")]

def corporate : Family :=
  { name := "1200 Companies income tax", covers := [.cit],
    run := fun _ g _ => if g.entity != .company then [] else
      [R4.citCharge (pick26 g.company).1 (pick26 g.company).2 g.company citStatute] ++ devLevy g.company }

def unsupported (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if decide (g.company.turnover ≤ 100000000) && decide (g.company.assets > 250000000) then
    ["1200 NG CIT 2026: the small-company test reads fixed assets; total assets used (above N250 m: not small)"] else [])
  ++ (if decide (g.company.turnover ≥ 50000000000) then ["1200 NG CIT 2026: read current official NASS NTA s.57(2)(b) turnover N50 bn and 15 % minimum effective tax rate; audited-net-income/covered-tax computation not modelled"] else [])
  ++ ["1200 NG CIT 2026: read NASS NTA s.57(2)(a) also covers constituent entities of multinational groups with group turnover at least GBP750 m equivalent; group membership/turnover and life-insurance/free-zone adjustments not represented. Below the domestic turnover threshold does not establish exclusion from s.57",
      "1200 NG CIT 2026: company.assets is used as fixed assets for read s.201 N250 m small-company test; actual fixed-asset classification, later presidential 25 % rate order and later threshold regulations unread; these assumptions are carried forward, 2026 unverified",
      "1200 NG development levy 2026: read NTA s.59(1) excludes non-resident companies and s.59(4) hydrocarbon assessable profits; company residence/specialised-profit category not decided by this family, domestic ordinary-company calculation only"]

def cit (co : Company) : Int := R4.corpTax (pick26 co).1 (pick26 co).2 co 1
-- small: 0 (2025: medium band 20 %); other: 30 %, no minimum tax (2025: 0,5 % of turnover)
#guard cit { profit := 6250000, turnover := 62500000, assets := 100000000 } == 0
#guard R4.corpTax (NgGlobal.citPick { profit := 6250000, turnover := 62500000 }).1 (NgGlobal.citPick { profit := 6250000, turnover := 62500000 }).2 { profit := 6250000, turnover := 62500000 } 1 == 1250000
#guard cit { profit := 6250000, turnover := 62500000, assets := 300000000 } == 1875000
#guard cit { profit := 20000100, turnover := 200001000 } == 6000030
#guard cit { profit := 0, turnover := 200001000 } == 0
-- turnover boundary N100 m: small at 100 000 000, 30 % above
#guard cit { profit := 1000000, turnover := 100000000 } == 0
#guard cit { profit := 1000000, turnover := 100000001 } == 300000
#guard ((devLevy { profit := 20000100, turnover := 200001000 }).map (·.due)) == [800004]
#guard (devLevy { profit := 1000000, turnover := 50000000 }).isEmpty

end NgGlobal.Y2026.Corporate
