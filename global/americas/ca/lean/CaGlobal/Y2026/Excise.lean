import CaGlobal.Consumption

/-! # Canada 2026: 5121 excises (federal fuel excise, Ontario gasoline, fuel and tobacco taxes) (builder B1)

Research ca 2, 3 (reviewer H6, A):
* Excise Tax Act Sched. I s. 9.2 (S.C. 2026, c. 22, s. 11, assented 18.6.2026: tax payable after 19.4.2026 and before
  8.9.2026; S.C. 2026, c. 25, s. 2, assented 29.10.2026: before February 2027): s. 9 (a) $0.10 (gasoline) and s. 9.1
  $0.04 (diesel) a litre are read as $0.00. Justice Laws consolidation current to 29.10.2026.
* Gasoline Tax Act (Ont.) s. 2 (1) 9 cents and Fuel Tax Act (Ont.) s. 2 (1) (b) 9 cents a litre: consolidations in force
  from 1.7.2025, unchanged in 2026.
* Tobacco Tax Act (Ont.) s. 2 (1) 11.1 cents a cigarette: consolidation in force from 5.6.2025 (last amended 2011).
So petrol 19 -> 9 cents and diesel 13 -> 9 cents a litre for purchases from 20.4.2026 (the line's event date; the
federal tax "becomes payable" earlier in the chain, as in 2025); tobacco unchanged. `Family.dated` by event date. -/

namespace CaGlobal.Y2026.Excise
open TaxKernel TaxKernel.Global AmerCommon

def evA : String :=
  "; 2026 to 19.4.2026: unchanged (Excise Tax Act Sched. I, Justice Laws current to 29.10.2026; Ontario consolidations in force from 1.7.2025)"
def evTob : String :=
  "; 2026: Tobacco Tax Act (Ont.) s. 2 (1) 11.1 cents unchanged (e-Laws consolidation in force from 5.6.2025)"
def evB : String :=
  "; from 20.4.2026: Excise Tax Act Sched. I s. 9.2 reads the federal rate as $0.00 for tax payable after 19.4.2026 and before February 2027 (S.C. 2026, c. 22, s. 11; c. 25, s. 2); Ontario 9 cents a litre unchanged"

def app (s : String) (e : ExLine) : ExLine := { e with statute := e.statute ++ s }

/-- 1.1.2026-19.4.2026: the 2025 lines -/
def linesA : List ExLine :=
  CaGlobal.Consumption.lines.map fun e => if e.good == .cigarettes then app evTob e else app evA e

/-- from 20.4.2026: the federal part of petrol and diesel nil; Ontario 9 cents a litre -/
def linesB : List ExLine :=
  CaGlobal.Consumption.lines.map fun e =>
    if e.good == .petrol || e.good == .diesel then { e with num := 9, den := 100, statute := e.statute ++ evB }
    else app evTob e

def famOf (xs : List ExLine) : Family :=
  { name := "5121 excises", covers := [.excise],
    run := fun _ g _ => exciseCharges xs g.consumption }

def exciseF26 : Family :=
  Family.dated "5121 excises" [.excise] (versions [((TaxKernel.Global.CalDay.ymd 2026 1 1), famOf linesA), ((TaxKernel.Global.CalDay.ymd 2026 4 20), famOf linesB)])

def families : List Family := [exciseF26]

def unsupported26 (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel) then ["5121 fuel: by the event date: federal excise $0.10 (petrol) and $0.04 (diesel) a litre to 19.4.2026, $0.00 from 20.4.2026 (Excise Tax Act Sched. I s. 9.2); a basket dated in one half is charged at that half's rate for the whole amount"] else [])
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel || s.good == .gas || s.good == .heatingOil) then ["federal fuel charge (Greenhouse Gas Pollution Pricing Act; set to nil from 1 April 2025) not read for 2026: not charged"] else [])

def duty (xs : List ExLine) (s : Spend) : Int := ((xs.find? (·.good == s.good)).map fun e => e.duty s).getD (-1)
def petrol1000 : Spend := { good := .petrol, amount := 1500, quantity := 1000000 }
def diesel1000 : Spend := { good := .diesel, amount := 1500, quantity := 1000000 }
def cig200 : Spend := { good := .cigarettes, amount := 150, quantity := 200000 }

-- 1 000 litres of petrol: 190 (2025 and to 19.4.2026), 90 from 20.4.2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard duty CaGlobal.Consumption.lines petrol1000 == 190
#guard duty linesA petrol1000 == 190
#guard duty linesB petrol1000 == 90
-- diesel: 130, then 90
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard duty CaGlobal.Consumption.lines diesel1000 == 130
#guard duty linesA diesel1000 == 130
#guard duty linesB diesel1000 == 90
-- 200 cigarettes: 22.20 -> 22 in every version
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard duty CaGlobal.Consumption.lines cig200 == 22
#guard duty linesA cig200 == 22 && duty linesB cig200 == 22
-- the version boundary
#guard ((versions [((TaxKernel.Global.CalDay.ymd 2026 1 1), 1), ((TaxKernel.Global.CalDay.ymd 2026 4 20), 2)] : Dated Nat).at "2026-04-19") == some 1
#guard ((versions [((TaxKernel.Global.CalDay.ymd 2026 1 1), 1), ((TaxKernel.Global.CalDay.ymd 2026 4 20), 2)] : Dated Nat).at "2026-04-20") == some 2
#guard linesA.length == 3 && linesB.length == 3

end CaGlobal.Y2026.Excise
