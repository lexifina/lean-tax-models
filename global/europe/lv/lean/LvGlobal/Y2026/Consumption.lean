import LvGlobal.Consumption
import TaxKernel.Global2
import TaxKernel.WellFormed

/-!
# LV 2026: PVN (5111) and akcīzes nodoklis (5121) (builder 2, y2026 S3)

Source (A): likumi.lv, likums "Par akcīzes nodokli" and "Pievienotās vērtības nodokļa likums" as in force on
21. 11. 2026 (redakcija from 01.01.2026; `lv/law/akcizes.txt` sha256 3e34b2117d2fac95…, `lv/law/pvn.html`, fetched
2026-11-21, ARCHIVE_INDEX.tsv). Pārejas noteikumi (04.12.2025 likuma redakcijā):
* p. 147 3) beer "no 2026. gada 1. marta līdz 2027. gada 28. februārim — 10,58 euro" per % vol per 100 l, at least
  19,6 euro; 2) to 28. 2. 2026: 9,8 euro, at least 18,1 euro.
* p. 149 wine (and p. 151 b) fermented drinks over 6 % vol): 134 euro / 100 l to 28. 2. 2026, 148 euro from 1. 3. 2026.
* p. 155 other alcoholic drinks: 1955 euro / 100 l absolute alcohol to 28. 2. 2026, 2084 euro from 1. 3. 2026.
* p. 159 3) cigarettes 1. 1. - 31. 12. 2026: "151,3 euro par 1000 cigaretēm" + 15 % of the maximum retail price, not less
  than 197,7 euro / 1000.
* p. 173: unleaded petrol 555 euro / 1000 l (14. pants (1) 1)) "piemēro ar 2026. gada 1. janvāri"; p. 179: diesel 467
  euro (14. pants (1) 4)) from 1. 1. 2026; p. 168: marked oil products 324 euro (14. pants (2³)) from 1. 1. 2026.
* PVN likums 41. pants (21 / 12 / 5 %), 59. pants (50 000 euro) unchanged; 42. pants (16) 2) (bread, milk, poultry,
  eggs 12 %, from 1. 7. 2026 to 30. 6. 2027, pārejas noteikumi 48) is not separated: food stays at 21 % as in 2025.
-/

namespace LvGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global LvGlobal.Consumption

def src : String := "Par akcīzes nodokli, likumi.lv current text (in force 1. 1. 2026, read 21. 11. 2026)"

/-- 1. 1. - 28. 2. 2026. -/
def exciseJan : Excise :=
  { rates := excise.rates.map fun r => match r.good with
      | .petrol => { r with perUnitNum := 555, perUnitDen := 1000, statute := "14. pants (1) 1), pārejas noteikumi 173 (from 1. 1. 2026): 555 euro / 1000 l; " ++ src }
      | .diesel => { r with perUnitNum := 467, perUnitDen := 1000, statute := "14. pants (1) 4), pārejas noteikumi 179 (from 1. 1. 2026): 467 euro / 1000 l; " ++ src }
      | .heatingOil => { r with perUnitNum := 324, perUnitDen := 1000, statute := "14. pants (2³), pārejas noteikumi 168 (from 1. 1. 2026): 324 euro / 1000 l; " ++ src }
      | .cigarettes => { r with perUnitNum := 1513, perUnitDen := 10000, minNum := 1977, minDen := 10000, statute := "pārejas noteikumi 159 3) (2026): 151,3 euro / 1000 + 15 % of the maximum retail price, at least 197,7 euro / 1000; " ++ src }
      | .beer => { r with perUnitNum := 98, perUnitDen := 10, minNum := 181, minDen := 1000, statute := "pārejas noteikumi 147 2) (to 28. 2. 2026): 9,8 euro per % vol per 100 l, at least 18,1 euro / 100 l; " ++ src }
      | .wine => { r with perUnitNum := 134, perUnitDen := 100, statute := "pārejas noteikumi 149 2), 151 2) b) (to 28. 2. 2026): 134 euro / 100 l; " ++ src }
      | .spirits => { r with perUnitNum := 1955, perUnitDen := 100, statute := "pārejas noteikumi 155 2) (to 28. 2. 2026): 1955 euro / 100 l absolūtā spirta; " ++ src }
      | _ => r }

-- provenance: property (well-formedness of the parameter record)
theorem exciseJan_valid : TaxKernel.Global.Excise.wf exciseJan = true := by decide

/-- From 1. 3. 2026: the alcohol steps of 1. 3. 2026; fuels and cigarettes as from 1. 1. 2026. -/
def exciseMar : Excise :=
  { rates := exciseJan.rates.map fun r => match r.good with
      | .beer => { r with perUnitNum := 1058, perUnitDen := 100, minNum := 196, minDen := 1000, statute := "pārejas noteikumi 147 3) (from 1. 3. 2026): 10,58 euro per % vol per 100 l, at least 19,6 euro / 100 l; " ++ src }
      | .wine => { r with perUnitNum := 148, perUnitDen := 100, statute := "pārejas noteikumi 149 3), 151 3) b) (from 1. 3. 2026): 148 euro / 100 l; " ++ src }
      | .spirits => { r with perUnitNum := 2084, perUnitDen := 100, statute := "pārejas noteikumi 155 3) (from 1. 3. 2026): 2084 euro / 100 l absolūtā spirta; " ++ src }
      | _ => r }

-- provenance: property (well-formedness of the parameter record)
theorem exciseMar_valid : TaxKernel.Global.Excise.wf exciseMar = true := by decide

def vatStatute26 : String := vatStatute ++ "; 2026: 41., 42., 59. pants unchanged in the current text (in force 1. 1. 2026, A); 42. pants (16) 2) from 1. 7. 2026 not separated"

/-- Transitional provision 159(3), 2026: "summējot lielumus" before whole-euro reporting.
The dated rate record supplies "151,3 euro par 1000 cigaretēm" and "197,7 euro par 1000 cigaretēm". -/
def exciseCharges (e : Excise) (s : Spend) : List Charge :=
  if s.good != .cigarettes then e.charges [s] else
  match e.rateFor s.good with
  | none => []
  | some rate =>
    [charge .excise rate.name s.quantity id (fun _ => cigaretteDue rate.perUnitNum rate.minNum s)
      (event := s.good.name) (bearer := .consumer) (statute := rate.statute)]

set_option linter.unusedVariables false in
def fam (e : Excise) : Family :=
  { name := "5111 PVN, 5121 akcīzes nodoklis", covers := [.vat, .excise],
    run := fun args g prev =>
      (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute26])
      ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat.businessCharge g.company vatStatute26] else [])
      ++ (exciseBasket g).flatMap (fun (s, x) =>
        let rate := if g.year == 2026 then alcoholLineExcise 2026 exciseJan exciseMar e s x else e
        exciseCharges rate s)
      ++ coffeeCharges g }

def families : List Family :=
  [Family.dated "5111 PVN, 5121 akcīzes nodoklis" [.vat, .excise] (versions [((TaxKernel.Global.CalDay.ymd 2026 1 1), fam exciseJan), ((TaxKernel.Global.CalDay.ymd 2026 3 1), fam exciseMar)])]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  LvGlobal.Consumption.unsupported args g
  ++ (if g.consumption.any (fun s => s.good == .food) then ["2026: Annex 2 bread, milk, poultry and eggs at 12 % from 1. 7. 2026 to 30. 6. 2027 (PVN likums 42. pants (16) 2), pārejas noteikumi 48) are not separated"] else [])
  ++ (if g.consumption.any (fun s => s.good == .beer || s.good == .wine || s.good == .spirits) then ["alcohol: 2026 rates to 28. 2. 2026 and from 1. 3. 2026 by the line's date (default 1 July)"] else [])

-- every changed value; the 2025 definitions on the same cases (year boundary)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard exciseJan.duty { good := .petrol, amount := 1700, quantity := 1000000 } == 555
#guard excise.duty { good := .petrol, amount := 1700, quantity := 1000000 } == 532
#guard exciseJan.duty { good := .diesel, amount := 1600, quantity := 1000000 } == 467
#guard exciseJan.duty { good := .heatingOil, amount := 1000, quantity := 1000000 } == 324
#guard exciseJan.duty { good := .cigarettes, amount := 5000, quantity := 1000000 } == 901
#guard exciseJan.duty { good := .beer, amount := 300, quantity := 100000, abvBp := 500 } == 49
#guard exciseMar.duty { good := .beer, amount := 300, quantity := 100000, abvBp := 500 } == 52
#guard exciseJan.duty { good := .wine, amount := 800, quantity := 100000, abvBp := 1200 } == 134
#guard exciseMar.duty { good := .wine, amount := 800, quantity := 100000, abvBp := 1200 } == 148
#guard exciseJan.duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } == 782
#guard exciseMar.duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } == 833
#guard exciseMar.duty { good := .petrol, amount := 1700, quantity := 1000000 } == 555

end LvGlobal.Y2026.Consumption
