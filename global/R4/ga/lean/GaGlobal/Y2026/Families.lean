import GaGlobal.Model
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-! # Gabon 2026: VAT, excise (two dated versions), FNH, CNSS employer, patente (builder B9)

Reviewer R8 (research/ga.json; JO texts research/src/ga/r8/jo_22265.txt = LF 2026, jo_22595.txt = LFR 2026,
jo_22255.txt = décret 0487):
* **VAT** CGI art. 221 nouveau (LF 2026, Loi 041/2025 du 30.12.2025): 18 % standard; 10 % now includes the supply of
  water and electricity (social and ordinary meters), at 5 % in 2025; staple foods at 5 % (the basket's food line is
  not split: listed).
* **Excise** art. 250 rewritten twice: LF 2026 from 1.1.2026 (local beer 22 % + 40 F/l, imported beer 25 % + 200 F/l,
  the rest as in 2025 for the modelled lines); LFR 2026 (Loi 002/2026 du 17.7.2026, "le reste sans changement") from
  17.7.2026: local beer 22 % + 120 F/l, imported wine 32 % + 1 750 F/l (champagne 32 % + 2 250: inside the wine line),
  tobacco 32 % + 250 F per pack. `Family.dated`: a line takes the version in force on its event date (an undated line:
  1 July, the LF 2026 version). The redevance d'usage routier (art. 366) is not amended.
* **FNH** art. 403 nouveau (LFR 2026): 3 % (was 2 %) of the CNSS base up to its ceiling from 17.7.2026: the year's
  payroll is taken as spread evenly (197 days at 2 %, 168 at 3 % in 2026).
* **CNSS employer** décret n° 0487/PR/MASI du 18.12.2025 art. 2: family and maternity 5 %, work accidents 2 %, pensions
  11 % (employee 5 %): 18 % (2025: 16 %), ceiling 1 500 000 F a month (art. 4), from 1.1.2026.
* **Patente** art. 265 nouveau (LF 2026; arts. 252, 254; the profession tariff replaced): 0,1 % of the previous year's
  receipts excluding tax (the IMF base, art. 62), at least 150 000 F, at most 10 000 000 F.
Each family keeps its 2025 name. -/

namespace GaGlobal.Y2026
open TaxKernel TaxKernel.Global

def lf26 : String := "LF 2026 (Loi 041/2025 du 30.12.2025)"
def lfr26 : String := "LFR 2026 (Loi 002/2026 du 17.7.2026)"

/-! ## VAT -/

def tva26 : Vat :=
  { GaGlobal.tva with
    classOf := fun gd => match gd with
      | .water | .electricity => .reduced
      | .health | .medicines | .education | .insurance | .rent | .newspapers | .gas => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem tva26_valid : TaxKernel.Global.Vat.wf tva26 = true := by decide

def vat26 : Family :=
  R4.vatFamily tva26 ("CGI art. 221 nouveau (" ++ lf26 ++ "): 18 / 10 / 5 %; supply of water and electricity 10 % (5 % in 2025); art. 210-211 (exemptions)")

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard tva26.embedded { good := .water, amount := 11000 } == 1000
#guard GaGlobal.tva.embedded { good := .water, amount := 10500 } == 500
#guard tva26.embedded { good := .other, amount := 11800 } == GaGlobal.tva.embedded { good := .other, amount := 11800 }

/-! ## Excise -/

def accLF26 : List R4.Exc :=
  GaGlobal.accises.map fun e =>
    match e.good, e.imported with
    | .beer, some false => { e with perUnitNum := 40, statute := "CGI art. 250 nouveau (" ++ lf26 ++ "): bières locales 22 % + 40 F/l" }
    | .beer, some true => { e with perUnitNum := 200, statute := "CGI art. 250 nouveau (" ++ lf26 ++ "): bières d'importation 25 % + 200 F/l" }
    | _, _ => { e with statute := e.statute ++ "; 2026: as in CGI art. 250 nouveau (" ++ lf26 ++ ")" }

def accLFR26 : List R4.Exc :=
  accLF26.map fun e =>
    match e.good, e.imported with
    | .beer, some false => { e with perUnitNum := 120, statute := "CGI art. 250 nouveau (" ++ lfr26 ++ ", from 17.7.2026): bières locales 22 % + 120 F/l" }
    | .wine, some true => { e with advBp := 3200, perUnitNum := 1750, statute := "CGI art. 250 nouveau (" ++ lfr26 ++ ", from 17.7.2026): vins d'importation 32 % + 1 750 F/l" }
    | _, _ => { e with statute := e.statute ++ "; " ++ lfr26 ++ " from 17.7.2026: le reste sans changement" }

def exciseName : String := "droits d'accises (CGI art. 249-250), RUR (art. 366)"

def excise26 : Family :=
  Family.dated ("5121 " ++ exciseName) [.excise]
    (versions [((TaxKernel.Global.CalDay.ymd 2026 1 1), R4.exciseFamily exciseName accLF26), ((TaxKernel.Global.CalDay.ymd 2026 7 17), R4.exciseFamily exciseName accLFR26)])

-- local beer, 1 l for 1 180 F (VAT incl.): 2025 20 F + 22 % = 196; LF 2026 40 F + 22 % of 786 = 212; LFR 2026 120 F + 158 = 278
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges GaGlobal.accises [{ good := .beer, amount := 1180, quantity := 1000, abvBp := 500 }]).map (·.due) == [196]
#guard (R4.exciseCharges accLF26 [{ good := .beer, amount := 1180, quantity := 1000, abvBp := 500 }]).map (·.due) == [212]
#guard (R4.exciseCharges accLFR26 [{ good := .beer, amount := 1180, quantity := 1000, abvBp := 500 }]).map (·.due) == [278]
-- imported wine 1 l for 11 800 F: LF 2026 as 2025 (25 % + 500); LFR 2026 32 % + 1 750: (10 000 - 1 750) / 1,32 = 6 250, 32 % = 2 000, + 1 750
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges accLF26 [{ good := .wine, amount := 11800, quantity := 1000, abvBp := 1200 }] ["wine"]).map (·.due) ==
  (R4.exciseCharges GaGlobal.accises [{ good := .wine, amount := 11800, quantity := 1000, abvBp := 1200 }] ["wine"]).map (·.due)
#guard (R4.exciseCharges accLFR26 [{ good := .wine, amount := 11800, quantity := 1000, abvBp := 1200 }] ["wine"]).map (·.due) == [3750]
#guard accLF26.length == GaGlobal.accises.length ∧ accLFR26.length == GaGlobal.accises.length

def consumptionNotes26 (g : CanonGlobal) : List String :=
  (if g.consumption.any (·.good == .food) then
     ["CGI art. 221 nouveau (LF 2026): staple foods (milk, butter, yoghurt, bread, flour, eggs, rice, tinned fish, pasta, local table oil, salt ...) at 5 % and others exempt (art. 210-211); the food line is taxed at 18 %"] else [])
  ++ (if g.consumption.any (·.good == .tobaccoOther) then ["CGI art. 250: tobacco other than cigarettes (32 % + 250 F per pack): not modelled"] else [])
  ++ (if g.consumption.any (fun s => s.good == .wine || s.good == .spirits) then
     ["CGI art. 250 nouveau: to 16.7.2026 wines and champagnes bought above 50 000 F (40 % + 3 000 / 4 000 F/l) are not separated; from 17.7.2026 (LFR 2026) champagne (32 % + 2 250 F/l) is inside the imported-wine line (32 % + 1 750 F/l); spirits of 12 % or less not separated"] else [])
  ++ (if g.consumption.any (·.good == .communication) then ["CGI art. 250: 5 % excise on mobile calls not modelled (basket line is all communication)"] else [])
  ++ (if g.consumption.isEmpty then [] else ["CGI art. 250 has two 2026 versions (LF 2026 from 1.1.2026, LFR 2026 from 17.7.2026): a line takes the version of its date, an undated line that of 1 July (LF 2026)"])

/-! ## FNH and CNSS -/

def fnhFrom : String := "2026-07-17"

/-- Days of `y` at 3 % (from 17.7.2026): 0 in 2025, 168 in 2026. -/
def fnh3Days (y : Nat) : Nat := daysInYear y - startDay y fnhFrom

def fnhName26 : String := "Prélèvement pour le Fonds national de l'habitat (2 %, 3 % from 17.7.2026; up to the CNSS ceiling)"

def fnhSt26 : String :=
  "CGI art. 401-404 (2 %) to 16.7.2026; art. 403 nouveau (" ++ lfr26 ++ "): 3 % of the CNSS base up to its ceiling (1 500 000 F a month) from 17.7.2026, employers except the State (arts. 401-402 nouveau); the year's payroll taken as spread evenly over its days"

def fnhDue (y : Nat) (x : Int) : Int :=
  let n : Int := daysInYear y
  let d3 : Int := fnh3Days y
  divR .down (pos x * (200 * (n - d3) + 300 * d3)) (BP * n)

def fnh26 : Family :=
  { name := "3000 Prélèvement pour le Fonds national de l'habitat (2 % up to the CNSS ceiling)", covers := [.payroll],
    run := fun _ g _ =>
      let capAnnual : Int := 18000000
      if g.entity == .company then
        (if g.company.payroll ≤ 0 then [] else
          let b := if g.company.employees == 0 then g.company.payroll else min g.company.payroll (capAnnual * g.company.employees)
          [charge .payroll fnhName26 b id (fun x => fnhDue g.year x) (event := "payroll") (level := .central) (statute := fnhSt26)])
      else
        (g.household.adults.zipIdx.filter (fun (a, _) => a.wages > 0)).map fun (a, i) =>
          charge .payroll fnhName26 (min a.wages capAnnual) id (fun x => fnhDue g.year x) (event := s!"adult {i + 1}")
            (level := .central) (bearer := .employer) (statute := fnhSt26) }

-- 36 000 000 of payroll, one employee (ceiling 18 000 000): 2026 18 000 000 x (2 % x 197 + 3 % x 168) / 365 = 442 849;
-- 2025 rule 360 000; all of a year at 3 %: 540 000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard fnh3Days 2026 == 168 ∧ fnh3Days 2025 == 0 ∧ fnh3Days 2027 == 365
#guard fnhDue 2026 18000000 == 442849
#guard fnhDue 2025 18000000 == 360000 ∧ fnhDue 2027 18000000 == 540000
def fnhT26 : CanonGlobal := { id := "c", year := 2026, entity := .company, household := { id := "c" }, company := { payroll := 36000000, employees := 1 } }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((fnh26.run [] fnhT26 []).map (·.due)) == [442849]

def cnss26 : Family :=
  { (R4.payrollCapFamily .sscEmployer "CNSS employer contributions (family and maternity 5 %, work accidents 2 %, pensions 11 %; up to 1 500 000 F a month)" 1800 (18000000)
      "Décret n° 0487/PR/MASI du 18.12.2025 (JO 96 bis; abrogates décret 197 of 1989) art. 2: prestations familiales et de maternité 5 %, accidents du travail 2 %, pensions 16 % of which 11 % employer (employer 18 %); art. 4: ceiling 1 500 000 F a month; from 1.1.2026"
      (level := .social)) with
    name := "2200 CNSS employer contributions in 2025 (family 8 %, work accidents 3 %, pensions 5 %; up to 1 500 000 F a month)" }

-- 36 000 000 of payroll, one employee: 18 % of 18 000 000 = 3 240 000 (2025 16 %: 2 880 000)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((cnss26.run [] fnhT26 []).map (·.due)) == [3240000]
#guard ((GaGlobal.cnss.run [] fnhT26 []).map (·.due)) == [2880000]

/-! ## Patente -/

/-- LF 2026 CGI art. 254: newly created enterprises in their first fiscal period. -/
def newEnterpriseFirstPeriod26 (g : CanonGlobal) : Bool :=
  let cj := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok c => c | .error _ => Lean.Json.null
  g.year == 2026 && g.entity == .company && TaxKernel.K.«gaNewEnterpriseFirstFiscalPeriod».bool cj

/-- CGI 2026 art. 254: a company whose only patentable activity is mining. -/
def patenteSoleMining26 (g : CanonGlobal) : Bool :=
  let cj := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok c => c | .error _ => Lean.Json.null
  g.year == 2026 && g.entity == .company && TaxKernel.K.«gaPatenteSoleMiningOperator».bool cj

def patenteExempt26 (g : CanonGlobal) : Bool :=
  newEnterpriseFirstPeriod26 g || patenteSoleMining26 g

def patente26 : Family :=
  let base := R4.licenceFamily .useOfGoods "Contribution des patentes (0,1 % of the previous year's turnover excluding tax, 150 000 to 10 000 000 F)"
      { tiers := [], top := { ceil := 0, ppm := 1000, floor := 150000, cap := 10000000 } }
      ("CGI art. 265 nouveau (" ++ lf26 ++ "; arts. 252, 254 nouveau, the profession tariff replaced): 0,1 % of the previous year's receipts excluding tax (the IMF base, art. 62), at least 150 000 F, at most 10 000 000 F; the line's turnover taken as the previous year's")
  { base with
    name := "5200 Contribution des patentes, stated profession: architect or design office employing more than 2 persons, Libreville / Port-Gentil (tableau A, class 3, 170 000 F)",
    run := fun args g prev => if patenteExempt26 g then [] else base.run args g prev }

def patT (t : Int) : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { turnover := t, profit := 0, payroll := 0 } }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((patente26.run [] (patT 500000000) []).map (·.due)) == [500000]
#guard ((patente26.run [] (patT 100000000) []).map (·.due)) == [150000]
#guard ((patente26.run [] (patT 20000000000) []).map (·.due)) == [10000000]
#guard ((GaGlobal.patente.run [] (patT 500000000) []).map (·.due)) == [170000]

def otherNotes26 (g : CanonGlobal) : List String :=
  if g.entity != .company || patenteExempt26 g then [] else
  ["2026: the patente is 0,1 % of the previous year's receipts (art. 265 nouveau); the line's turnover is taken as that"]

end GaGlobal.Y2026
