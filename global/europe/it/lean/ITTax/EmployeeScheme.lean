import TaxKernel
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! Ordinary employee CIGS coverage and base, 2025 and 2026.
D.Lgs. 148/2015 art. 23(1)-(1-bis), effective 1 January 2022:
"0,30 per cento a carico del lavoratore" (30 basis points).
Art. 20(3-bis)-(3-ter), effective 1 January 2025:
"non coperti dai fondi di cui agli articoli 26, 27 e 40",
"nel semestre precedente ... mediamente più di quindici dipendenti"
and "a prescindere dal numero dei dipendenti".
https://www.normattiva.it/uri-res/N2Ls?urn:nir:stato:decreto.legislativo:2015-09-14;148~art20!vig=2026-07-01
https://www.normattiva.it/uri-res/N2Ls?urn:nir:stato:decreto.legislativo:2015-09-14;148~art23!vig=2026-07-01
Both year versions and hashes are in owners/IT/inputs/employee_cigs.json.
INPS circulars 26/2025 and 6/2026, paragraph 6:
"La quota di retribuzione eccedente il predetto massimale e le relative
contribuzioni minori devono essere riportate ... <EccedenzaMassimale>".
The pension ceiling does not cap CIGS. Existing IVS and annual rounding
conventions remain; no sector-specific IVS or solidarity-fund charge is inferred.
-/
namespace ITTax.EmployeeScheme
open TaxKernel Lean

/-- Final, uniform annual scope. The six-month mean is in thousandths of a worker.
The article20_3ter flag includes its registration/sector conditions. -/
def cigsCovered (y : Nat) (j : Json) : Option Bool :=
  let scope := (j.getObjValAs? String "itCigsScope").toOption.getD ""
  let mean := (j.getObjValAs? Int "itCigsPriorSixMonthMeanMilliEmployees").toOption.getD (-1)
  if y < 2022 || y > 2026 then none
  else if y ≤ 2024 && scope == "article23_1" then some true
  else if y == 2022 then (if scope == "solidarityFund" then some false else none) -- L. 234/2021 art. 1(219)(c),(220): distinct transitional funding through December 2022.
  else if scope == "article20_3ter" then some true
  else if scope == "solidarityFund" then some false
  else if scope == "ordinary" && mean >= 0 then some (mean > 15000)
  else none

/-- Replace only the CIGS component of the existing capped schedule, in cents. -/
def adjustCigs (y : Nat) (j : Json) (wages ceiling gross : Int) (comparison : Bool := false) : Int :=
  if y < 2022 || y > 2026 || (y ≤ 2024 && comparison) then gross else
  let scope := cigsCovered y j
  if y == 2022 && scope.isNone then gross else
  -- The existing ordinary employee profile is CIGS-covered; final scope facts
  -- override coverage. The pension ceiling never limits this minor contribution.
  let covered := scope.getD true -- D.Lgs. 148/2015 art. 23(1),(1-bis): «0,30 per cento a carico del lavoratore»; L. 335/1995 art. 2(18) limits the pension base.
  let capped := divR .halfUp (min (pos wages) ceiling * 30) BP
  let ordinary := if covered then divR .halfUp (pos wages * 30) BP else 0
  gross - capped + ordinary

def notes (y : Nat) (j : Json) (comparison : Bool := false) : List String :=
  if 2022 ≤ y && y ≤ 2024 && comparison then []
  else if y == 2022 && (cigsCovered y j).isNone && (TaxKernel.K.«adults».arr j).any (fun a => TaxKernel.K.«wages».int a > 0) then
    ["2022 employee CIGS: annual wages do not identify an employer's pre-existing ordinary coverage or the temporary L. 234/2021 art. 1(220) funding terms. The retained schedule is an estimate, not a resolved CIGS assessment. itCigsScope=article23_1 declares continuing ordinary art. 23(1) coverage; solidarityFund declares exclusion. Other historic fund contributions are not assessed."]
  else if (cigsCovered y j).isSome then
    ["Employee CIGS: declared final scope applies uniformly to the represented workers throughout the year; prior-six-month mean in thousandths. The 0.30% employee share is uncapped when covered. Existing IVS profile and annual rounding remain. Alternative solidarity-fund charges, sector-specific IVS, monthly scope transitions and contribution exemptions are not inferred."]
  else if (2023 ≤ y && y ≤ 2026) && (TaxKernel.K.«adults».arr j).any (fun a => TaxKernel.K.«wages».int a > 0) then
    ["Employee INPS default profile: CIGS-covered ordinary worker with capped IVS (first insured after 1995 or contributory pension option). CIGS is uncapped. Declared final scheme facts override CIGS coverage; other sector-specific IVS, fund charges and monthly status changes are not modelled."]
  else []

end ITTax.EmployeeScheme
