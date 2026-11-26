import TaxKernel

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
  if y != 2025 && y != 2026 then none else
  let scope := (j.getObjValAs? String "itCigsScope").toOption.getD ""
  let mean := (j.getObjValAs? Int "itCigsPriorSixMonthMeanMilliEmployees").toOption.getD (-1)
  if scope == "article20_3ter" then some true
  else if scope == "solidarityFund" then some false
  else if scope == "ordinary" && mean >= 0 then some (mean > 15000)
  else none

/-- Replace only the CIGS component of the existing capped schedule, in cents. -/
def adjustCigs (y : Nat) (j : Json) (wages ceiling gross : Int) : Int :=
  if y != 2025 && y != 2026 then gross else
  -- The existing ordinary employee profile is CIGS-covered; final scope facts
  -- override coverage. The pension ceiling never limits this minor contribution.
  let covered := (cigsCovered y j).getD true
  let capped := divR .halfUp (min (pos wages) ceiling * 30) BP
  let ordinary := if covered then divR .halfUp (pos wages * 30) BP else 0
  gross - capped + ordinary

def notes (y : Nat) (j : Json) : List String :=
  if (cigsCovered y j).isSome then
    ["Employee CIGS: declared final scope applies uniformly to the represented workers throughout the year; prior-six-month mean in thousandths. The 0.30% employee share is uncapped when covered. Existing IVS profile and annual rounding remain. Alternative solidarity-fund charges, sector-specific IVS, monthly scope transitions and contribution exemptions are not inferred."]
  else if (y == 2025 || y == 2026) && (arrField j "adults").any (fun a => intField a "wages" > 0) then
    ["Employee INPS default profile: CIGS-covered ordinary worker with capped IVS (first insured after 1995 or contributory pension option). CIGS is uncapped. Declared final scheme facts override CIGS coverage; other sector-specific IVS, fund charges and monthly status changes are not modelled."]
  else []

end ITTax.EmployeeScheme
