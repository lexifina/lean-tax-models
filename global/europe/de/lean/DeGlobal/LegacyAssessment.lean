import DeGlobal.CapitalElection
import DeGlobal.HouseholdConcepts
import DeGlobal.Y2026.PitLine

/-!
# Household assessment years and application

EStG §52(1), current official text (consolidation 15 October 2026):
"Diese Fassung des Gesetzes ist ... erstmals für den Veranlagungszeitraum
2026 anzuwenden." EStG §32a supplies the 2026 tariff. This dispatcher uses
the existing 2026 PIT implementation for a household that states that year;
it changes no financial figure. 2025 retains its existing implementation.
https://www.gesetze-im-internet.de/estg/__52.html
https://www.gesetze-im-internet.de/estg/__32a.html
EStG §32d(6) and official ELSTER 2025 instructions require an application
for all capital income. The same CapitalElection.argsFor setting now applies
to native and legacy household assessments for 2025/2026.
Owner LEGACY_ASSESSMENT26_LAW_READY.json records versions, hashes and scope.

Other-year calculations and the separate PAP interface remain unchanged.
The original household parser, options, output and stream protocol are reused.
-/
namespace DeGlobal.LegacyAssessment
open Lean TaxKernel TaxKernel.Global

def assessment (args : List String) (j : Json) : Json :=
  let year := (_root_.parseHousehold j).year
  let effective := CapitalElection.argsFor year.toNat args
  -- EStG §§8(2),6(1) Nr.4; SGB IV §14(1): ordinary private-use remuneration enters wages once.
  let j := if year == 2025 || year == 2026 then
    match j.getObjValD "adults" with
    | .arr persons => j.setObjVal! "adults" (.arr (persons.map fun person => (HouseholdConcepts.ordinaryCarWages? person).getD person))
    | _ => j
    else j
  if year == 2026 then Y2026.copyLine effective j
  else _root_.runHousehold (deOpts effective) j

partial def loop (args : List String) (input out : IO.FS.Stream) : IO Unit := do
  let line ← input.getLine
  if line.isEmpty then return
  let text := line.trimAscii.toString
  if !text.isEmpty then
    match Json.parse text with
    | .ok j => out.putStrLn (assessment args j).compress
    | .error e => out.putStrLn (Json.mkObj [("error", .str s!"bad JSON: {e}")]).compress
  out.flush
  loop args input out

def main (args : List String) : IO Unit := do
  if args.contains "--pap" then return ← _root_.legacyMain args
  let files := args.filter (fun a => !a.startsWith "--")
  let out ← IO.getStdout
  let input ← match files with
    | f :: _ => do let h ← IO.FS.Handle.mk f .read; pure (IO.FS.Stream.ofHandle h)
    | [] => IO.getStdin
  loop args input out

end DeGlobal.LegacyAssessment
