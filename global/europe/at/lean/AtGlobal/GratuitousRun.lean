import AtGlobal.Gratuitous
import AtGlobal.EmployerDz
import AtGlobal.HealthSettlement

namespace AtGlobal.GratuitousRun
open Lean TaxKernel TaxKernel.Global
private def annualConfirmationLine (line : String) (lawDate : Option String) (profile : CanonGlobal) : String :=
  let nested := profile.raw.getObjVal? "household"
  let home := nested.toOption.getD profile.raw
  let adults := arrField home "adults"
  let hasTrade := adults.any (fun adult => boolField adult "atCombinedSocialCeilingConfirmed")
  let hasAnnualAv := adults.any (fun adult => boolField adult "atAvAge63FullYearExempt")
  if !boolField home "atRentalCurrentLossOffsetConfirmed" && !hasTrade && !hasAnnualAv then line else
  let selected := lineWhen lawDate profile
  let stated := fun (record : Json) => (record.getObjValD "year").getInt?.toOption
  let sameYear := fun (record : Json) => !(record.getObjVal? "year").isOk || stated record == some (selected.year : Int)
  -- EStG § 2(1),(2); GSVG §§ 35a, 35b; AlVG Art. I § 1(2)(e): confirmations concern the stated year only.
  if selected.year == selected.eventYear && ((stated profile.raw).isSome || (stated home).isSome) &&
      sameYear profile.raw && sameYear home then line else
    let limitedHome := if boolField home "atRentalCurrentLossOffsetConfirmed" then
      home.setObjVal! "atRentalCurrentLossOffsetConfirmed" (.bool false) else home
    let limitedHome := if !hasTrade && !hasAnnualAv then limitedHome else limitedHome.setObjVal! "adults" (.arr (adults.map fun adult =>
      let adult := if boolField adult "atCombinedSocialCeilingConfirmed" then adult.setObjVal! "atCombinedSocialCeilingConfirmed" (.bool false) else adult
      if boolField adult "atAvAge63FullYearExempt" then adult.setObjVal! "atAvAge63FullYearExempt" (.bool false) else adult))
    (if nested.isOk then profile.raw.setObjVal! "household" limitedHome else limitedHome).compress

partial def loop (dm : DatedModel) (args : List String) (lawDate : Option String)
    (h o : IO.FS.Stream) : IO Unit := do
  let line <- h.getLine
  if line.isEmpty then return
  let t := line.trimAscii.toString
  if !t.isEmpty then
    let parsed := (Json.parse t >>= parseGlobal).toOption
    let selected := (parsed.map (Gratuitous.selectParsed dm lawDate)).getD dm
    let scopedLine := (parsed.map (annualConfirmationLine t lawDate)).getD t
    let result := guardLine lawDate (yearsLine selected.base selected.forYear args lawDate) (← inputUseLine scopedLine)
    o.putStrLn (match parsed with
      | some profile => HealthSettlement.supplement lawDate profile (EmployerDz.supplement args lawDate profile result)
      | none => result)
  loop dm args lawDate h o
def main (legacy : List String -> IO UInt32) (dm : DatedModel) (args : List String) : IO UInt32 := do
  if !args.contains "--global" then return <- datedMain legacy dm args
  -- The kernel owns help, version and supported-year responses.
  if args.contains "--version" || args.contains "--years" || args.contains "--help" then
    return <- datedMain legacy dm args
  let (lawDate, rest) := dateArg (args.filter (· != "--global"))
  let o <- IO.getStdout
  loop dm rest lawDate (<- IO.getStdin) o
  o.flush
  return 0
end AtGlobal.GratuitousRun
