import AtGlobal.Gratuitous
import AtGlobal.EmployerDz
import AtGlobal.HealthSettlement
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace AtGlobal.GratuitousRun
open Lean TaxKernel TaxKernel.Global
private def annualConfirmationLine (line : String) (lawDate : Option String) (profile : CanonGlobal) : String :=
  let nested := profile.raw.getObjVal? TaxKernel.K.«household».name
  let home := nested.toOption.getD profile.raw
  let adults := TaxKernel.K.«adults».arr home
  let hasTrade := adults.any (fun adult => TaxKernel.K.«atCombinedSocialCeilingConfirmed».bool adult)
  let hasAnnualAv := adults.any (fun adult => TaxKernel.K.«atAvAge63FullYearExempt».bool adult)
  if !TaxKernel.K.«atRentalCurrentLossOffsetConfirmed».bool home && !hasTrade && !hasAnnualAv then line else
  let selected := lineWhen lawDate profile
  let stated := fun (record : Json) => (record.getObjValD TaxKernel.K.«year».name).getInt?.toOption
  let sameYear := fun (record : Json) => !(record.getObjVal? TaxKernel.K.«year».name).isOk || stated record == some (selected.year : Int)
  -- EStG § 2(1),(2); GSVG §§ 35a, 35b; AlVG Art. I § 1(2)(e): confirmations concern the stated year only.
  if selected.year == selected.eventYear && ((stated profile.raw).isSome || (stated home).isSome) &&
      sameYear profile.raw && sameYear home then line else
    let limitedHome := if TaxKernel.K.«atRentalCurrentLossOffsetConfirmed».bool home then
      home.setObjVal! TaxKernel.K.«atRentalCurrentLossOffsetConfirmed».name (.bool false) else home
    let limitedHome := if !hasTrade && !hasAnnualAv then limitedHome else limitedHome.setObjVal! TaxKernel.K.«adults».name (.arr (adults.map fun adult =>
      let adult := if TaxKernel.K.«atCombinedSocialCeilingConfirmed».bool adult then adult.setObjVal! TaxKernel.K.«atCombinedSocialCeilingConfirmed».name (.bool false) else adult
      if TaxKernel.K.«atAvAge63FullYearExempt».bool adult then adult.setObjVal! TaxKernel.K.«atAvAge63FullYearExempt».name (.bool false) else adult))
    (if nested.isOk then profile.raw.setObjVal! TaxKernel.K.«household».name limitedHome else limitedHome).compress

partial def loop (dm : DatedModel) (args : List String) (lawDate : Option String)
    (h o : IO.FS.Stream) : IO Unit := do
  let line <- h.getLine
  if line.isEmpty then return
  let t := line.trimAscii.toString
  if !t.isEmpty then
    let parsed := (Json.parse t >>= parseGlobal).toOption
    let selected := (parsed.map (Gratuitous.selectParsed dm lawDate)).getD dm
    let scopedLine := (parsed.map (annualConfirmationLine t lawDate)).getD t
    let result := guardLine lawDate (yearsLine selected.base selected.forYear args lawDate) (← inputUseLine (TaxKernel.Global.aliasLine scopedLine))
    o.putStrLn (TaxKernel.Global.withUnknownInputs t (match parsed with
      | some profile => HealthSettlement.supplement lawDate profile (EmployerDz.supplement args lawDate profile result)
      | none => result))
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
