import PlGlobal.OtherTaxes2025
import PlGlobal.CompanyCarRun
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace PlGlobal.OtherTaxes2025Run
open Lean TaxKernel TaxKernel.Global

/-- PIT art. 12(1), SUS arts. 4(9), 18(1) (2025 Dz.U. poz. 163/350;
2026 Dz.U. poz. 592/199): a stated ordinary in-kind employment value is part of
employment revenue and the compulsory contribution base. The extra field is an
annual value in PLN, in addition to cash wages; it does not denote the separate
PPK/PPE employer pension payment excluded from the social base. -/
def employmentInKindLine (line : String) : String :=
  match Json.parse line with
  | .error _ => line
  | .ok j =>
      let addAdults (hh : Json) : Option Json :=
        let adults := TaxKernel.K.«adults».arr hh
        if !(adults.any (fun a => decide (0 < TaxKernel.K.«plEmploymentInKindBase».int a))) then none else
          let adults' := adults.map fun a =>
            let d := max 0 (TaxKernel.K.«plEmploymentInKindBase».int a)
            if d == 0 then a else a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + d))
          some (hh.setObjVal! TaxKernel.K.«adults».name (Json.arr adults'))
      match j.getObjVal? TaxKernel.K.«household».name with
      | .ok hh =>
          match addAdults hh with
          | some hh' => (j.setObjVal! TaxKernel.K.«household».name hh').compress
          | none => line
      | .error _ =>
          match addAdults j with
          | some j' => j'.compress
          | none => line

partial def loop (dm : DatedModel) (args : List String) (lawDate : Option String)
    (h o : IO.FS.Stream) : IO Unit := do
  let line <- h.getLine
  if line.isEmpty then return
  let t := line.trimAscii.toString
  if !t.isEmpty then
    let t' := employmentInKindLine (TaxKernel.Global.aliasLine t)
    let selected := OtherTaxes2025.select dm lawDate t'
    o.putStrLn (TaxKernel.Global.withUnknownInputs t (guardLineOn (← TaxKernel.Global.CrossBorder.switchIO) lawDate (CompanyCarRun.valueLine selected (CompanyCarRun.wrapDated selected) args lawDate) (← inputUseLine t')))
  loop dm args lawDate h o
def main (legacy : List String -> IO UInt32) (dm : DatedModel) (args : List String) : IO UInt32 := do
  if !args.contains "--global" then return <- CompanyCarRun.main legacy dm args
  let (lawDate, rest) := dateArg (args.filter (· != "--global"))
  if rest.contains "--version" || rest.contains "--years" then
    return <- yearsRun dm.base dm.forYear args
  let o <- IO.getStdout
  loop dm rest lawDate (<- IO.getStdin) o
  o.flush
  return 0
end PlGlobal.OtherTaxes2025Run
