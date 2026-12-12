import UkGlobal.Model
import UkGlobal.AugmentedProfits
import UkGlobal.ConsumptionTaxConcepts
import UkGlobal.CxxConcepts
import UkGlobal.Y2026.Model
import UkGlobal.Periods
import UkGlobal.CoverModel
import UkGlobal.HouseholdConcepts
import UkGlobal.CxeConcepts
import UkGlobal.MF
import UkGlobal.AssetTreatmentConcepts
import UkGlobal.OwnerLoans
import TaxKernel.Keys
-- statutory corrections (cover/MF): UkGlobal.MF.dated wraps UkGlobal.Cover.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (UkGlobal.HouseholdConcepts.dated (UkGlobal.CxxConcepts.wrap (UkGlobal.CxeConcepts.wrapD UkGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain (fun a => do legacyMain a; pure 0) UkGlobal.model args
private def normAdultJson (p : Lean.Json) : Lean.Json :=
  match p.getObjVal? TaxKernel.K.«wages».name, p.getObjVal? TaxKernel.K.«wage».name with
  | .error _, .ok w => p.setObjVal! TaxKernel.K.«wages».name w
  | _, _ => p

/-- Normalise `household.primary` (/ `spouse`) to `household.adults` when `adults` is absent so estate lines under IHTA 1984 s. 38(3) (`UkGlobal/Transfers.lean`) parse through `CanonGlobal`. -/
private def normPrimaryHousehold (t : String) : String :=
  match Lean.Json.parse t with
  | .error _ => t
  | .ok j =>
    match j.getObjVal? TaxKernel.K.«household».name with
    | .ok hh =>
      match hh.getObjVal? TaxKernel.K.«adults».name, hh.getObjVal? TaxKernel.K.«primary».name with
      | .error _, .ok pr@(.obj _) =>
        let ads : Array Lean.Json := match hh.getObjVal? TaxKernel.K.«spouse».name with
          | .ok sp@(.obj _) => #[normAdultJson pr, normAdultJson sp]
          | _ => #[normAdultJson pr]
        let hh1 := hh.setObjVal! TaxKernel.K.«adults».name (.arr ads)
        let hh2 := match hh.getObjVal? TaxKernel.K.«spouse».name, hh.getObjVal? TaxKernel.K.«married».name with
          | .ok (.obj _), .error _ => hh1.setObjVal! TaxKernel.K.«married».name (.bool true)
          | _, _ => hh1
        let hh3 := match hh.getObjVal? TaxKernel.K.«children».name with
          | .ok (.num k) =>
            if k.exponent == 0 && k.mantissa >= 0 then
              hh2.setObjVal! TaxKernel.K.«children».name (.arr ((List.replicate k.mantissa.toNat (Lean.Json.mkObj [("age", Lean.toJson (10 : Nat))])).toArray))
            else hh2
          | _ => hh2
        (j.setObjVal! TaxKernel.K.«household».name hh3).compress
      | _, _ => t
    | .error _ => t

private partial def ukGainsLoop (dm : TaxKernel.Global.DatedModel) (rest : List String)
    (lawDate : Option String) (h o : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  let t := line.trimAscii.toString
  if !t.isEmpty then
    o.putStrLn (TaxKernel.Global.withUnknownInputs t (TaxKernel.Global.guardLineOn (← TaxKernel.Global.CrossBorder.switchIO) lawDate
      (fun s => TaxKernel.Global.annualGainsLine dm.base dm.forYear UkGlobal.periods UkGlobal.headings UkGlobal.gains rest lawDate (normPrimaryHousehold s)) (← TaxKernel.Global.inputUseLine (TaxKernel.Global.aliasLine t))))
  ukGainsLoop dm rest lawDate h o

def main (args : List String) : IO UInt32 := do
  -- GFL 30 Nov 2026: loans between the owner and the company (ownerLoans), outermost
  let dm := UkGlobal.OwnerLoans.wrapDated UkGlobal.OwnerLoans.params UkGlobal.OwnerLoans.params26 (UkGlobal.AugmentedProfits.dated (UkGlobal.AssetTreatmentConcepts.dated
    (UkGlobal.ConsumptionTaxConcepts.dated 90000 true (UkGlobal.HouseholdConcepts.dated
      (UkGlobal.CxxConcepts.wrap (UkGlobal.CxeConcepts.wrapD UkGlobal.MF.dated))))))
  if args.contains "--global" && !args.contains "--version" && !args.contains "--years" then
    let (lawDate, rest) := TaxKernel.Global.dateArg (args.filter (· != "--global"))
    let o ← IO.getStdout
    ukGainsLoop dm rest lawDate (← IO.getStdin) o
    o.flush
    return 0
  else
    TaxKernel.Global.gainsMain (fun a => do legacyMain a; pure 0) dm UkGlobal.periods UkGlobal.headings UkGlobal.gains args
