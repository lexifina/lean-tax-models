import IlGlobal.Model
import IlGlobal.CxxConcepts
import IlGlobal.Y2026.Model
import IlGlobal.Cover
import IlGlobal.CxeConcepts
import IlGlobal.MF
import IlGlobal.HouseholdConcepts
import IlGlobal.OwnerLoans
-- statutory corrections (cover/MF): IlGlobal.MF.dated wraps IlGlobal.Cover.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (IlGlobal.HouseholdConcepts.dated (IlGlobal.CxxConcepts.wrap (IlGlobal.CxeConcepts.wrapD IlGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain IlGlobal.model args
-- optional statutory inputs: IlGlobal.Cover (keys absent by default)
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (IlGlobal.OwnerLoans.wrapDated IlGlobal.OwnerLoans.params IlGlobal.OwnerLoans.params26 (IlGlobal.HouseholdConcepts.dated (IlGlobal.CxxConcepts.wrap (IlGlobal.CxeConcepts.wrapD IlGlobal.MF.dated)))) args

section L057D16
open TaxKernel TaxKernel.Global

/-- L057 (reviewer D16 2026-12-12): household lines of 2025 and 2026 with residential rent below and above the ceiling, for
an adult under and over 60, for the typed 10 %-track id `MF` reads. -/
private def d16Probe : List CanonGlobal :=
  ([2025, 2026].flatMap fun y => [50000, 120000, 400000].flatMap fun r => [40, 65].map fun age =>
    s!"\{\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":{y},\"id\":\"p\",\"household\":\{\"id\":\"h\",\"adults\":[\{\"age\":{age},\"wages\":{if age < 60 then 300000 else 0},\"pension\":{if age < 60 then 0 else 200000}}],\"children\":[],\"rentalIncome\":{r}}}")
  |>.filterMap fun l =>
    match (Lean.Json.parse l).bind parseGlobal with
    | .ok g => some g
    | .error _ => none

private def d16Models : List GlobalModel :=
  let full := IlGlobal.OwnerLoans.wrapDated IlGlobal.OwnerLoans.params IlGlobal.OwnerLoans.params26 (IlGlobal.HouseholdConcepts.dated (IlGlobal.CxxConcepts.wrap (IlGlobal.CxeConcepts.wrapD IlGlobal.MF.dated)))
  [IlGlobal.model, IlGlobal.Y2026.model, IlGlobal.MF.dated.base] ++ IlGlobal.MF.dated.years ++ [full.base] ++ full.years

-- provenance: property (L057 reviewer D16: on d16Probe, among the household-rent PIT charges (the ones MF reads) of every family of the base, 2026, MF and full models, the typed 10 %-track test selects the same charges as the former suffix test, the id is on no other charge, and the 10 % track occurs)
#guard d16Probe.length == 12 && d16Models.all fun m => d16Probe.all fun g =>
  (m.families.flatMap fun f => f.run [] g []).all fun c =>
    if c.isEvent .householdRent && c.oecd == .pit then c.isId IlGlobal.ChargeIds.RentTenPercentTrack == c.tax.endsWith "(10 %)"
    else !c.isId IlGlobal.ChargeIds.RentTenPercentTrack
#guard (d16Probe.flatMap fun g => IlGlobal.MF.dated.base.families.flatMap fun f => f.run [] g []).any (·.isId IlGlobal.ChargeIds.RentTenPercentTrack)

end L057D16
