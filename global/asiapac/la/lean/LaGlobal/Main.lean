import LaGlobal.Model
import LaGlobal.Y2026.Model
import LaGlobal.HouseholdConcepts
import TaxKernel.Keys

namespace LaGlobal
open TaxKernel.Global

/-- Report the lack of pension benefit classification and contribution handling. -/
def pensionScopeNote (g : CanonGlobal) : List String :=
  if g.entity == .household && g.household.adults.any (fun a => a.pension != 0) then
    ["social security: pension benefit type and related health contributions are not fully modelled"]
  else []

/-- Report that salary tax does not deduct employee social contributions. -/
def salaryScopeNote (g : CanonGlobal) : List String :=
  if g.entity == .household && g.household.adults.any (fun a => a.wages > 0) then
    ["salary income tax: employee social contributions are not deducted; eligibility and current-year rules require verification"]
  else []

/-- Correct the asserted authority for an unverified social contribution ceiling. -/
def socialNotice (j : Lean.Json) : Lean.Json :=
  match j.getObjVal? TaxKernel.K.«unsupported».name with
  | .ok (.arr xs) =>
    let old := Lean.Json.str "social security: the insured-wage ceiling of LAK 4,500,000 a month is PwC's (2026); the government decision of SSL art. 77 itself was not read"
    let updated := Lean.Json.str "social security: the model uses an unverified monthly insured-wage ceiling; employment scheme and insured pay are not established"
    j.setObjVal! TaxKernel.K.«unsupported».name (.arr (xs.map fun x => if x == old then updated else x))
  | _ => j

def socialNoticeModel (m : GlobalModel) : GlobalModel :=
  { m with pit := fun args c => socialNotice (m.pit args c) }

/-- Preserve classification notices on both dated models. -/
def scopeNotices (d : DatedModel) : DatedModel :=
  { d with
    base := socialNoticeModel { d.base with unsupported := fun args g => d.base.unsupported args g ++ pensionScopeNote g ++ salaryScopeNote g },
    years := d.years.map fun m => socialNoticeModel (
      if (toString m.year) == "2026" then
        { m with unsupported := fun args g => m.unsupported args g ++ Consumption.foodScopeNote g ++ Consumption.financialScopeNote g ++ pensionScopeNote g ++ salaryScopeNote g }
      else { m with unsupported := fun args g => m.unsupported args g ++ pensionScopeNote g ++ salaryScopeNote g }) }
/-- Disclose the undated legacy route when it receives a 2026 household. -/
def legacyYearNotice (c : TaxKernel.HouseholdLine) (o : TaxKernel.Out) : TaxKernel.Out :=
  if c.year == 2026 then
    { o with unsupported := o.unsupported ++ ["2026: income tax and social contributions use the 2025 model in this output"] }
  else o

def legacyYearCountry : TaxKernel.Country :=
  { LaTax.country with
    compute := fun c => legacyYearNotice c (LaTax.country.compute c),
    computeWith := fun args c => legacyYearNotice c (LaTax.country.computeWith args c) }

def legacyYearMain (args : List String) : IO UInt32 :=
  TaxKernel.worldMain legacyYearCountry args

end LaGlobal

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain LaGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain LaGlobal.legacyYearMain (LaGlobal.scopeNotices (LaGlobal.HouseholdConcepts.dated LaGlobal.dated)) args
