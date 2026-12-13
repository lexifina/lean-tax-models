import TaxKernel.Global2
import CnhkGlobal.Corporate
import CnhkGlobal.Shared.LegalFacts
import CnhkGlobal.Shared.StatutoryOps
import TaxKernel.Keys
import TaxKernel.KeyRead
import CnhkGlobal.FamilyIds

/-!
# Hong Kong: Patent Box concessionary IP regime (`CnhkGlobal.SharedWiring`)

Inland Revenue Ordinance (Cap. 112, HKLII consolidations 2025-07-25 and 2026-05-22):
* **s. 40AY & Schedule 17FD ss. 3 (2)-(3), 4, 10, 12** (added by Ord. No. 17 of 2024): upon written election, the
  concessionary portion `P = I × F` of assessable profits from eligible IP income (`ipRegimeIncome`) multiplied by the
  R&D fraction (`ipNexusBp / 10000`) is charged at the concessionary tax rate of **5 %**.
* **s. 14 (5)**: where an election is made under section 4 of Schedule 17FD in respect of a portion of assessable
  profits, the rest of the corporation's assessable profits is charged at the Schedule 8 rate (**16.5 %**, replacing the
  Schedule 8B two-tiered 8.25 % rate). In 2025 (YA 2025/26), Schedule 43 (`Ord. No. 2 of 2026`) reduces total profits
  tax by up to HK$3,000.
-/

namespace CnhkGlobal.SharedWiring
open Lean TaxKernel TaxKernel.Global CnhkGlobal

def coJson (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def hasField (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok .null => false | .ok _ => true | .error _ => false

def sch17FdTax (t ipInc nexusBp : Int) : Option (Int × Int) :=
  let t := pos t
  let ip := min t (pos ipInc)
  let nx := min 10000 (pos nexusBp)
  if t == 0 || ip == 0 || nx == 0 then none else
  let concPortion := divR .down (ip * nx) 10000
  if concPortion == 0 then none else
  let rest := pos (t - concPortion)
  -- 5 % (500 bp) on concessionary portion + 16.5 % (1650 bp, Schedule 8 per s. 14 (5)) on the rest
  let grossTax := divR .down (500 * concPortion + 1650 * rest) 10000
  -- Only apply election when beneficial relative to ordinary Sch. 8B two-tiered tax (rational irrevocable election)
  let ordTax := Corporate.cit.sched.tax {} t
  if grossTax < ordTax then some (concPortion, grossTax) else none

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sch17FdTax 48000000 24000000 6000 == some (14400000, 6264000)

def wrapFam (f : Family) : Family :=
  if f.id != some CnhkGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding then f else
  { f with run := fun args g prev =>
      if g.entity != .company then f.run args g prev else
      let co := coJson g
      if !hasField co "ipRegimeIncome" || !hasField co "ipNexusBp" then f.run args g prev else
      let t := Corporate.cit.taxableProfit g.company
      match sch17FdTax t (TaxKernel.K.«ipRegimeIncome».int co) (TaxKernel.K.«ipNexusBp».int co) with
      | none => f.run args g prev
      | some (_, grossTax) =>
        let st := "IRO (Cap. 112) s. 14 (5), s. 40AY, Schedule 17FD ss. 3 (3), 4, 10, 12 (Ord. 17 of 2024): 5 % concessionary rate on eligible IP income × R&D fraction, 16.5 % (Sch. 8) on remainder"
        let ch0 := charge .cit "Profits tax (corporations)" (Corporate.cit.beforeLosses g.company)
          (fun _ => t) (fun _ => grossTax) (statute := st)
        [Corporate.sch43 g ch0] ++ Corporate.wht.charges g.company ++ Corporate.royaltyCharges g }

def wrapModel (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map wrapFam }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrapModel d.base, years := d.years.map wrapModel }

end CnhkGlobal.SharedWiring
