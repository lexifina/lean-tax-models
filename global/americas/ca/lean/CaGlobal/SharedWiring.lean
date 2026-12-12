import CaGlobal.EmploymentBenefits
import CaGlobal.Shared.LegalFacts
import CaGlobal.Shared.StatutoryOps
import CaGlobal.Y2026.Corporate
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Canada: shared-interface company readers (`CaGlobal.SharedWiring`)

* `company.associatedCompanies`: Income Tax Act (R.S.C., 1985, c. 1 (5th Supp.)) s. 125 (1), (1.1), (2), (3) and
  Taxation Act, 2007 (S.O. 2007, c. 11, Sched. A) s. 31 (1), (4), (5). A Canadian-controlled private corporation
  (`flags` containing `"ccpc"`) shares the $500,000 annual business limit equally across the `1 + n` associated
  CCPCs (`$500,000 / (1 + associatedCompanies)`). Non-CCPCs pay the general rate from $0 and are unaffected.
-/

namespace CaGlobal.SharedWiring
open Lean TaxKernel TaxKernel.Global CaGlobal

def coJson (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name

def hasField (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok .null => false | .ok _ => true | .error _ => false

def sbdClawbackCharges (year : Nat) (g : CanonGlobal) : List Charge :=
  if g.entity != .company then [] else
  let co := coJson g
  if !hasField co "associatedCompanies" then [] else
  let n := pos (TaxKernel.K.«associatedCompanies@count».int co)
  if n == 0 || !Corporate.isCcpc g.company then [] else
  let k := 1 + n
  let lim := 500000 / k
  let t := pos (g.company.profit + g.company.addBacks - g.company.exemptIncome)
  let base500 := min t 500000
  let baseLim := min t lim
  if base500 ≤ baseLim then [] else
  -- Federal: 15 % general rate vs 9 % SBD rate (600 bp on the lost business limit)
  let fedWith500 := divR .down (900 * base500 + 1500 * pos (t - 500000)) BP
  let fedWithLim := divR .down (900 * baseLim + 1500 * pos (t - lim)) BP
  let dFed := fedWithLim - fedWith500
  -- Ontario: 2025 uses 8.3 % SBD (3.2 % small business vs 11.5 % general); 2026 prorates 8.3 % (181 d) / 9.3 % (184 d)
  let dOnt :=
    if year ≥ 2026 then
      let bpd := Y2026.Corporate.sbdBpDays26
      divR .down (1150 * 365 * t - bpd * baseLim) (365 * BP)
        - divR .down (1150 * 365 * t - bpd * base500) (365 * BP)
    else
      divR .down (320 * baseLim + 1150 * pos (t - lim)) BP
        - divR .down (320 * base500 + 1150 * pos (t - 500000)) BP
  let fedCh := if dFed == 0 then [] else
    [flatCharge .cit "Federal small business limit shared with associated corporations" dFed
      (base := base500 - baseLim)
      (statute := "ITA s. 125 (1), (2), (3): $500,000 business limit shared among associated CCPCs (19 % small business deduction reduced to 1 + associatedCompanies share)")]
  let ontCh := if dOnt == 0 then [] else
    [flatCharge .cit "Ontario small business limit shared with associated corporations" dOnt
      (level := .state) (base := base500 - baseLim)
      (statute := if year ≥ 2026 then
        "Taxation Act, 2007 (Ont.) s. 31 (1), (4), (5); S.O. 2026, c. 2, Sched. 15, s. 2: Ontario business limit linked to federal ITA s. 125 (2)-(3) shared limit (prorated 8.804 % SBD in 2026)"
      else
        "Taxation Act, 2007 (Ont.) s. 31 (1), (4), (5): Ontario business limit linked to federal ITA s. 125 (2)-(3) shared limit (8.3 % SBD in 2025)")]
  fedCh ++ ontCh

def wrapYear (year : Nat) (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++ [
      { name := "1200 associated corporations business limit (ITA s. 125)",
        covers := [],
        run := fun _ g _ => sbdClawbackCharges year g }
    ] }

def dated (d : DatedModel) : DatedModel :=
  { d with
    base := wrapYear 2025 d.base,
    years := d.years.map (fun m => wrapYear (m.year.toNat?.getD 2026) m) }

end CaGlobal.SharedWiring
