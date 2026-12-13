import KrGlobal.Corporate
import TaxKernel.WellFormed
import KrGlobal.FamilyIds
import KrGlobal.ChargeIds

/-!
# Korea 2026: 1200 법인세 and 법인지방소득세

Sources: `y2026/research/kr.json` (law.go.kr versions in force 2025-07-01 and 2026-07-01).
* **법인세법 제55조 ①** as amended 2025-12-23, business years from 2026: 10 % to 200 m won, 20 % to 20 bn, 22 % to
  300 bn, 25 % above (cumulative 20 m at 200 m, 3.98 bn at 20 bn, 65.6 bn at 300 bn).
* **지방세법 제103조의20 ①** as amended 2025-12-31: 1.0 / 2.0 / 2.2 / 2.5 %, same brackets.
* **Withholding on payments to non-residents** (법인세법 제98조 ①): no 2025-26 amendment (version in force 2026-11-22;
  research reviewer H errata, A): the 2025 `wht` charged, its statute citing 2026 (builder 4).
-/

namespace KrGlobal.Y2026.Corporate
open TaxKernel TaxKernel.Global KrGlobal.Corporate

-- Y2026: 법인세법 제55조 ① (2025-12-23 amendment, business years from 2026): 10 / 20 / 22 / 25 %
def cit : CorpRegime :=
  { KrGlobal.Corporate.cit with
    sched := Schedule.ofList [(0, 1000), (200000000, 2000), (20000000000, 2200), (300000000000, 2500)] }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

def citStatute : String := "법인세법 제55조 ① 1. as amended 2025-12-23 (business years from 2026: 10 / 20 / 22 / 25 %)"

-- Y2026: 지방세법 제103조의20 ① (amended 2025-12-31): 1.0 / 2.0 / 2.2 / 2.5 %
def localIncome (co : Company) : Charge :=
  let b := cit.taxableProfit co
  charge .cit "법인지방소득세 (local income tax)" (chargeId := some KrGlobal.ChargeIds.localIncomeTax) b id
    (fun x => (Schedule.ofList [(0, 100), (200000000, 200), (20000000000, 220), (300000000000, 250)]).tax {} x)
    (level := .local) (statute := "지방세법 제103조의20 ① as amended 2025-12-31 (1.0 / 2.0 / 2.2 / 2.5 %)")

def whtEvidence26 : String :=
  "; 2026: unchanged (법인세법 제98조 ① has no 2025-26 amendment in the version in force 2026-11-22; research reviewer H, A)"

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", id := some KrGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding, covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       [cit.citCharge g.company citStatute]
       ++ (whtCharges g).map (fun ch => { ch with statute := ch.statute ++ whtEvidence26 })
       ++ [localIncome g.company] }]

def unsupported (args : List String) (g : CanonGlobal) : List String :=
  KrGlobal.Corporate.unsupported args g

-- 2026: 200 m won: 20 m (2025: 18 m); 20 bn: 20 m + 20 % × 19.8 bn = 3.98 bn (2025: 3.78 bn)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit.sched.tax {} 200000000 == 20000000
#guard KrGlobal.Corporate.cit.sched.tax {} 200000000 == 18000000
#guard cit.sched.tax {} 20000000000 == 3980000000
#guard cit.sched.tax {} 300000000000 == 65580000000
#guard (localIncome { profit := 200000000 }).due == 2000000

-- non-resident withholding as in 2025 (20 % on dividends and royalties)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard wht.amount { kind := .dividend, amount := 1000 } == 200
#guard wht.amount { kind := .royalty, amount := 1000 } == 200
end KrGlobal.Y2026.Corporate
