import TaxKernel.Global2

/-!
# NG 5: Sector levies on company profit (NITDA, NASENI, Police Trust Fund) (6000), generated (2026-11-23)

Kind `flat_on_base`, input `company`.
2025: 2025: Deloitte Nigeria Highlights 2025 (January 2025): IT (NITDA) levy 1 % of pre-tax profit on telecommunications, cyber, insurance, pension companies, banks and other financial institutions with turnover of NGN 100 million or more; Police trust fund levy 0.005 % of net profits of companies (for six years from 2019); NASENI levy 0.25 % of pre-tax profit of companies with turnover of NGN 100 million or more in banking, mobile telecommunications, ICT, aviation, maritime, oil and gas. 2026: the Nigeria Tax Act 2025 deletes the NITDA and NASENI levies (s. 196 (4), (6)) and folds them into the 4 % development levy of s. 59 (a separate charge), in force 1.1.2026 (earlier pointer).
2026: 2025: Deloitte Nigeria Highlights 2025 (January 2025): IT (NITDA) levy 1 % of pre-tax profit on telecommunications, cyber, insurance, pension companies, banks and other financial institutions with turnover of NGN 100 million or more; Police trust fund levy 0.005 % of net profits of companies (for six years from 2019); NASENI levy 0.25 % of pre-tax profit of companies with turnover of NGN 100 million or more in banking, mobile telecommunications, ICT, aviation, maritime, oil and gas. 2026: the Nigeria Tax Act 2025 deletes the NITDA and NASENI levies (s. 196 (4), (6)) and folds them into the 4 % development levy of s. 59 (a separate charge), in force 1.1.2026 (earlier pointer).
Parameters:
* NITDA (IT) levy, rate on pre-tax profit (listed sectors, turnover >= NGN 100 m): 1 (2025) -> None (2026, from 2026-01-01); NITDA Act 2007 s. 12; repealed by Nigeria Tax Act 2025 s. 196 (4), (6) (deletions) and s. 59 (development levy 4 %), from 1.1.2026
* NASENI levy, rate on pre-tax profit (listed sectors, turnover >= NGN 100 m): 0.25 (2025) -> None (2026, from 2026-01-01); NASENI Act 2023; repealed by Nigeria Tax Act 2025 s. 196 (4), (6) (deletions) and s. 59 (development levy 4 %), from 1.1.2026
* Police trust fund levy, rate on net profit: 0.005 (2025) -> None (2026, from 2026-01-01); Nigeria Police Trust Fund (Establishment) Act 2019 s. 4 (six years from 2019); Nigeria Tax Act 2025 s. 196 (4), (6) (deletions) and s. 59 (development levy 4 %), from 1.1.2026

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The inherited guards are compatibility examples from the earlier generator. Independent statute-based controls are recorded in NASENI_BASE.md.
-/

/- Owner NG correction generated from R4/specs/pkgs/ng.json by
Finance Act2021 s37, CapN3 s20(2)(b).
Base3 is accounts profit before tax; tax add-backs, exempt income and losses
do not alter it. Generic telecom does not establish the statutory mobile
telecommunication condition: that scope is listed as not computed. Explicit
mobileTelecom, maritime and oilAndGas sector strings declare the named activity.
The existing 2021 rate/threshold are carried to 2025; later amendments unread.
The 2026 list stays empty under NTA2025 LIRS197(6)/NASS196(6).
The inherited header describes the earlier generator; NASENI operative source
and conditions are superseded by NASENI_BASE.md. -/

/- NG NITDA input materialized
NITDA Act2007 s12(2)(a), Third Schedule: accounts profit before tax, turnover
N100000000 and above, listed companies. All telecom and GSM are in scope,
unlike the separate NASENI mobile-only provision. Paid contribution deduction
is not inferred from this computed charge. Earlier amendments/current2025
history unread; 2026 rate deleted by NTA LIRS197(4)/NASS196(4).
Operative source/conditions/hash: NITDA_BASE.md. -/

namespace NgGlobal.F3Company5
open TaxKernel TaxKernel.Global

def name : String := "6000 Sector levies on company profit (NITDA, NASENI, Police Trust Fund) (F3)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

structure CLevy where
  name : String
  oecd : Oecd
  base : Nat
  rate : PropRate
  flags : List String := []
  notFlags : List String := []
  minTurnover : Int := -1
  sectors : List String := []
  statute : String := ""

def baseOf (l : CLevy) (co : Company) : Int :=
  if l.base == 3 then pos co.profit else if l.base == 0 then pos (co.profit + co.addBacks - co.exemptIncome) else if l.base == 1 then co.turnover else co.payroll

-- NITDA Act 2007 s. 12(2)(a) & Third Sch.; NASENI Act Cap. N3 s. 20(2)(b) (FA 2021 s. 37): also reads typedFacts activityKind on company when sector is absent.
def sectorsOrActivity (g : CanonGlobal) : Option (List String) :=
  match companySectors g with
  | some ss => some ss
  | none =>
    let cj := match g.raw.getObjVal? "company" with | .ok j => j | _ => Lean.Json.null
    let ak := let s := strField cj "activityKind"; if s.isEmpty then strField g.raw "activityKind" else s
    if ak.isEmpty then none else some [ak]

/-- `some true`: the levy applies; `some false`: not; `none`: the sector decides and `company.sector` / `activityKind` is not given. -/
def holds (l : CLevy) (g : CanonGlobal) : Option Bool :=
  if !(l.flags.all g.company.flags.contains) || l.notFlags.any g.company.flags.contains || (0 ≤ l.minTurnover && g.company.turnover < l.minTurnover) then some false
  else if l.sectors.isEmpty then some true
  else match sectorsOrActivity g with
    | none => none
    | some ss =>
      if ss.any l.sectors.contains then some true
      else if l.base == 3 && ss.contains "telecom" then none
      else some false

def levies25 : List CLevy :=
  [{ name := "NITDA levy (1 % of profit before tax)", oecd := .other, base := 3, rate := { bands := [{ rateNum := 1 }], rateDen := 100 }, sectors := ["telecom", "mobileTelecom", "cyber", "internetProvider", "insurer", "pension", "bank", "financial"], minTurnover := 100000000, statute := "2025 carried rule: NITDA Act2007 No28 s12(2)(a) and Third Schedule: one percent of profit before tax; annual turnover N100,000,000 and above; GSM/all telecom, cyber/internet providers, pension companies, banks/financial institutions, insurers. Accounts PBT only; figures read for2007, later2025amendments unread. Paid contribution tax deduction requires actual payment and is not inferred. 2026 rate deleted by NTA2025 LIRS197(4)/NASS196(4). Official agency reprint URL/version/hash/conditions" },
   { name := "NASENI levy (0.25 % of profit before tax)", oecd := .other, base := 3, rate := { bands := [{ rateNum := 1 }], rateDen := 400 }, sectors := ["bank", "mobileTelecom", "ict", "aviation", "shipping", "maritime", "petroleum", "oilAndGas"], minTurnover := 100000000, statute := "2025 carried rule: NASENI Act CapN3 s20(2)(b), substituted by Finance Act2021 s37 (Gazette18January2022): levy on profit before tax of commercial companies and firms; 0.25%; turnover N100,000,000 and above; banking, mobile telecommunication, ICT, aviation, maritime, oil and gas. Accounts PBT only; generic telecom scope not computed. Figures read for commencement31December2021, carried to2025; later amendments unread. 2026 rate/collection deleted by NTA2025 LIRS197(6)/NASS196(6). Official URL/version/hash/conditions" },
   { name := "Police Trust Fund levy (0.005 % of net profit)", oecd := .other, base := 0, rate := { bands := [{ rateNum := 1 }], rateDen := 20000 }, statute := "Nigeria Police Trust Fund (Establishment) Act 2019 s. 4: 0.005 % of net profit; deleted by Nigeria Tax Act 2025 s. 196 (4), (6) from 1.1.2026" }]

def levies26 : List CLevy :=
  []

def wht25 : Wht := { name := "", rules := [] }
def wht26 : Wht := { name := "", rules := [] }

def leviesOf (ls : List CLevy) (g : CanonGlobal) : List Charge :=
  if g.entity != .company then [] else
  ls.filterMap fun l =>
    if holds l g == some true && 0 < baseOf l g.company then
      some (charge l.oecd l.name (baseOf l g.company) (fun _ => baseOf l g.company) (fun v => l.rate.due v) (event := "year") (statute := l.statute))
    else none

/-- Withholding only for the payments a rule takes; the others are left to the kernel's unread-payment listing (incomplete). -/
def whtOf (w : Wht) (g : CanonGlobal) : List Charge :=
  if g.entity != .company then [] else
  (g.company.paymentsAbroad.zipIdx.filter fun (p, _) => (w.ruleFor p).isSome).map fun (p, i) => w.chargeOf p i

def charges (ls : List CLevy) (w : Wht) (g : CanonGlobal) : List Charge := leviesOf ls g ++ whtOf w g

/-- A sector test that cannot be decided, and a turnover test without turnover, are listed, never charged 0. -/
def notesOf (ls : List CLevy) (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ls.flatMap fun l =>
    (if holds l g == none && l.base == 3 && (sectorsOrActivity g).isSome then
      [l.oecd.code ++ " " ++ l.name ++ ": generic telecom does not establish mobile telecommunication scope; give the mobileTelecom sector when applicable (not computed, incomplete)"]
    else if holds l g == none then [l.oecd.code ++ " " ++ l.name ++ ": the sector decides the levy and \"company.sector\" is not given (not computed, incomplete)"] else [])
    ++ (if 0 ≤ l.minTurnover && g.company.turnover == 0 && 0 < baseOf l g.company then [l.oecd.code ++ " " ++ l.name ++ ": a turnover test applies and turnover is not given (not charged, incomplete)"] else [])
    ++ (if l.base == 0 && 0 < g.company.lossesForward then [l.oecd.code ++ " " ++ l.name ++ ": losses brought forward are not applied to the base (not modelled)"] else [])

def family25 : Family := { name := name, covers := [.other], run := fun _ g _ => charges levies25 wht25 g }
def family26 : Family := { name := name, covers := [.other], run := fun _ g _ => charges levies26 wht26 g }
def notes25 (g : CanonGlobal) : List String := notesOf levies25 g
def notes26 (g : CanonGlobal) : List String := notesOf levies26 g

#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":100000000,\"payroll\":400000,\"sector\":\"telecom\"}}") == [10000, 50]
#guard (notes25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":100000000,\"flags\":[]}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":100000000,\"payroll\":400000,\"sector\":\"bank\"}}") == [10000, 2500, 50]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":100000000,\"payroll\":400000,\"activityKind\":\"bank\"}}") == [10000, 2500, 50]
#guard (notes25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":100000000,\"flags\":[]}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":5000000,\"payroll\":400000}}") == [50]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{}}") == []
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{}}") == []
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":100000}]}}") == []

end NgGlobal.F3Company5
