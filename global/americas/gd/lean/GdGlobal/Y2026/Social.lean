import GdGlobal.Social
import GdGlobal.Y2026.Pit.Basic
import GdGlobal.Consumption
import GdGlobal.Corporate
import GdGlobal.Transfers
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Grenada 2026: employer National Insurance (2200; builder B15)

National Insurance (Collection of Contributions) Regulations (Cap. 205) Schedule as amended by S.R.O. 43 of 2023, Part I
(the employer's rows) row "January 1, 2026: 7.25 %" (7 % in 2025) for ages 16 to 59; the principal
Schedule Part I retains 1 % to $5,000 a month for employees under 16 or age 60 and above; maximum insurable
earnings $5,200 a month (Part III) unchanged. Collection Regulations Cap. 205
regulation 4(1) requires a contribution “in respect of each weekly or monthly period”
on “the wages or earnings paid to the employee”. One annual company payroll total
does not establish those individual bases or age classes. Official Cap. 205:
https://laws.gov.gd/index.php/chapters/n-203-216/1319-cap205-national-insurance-act/download,
held PDF SHA-256 78d91048fb5607b91d4e53bcd8002482bffd483ebd473f790aac04e49d49294f.
No NI S.R.O. in the complete 2024-25 lists on laws.gov.gd (research gd 15,
reviewer R16, B: the 2026 S.R.O. list was still empty, so a 2026 order changing the schedule would not be seen).
-/

namespace GdGlobal.Y2026.Social
open TaxKernel TaxKernel.Global AmerCommon GdGlobal

def ni26 : Contribution := Contribution.flatCapped "National Insurance (employer)" 725 (5200 * 12)

-- provenance: property (well-formedness of the parameter record)
theorem ni26_valid : TaxKernel.Contribution.wf ni26 = true := by decide
def mainStatute26 : String := "NI (Collection of Contributions) Regs Cap. 205 Sched. Part I (S.R.O. 43/2023): 7.25 % from 1 Jan 2026 to $5,200 a month (Part III)"
def standardF26 : Family := employerFamily "2200 National Insurance employer" [ni26] mainStatute26
def sscRun26 (args : List String) (g : CanonGlobal) (prior : List Charge) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter fun (a, i) =>
    a.wages > 0 && boolField ((TaxKernel.K.«adults».arr g.household.raw).getD i Lean.Json.null) "resident" true).map fun (a, i) =>
    let c := if a.age < 16 then GdGlobal.Social.niOuterAge else if a.age < 60 then ni26 else GdGlobal.Social.niOuterAge
    let s := if a.age < 16 then GdGlobal.Social.outerAgeStatute else if a.age < 60 then mainStatute26 else GdGlobal.Social.outerAgeStatute
    charge .sscEmployer c.name a.wages id (fun b => c.amount b)
      (event := s!"adult {i + 1}") (level := .social) (bearer := .employer) (statute := s)
/-- S.R.O. 21/2023 regs. 6–9 and Sch. II: 13.5% in 2026, with the shared annual maximum. -/
def selfNIRun26 (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  g.household.adults.zipIdx.filterMap fun (a, i) =>
    let rawAdult := (TaxKernel.K.«adults».arr g.household.raw).getD i Lean.Json.null
    if a.selfEmployment > 0 && a.age > 16 && a.age < 60 && TaxKernel.K.«resident».bool rawAdult true then
      let wagePaid := (GdTax26.person a).ni + ni26.amount a.wages
      some (charge .sscSelf "National Insurance (self-employed)" (pos a.selfEmployment)
        (fun b => min (pos b) (5200 * 12))
        (fun b => min (divR .down (1350 * b) 10000) (pos (8424 - wagePaid)))
        (event := s!"adult {i + 1}") (level := .social) (bearer := .entity)
        (statute := "NI (Self-Employed Persons) Regs S.R.O. 21/2023 regs. 6–9, Sch. II; Collection Regs S.R.O. 43/2023 Parts I–III: 13.5% in 2026, annual maximum XCD 8,424 across employment and self-employment"))
    else none

def sscF26 : Family := { standardF26 with covers := [.sscEmployer, .sscSelf], run := fun args g prior => sscRun26 args g prior ++ selfNIRun26 g }

def families : List Family := [sscF26]

def notes26 (g : CanonGlobal) : List String :=
  when (g.entity == .company && g.company.payroll > 0) "company employer National Insurance on annual aggregate payroll not computed: Collection Regulations Cap. 205 reg. 4(1) requires wages by employee and pay period, and S.R.O. 43/2023 Parts I and III require each employee age class and period maximum"
  ++ when (g.household.adults.any fun a => a.selfEmployment > 0) "self-employed NI: annual net trade profit treated as current-year insurable earnings; ordinary Grenada residence assumed for resident household input; adult resident=false leaves the condition uncomputed"
  ++ GdGlobal.Social.age16SelfEmploymentUnsupported g
  ++ GdGlobal.Social.nonresidentPITUnsupported g
  ++ GdGlobal.Social.nonresidentNIUnsupported g
  ++ GdGlobal.Consumption.waterUnsupported g
  ++ GdGlobal.Consumption.foodUnsupported g
  ++ GdGlobal.Consumption.electricityUnsupported g
  ++ GdGlobal.Consumption.beverageUnsupported g
  ++ GdGlobal.Consumption.transportUnsupported g
  ++ GdGlobal.Consumption.fuelUnsupported g
  ++ GdGlobal.Consumption.gasUnsupported g
  ++ GdGlobal.Consumption.unknownGoodUnsupported g
  ++ GdGlobal.Consumption.propertyUnsupported g
  ++ GdGlobal.Consumption.serviceUnsupported g
  ++ GdGlobal.Consumption.financialUnsupported g
  ++ GdGlobal.Consumption.exciseUnsupported g
  ++ GdGlobal.Corporate.serviceUnsupported g
  ++ GdGlobal.Corporate.paymentClassUnsupported g
  ++ GdGlobal.Corporate.lossUnsupported g
  ++ GdGlobal.Corporate.waiverStatusUnsupported g
  ++ GdGlobal.Transfers.annualStampUnsupported g

-- the changed rate, 2026 and 2025: wages 50,000: 3,625 vs 3,500; above the ceiling (62,400 a year): 4,524 vs 4,368
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ni26.amount 50000 == 3625
#guard GdGlobal.Social.ni.amount 50000 == 3500
#guard ni26.amount 100000 == 4524
#guard GdGlobal.Social.ni.amount 100000 == 4368

end GdGlobal.Y2026.Social
