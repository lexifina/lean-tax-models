import BsGlobal.Pit
import TaxKernel.WellFormed

/-!
# The Bahamas 2025: employer National Insurance (2200)

Source: National Insurance (Contributions) (Amendment) Regulations, 2024 (S.I. 37 of 2024, in force 1 July 2024; the 1.x
builder's copy `world/B15-no-pit/bs/law/nic_regs_amend_2024.pdf`): Fifth Schedule "Employed persons ... Basic wages 3.9
[employed person] 5.9 [employer] 9.8 [total]"; reg. 23 (1A): an increase "of one and one half percent ... shared
equally between the employer and employed person commencing the 1st day of July 2024": employer 5.9 + 0.75 = 6.65 %.
Ceiling: 2025 fix (builder B15, 2026-11-23, FINDINGS BS 2025-FIX-1): $3,510 a month, the biennial adjustment of July 2024
under reg. 52 (every second July); the National Insurance Board Contributions page publishes $810 weekly effective July 2024, equivalent to $3,510 monthly under the 52-week annual model, not the last printed $2,600.
Grade B.
-/

namespace BsGlobal.Social
open TaxKernel TaxKernel.Global AmerCommon BsGlobal

def ni : Contribution := Contribution.flatCapped "National Insurance (employer)" 665 (3510 * 12)

-- provenance: property (well-formedness of the parameter record)
theorem ni_valid : TaxKernel.Contribution.wf ni = true := by decide
def sscBase : Family := employerFamily "2200 National Insurance employer" [ni] "NI (Contributions) Regs Fifth Schedule (S.I. 37/2024) 5.9 % + reg. 23 (1A) 0.75 % = 6.65 %; ceiling $810 weekly effective July 2024 (National Insurance Board Contributions page; $42,120 annual equivalent under reg. 52)"

/-! S.I. 37/2024 Fifth Schedule lists two separate employed-person
categories at age 65 and over, distinguished by retirement-benefit receipt.
The household input lacks that fact. Preserve adult positions and other fields,
but omit their wages from the ordinary employer calculation.
Regulation 23(1)(d) also has a separate age-60-to-64 class for a retirement-benefit
recipient earning no more than half the ceiling. The household has no benefit
status. For evenly spread wages, the published $810 weekly ceiling effective
July 2024 makes the 2025 half-ceiling equivalent $21,060 annually; leave this
ambiguous group uncomputed. -/
/-! Regulation 23(1) assesses each employed person for each contribution
week. Company aggregate payroll and headcount do not identify each wage base,
age or retirement-benefit class; leave that employer amount uncomputed. -/
def sscF : Family :=
  { sscBase with run := fun a g p =>
      if g.entity == .company then [] else
        let eligibleAdults := g.household.adults.map (fun adult =>
          if adult.age >= 65 ||
              (adult.age >= 60 && adult.wages > 0 && adult.wages <= 21060)
          then { adult with wages := 0 } else adult)
        let eligibleHousehold := { g.household with adults := eligibleAdults }
        sscBase.run a ({ g with household := eligibleHousehold }) p }

def families : List Family := [sscF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (when (g.entity == .company && g.company.payroll > 0) "Company employer National Insurance is not computed: regulation 23(1) assesses each employed person and contribution week; aggregate payroll and headcount lack individual wage bases, ages and retirement-benefit status") ++
  (when (g.household.adults.any (·.wages > 0)) "employer NI 6.65 % to the $810 weekly ceiling effective July 2024 (National Insurance Board Contributions page; $42,120 annual equivalent); employed persons 65 and over have separate retirement-benefit-dependent rates; their household employer contribution is not computed without that status") ++
  (when (g.household.adults.any (fun a => a.age >= 60 && a.age < 65 && a.wages > 0 && a.wages <= 21060)) "National Insurance employee and employer contributions for an employed person aged 60–64 earning at most half the published July 2024 wage ceiling depend on retirement-benefit receipt; household amounts are not computed without that status")

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ni.amount 20000 == 1330
-- 2025 fix: above the old printed ceiling ($2,600 a month: 2,074) the employer pays 6.65 % of 42,120 = 2,800
#guard ni.amount 100000 == 2800

-- provenance: statute (NI (Contributions) Regs Fifth Schedule (S.I. 37/2024) 5.9 % + reg. 23 (1A) 0.75 % = 6.65 % employer; 65+ and the reg. 23(1)(d) 60-64 class at or below 810*52/2 = 21060 left out)
-- age 60, 21061: 21061*665/10000 = 1400.56 -> 1400; age 60, 21060: excluded; age 65, 30000: excluded; age 59, 21060: 1400.49 -> 1400
#guard (sscF.run [] { id := "t", household := { id := "t", adults := [{ age := 60, wages := 21061 }] } } []).map (·.due) == [1400]
#guard (sscF.run [] { id := "t", household := { id := "t", adults := [{ age := 60, wages := 21060 }] } } []).map (·.due) == []
#guard (sscF.run [] { id := "t", household := { id := "t", adults := [{ age := 59, wages := 21060 }] } } []).map (·.due) == [1400]
#guard (sscF.run [] { id := "t", household := { id := "t", adults := [{ age := 65, wages := 30000 }] } } []).map (·.due) == []
#guard (unsupported [] { id := "t", household := { id := "t", adults := [{ age := 64, wages := 21060 }] } }).length == 2
#guard (unsupported [] { id := "t", household := { id := "t", adults := [{ age := 65, wages := 21060 }] } }).length == 1
#guard (unsupported [] { id := "t", household := { id := "t", adults := [{ age := 59, wages := 21060 }] } }).length == 1

end BsGlobal.Social
