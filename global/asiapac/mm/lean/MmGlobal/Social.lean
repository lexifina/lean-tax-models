import MmGlobal.Pit
import MmGlobal.FamilyIds

/-!
# Myanmar 2025: employer social security contribution (2200)
Secondary-source sweep, grade B (guide facts, the Social Security Law 2012 and its notifications not read):
PwC Worldwide Tax Summaries, Myanmar, Individual - Other taxes, last reviewed 3 June 2025 (an archived copy 2025-11-08, asiapac/mm/law/pwc_mm_indother_wb20251108.txt), section on social security: the employer pays 3 % and the employee 2 % of wages; since 1 April 2014 the
employer's part is at most MMK 9,000 a month, i.e. 3 % of a MMK 300,000 monthly wage (MMK 3,600,000 a year).
The scheme covers employers with more than five workers: the input does not give the employer's headcount, so every wage
earner is charged (flagged).
-/

namespace MmGlobal.Social
open TaxKernel TaxKernel.Global

def fam0 : Family :=
  { name := "2200 employer social contributions", id := some MmGlobal.FamilyIds.fam2200EmployerSocialContributions, covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "Social security contribution (employer 3 %, wage base capped at MMK 300,000 a month)" a.wages (fun w => min (pos w) 3600000) (fun b => divR .down (300 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Social Security Law 2012 (not read); rate and MMK 9,000 monthly maximum from PwC Worldwide Tax Summaries, Myanmar, Individual - Other taxes, last reviewed 3 June 2025 (an archived copy 2025-11-08, asiapac/mm/law/pwc_mm_indother_wb20251108.txt)")) }

def families : List Family := [fam0]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.household.adults.any (fun a => a.wages > 0) then ["2200 Myanmar social security: applies to employers with more than five workers; the employer's size is not an input, so every wage is charged (B, PwC 2025)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ age := 40, wages := 2400000 }] } } []).map (·.due) == [72000]
#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ age := 40, wages := 6000000 }] } } []).map (·.due) == [108000]


/-- Social Security Law 2012 (Pyidaungsu Hluttaw Law No. 15/2012, effective 1 April 2014) ss. 11(a)-(b), 15(a), 17, 18, 50;
Social Security Rules (Ministry of Labour Notification No. 41/2014) Rules 54(a), 55(a)(i)
("two per cent by the employer and two per cent by the worker, totally four per cent"), 56(a), 58(a), 59(a)
("one per cent of the wages or income obtained by the insured person in a month as the basic contribution").
Official wage ceiling MMK 300,000/month = MMK 3,600,000/year; employer cap MMK 9,000/month = MMK 108,000/year
(MOL post mol.gov.mm/?p=38850, 2024-01-03: "အများဆုံးလုပ်ခလစာ (၃)သိန်း အထိ သတ်မှတ်ထားပြီး ... အလုပ်ရှင်မှ ၃ % အတွက် ၉,၀၀၀ ကျပ်";
active in FY 2026-27 per MOL aggregate receipts, no ceiling revision published).
Conditions: establishment with >= 5 workers in covered townships (not an input; assumed covered for resident wage earners);
initial registration age <= 60 and standard 1 % employment injury rate (not inputs; standard 3 % total applied). -/
def fam26 : Family :=
  { name := "2200 employer social contributions", id := some MmGlobal.FamilyIds.fam2200EmployerSocialContributions, covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company || MmTax.nonresidentUncomputed g.household then [] else
      ((g.household.adults.zipIdx.filter fun (a, i) => a.wages > 0 && !MmTax.adultNonresident g.household i).map fun (a, k) =>
        charge .sscEmployer "Social security contribution (employer 3 %, wage base capped at MMK 300,000 a month)"
          a.wages (fun w => min (pos w) 3600000) (fun b => divR .down (300 * b) BP)
          (event := s!"adult {k + 1}") (level := .social) (bearer := .employer)
          (statute := "Social Security Law 2012 (Law 15/2012) ss. 11(a), 15(a), 17, 18, 50; Social Security Rules (Notification 41/2014) Rules 54(a), 55(a)(i) (2 % health & social care), 56(a), 58(a), 59(a) (1 % employment injury); MOL official ceiling MMK 300,000/month = MMK 3,600,000/year (max MMK 9,000/month, mol.gov.mm/?p=38850; FY 2026-27 MOL aggregate receipts)")) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam26.run [] { id := "t", household := { id := "t", adults := [{ age := 40, wages := 2400000 }] } } []).map (·.due) == [72000]
#guard (fam26.run [] { id := "t", household := { id := "t", adults := [{ age := 40, wages := 4800000 }] } } []).map (·.due) == [108000]

end MmGlobal.Social
