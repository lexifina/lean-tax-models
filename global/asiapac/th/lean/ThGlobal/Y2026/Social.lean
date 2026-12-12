import ThGlobal.Social

/-! # Thailand 2026: employer social security (2200)

The Ministerial Regulation of B.E. 2568 on the contribution wage base (listed on sso.go.th; research th.json entry 10,
values from secondary sources: B) replaces กฎกระทรวง ฉบับที่ 7 (พ.ศ. 2538) from 1 January 2026: wages between 1,650 and
17,500 baht a month (15,000 before; 20,000 from 2029, 23,000 from 2032). The employer rate 5 % (Social Security Act
B.E. 2533 s. 46-47) was not re-read and is kept. The cap is 12 x 17,500 = 210,000 baht a year; the floor is not applied.
The 2026 base/rate instrument remains unread; the 2025 monthly correction in TH09 is not carried
into this separate module. Both-year preservation checks: owners/TH/TH09_SOURCE_REVIEW.md. Workmen's Compensation Fund: not modelled, as in 2025. Builder 3. -/

namespace ThGlobal.Y2026.Social
open TaxKernel TaxKernel.Global

/-- Social Security Act ss.33,46, both2025/2026: insured employee minimum age15;
"ให้ลูกจ้างซึ่งมีอายุไม่ต่ำกว่าสิบห้าปีบริบูรณ์". Existing insured status
after60 is retained under s.33 paragraph2. Held OCS/version/hash: owners/TH/FIXES.md TH07.
No change to rates, wage bases or other contribution schemes. -/
def fam26 : Family :=
  { ThGlobal.Social.fam0 with
    run := fun _ g _ => if ThGlobal.Social.section4Excluded g || g.entity == .company then [] else
      ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0 && a.age >= 15).map fun (a, k) =>
        charge .sscEmployer "Social security (employer 5 %)" a.wages (fun w => min (pos w) 210000)
          (fun b => divR .down (500 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer)
          (statute := "Social Security Act B.E. 2533 s. 46-47 (5 %, not re-read for 2026); wage base 1,650-17,500 baht a month from 2026-01-01 (Ministerial Regulation B.E. 2568, sso.go.th: B)")) }

def families26 : List Family := [fam26]

/- 600,000 baht of wages: 5 % x 210,000 = 10,500 in 2026; 5 % x 180,000 = 9,000 in 2025. 150,000 (12,500 a month,
below both caps): 7,500 in both years. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam26.run [] { id := "t", household := { id := "t", adults := [{ wages := 600000 }] } } []).map (·.due) == [10500]
#guard (ThGlobal.Social.fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 600000 }] } } []).map (·.due) == [9000]
#guard (fam26.run [] { id := "t", household := { id := "t", adults := [{ wages := 150000 }] } } []).map (·.due) == [7500]
#guard (ThGlobal.Social.fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 150000 }] } } []).map (·.due) == [7500]

end ThGlobal.Y2026.Social
