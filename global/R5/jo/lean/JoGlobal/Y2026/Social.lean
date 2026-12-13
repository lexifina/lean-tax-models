import JoGlobal.Social

/-! # Jordan 2026: employer social security contributions (2200)

Social Security Law 1/2014 art. 20 (ب): the employer contribution (14.25 %, or the Regulation 45/2024 reduced rate, as
in 2025) is charged on wages up to the indexed ceiling, 3,733 JOD a month for 2026 (SSC announcement; research jo.json
entry 2, a reviewer: annual 44,796, was 44,016). Original Arabic physicalpages35/45/49/55 nowvisuallyread byownjo;correctarticle references24(a)/42(a)(1),ratesunchanged2025/2026 (sourceURL/hash inJoGlobal.Social). Builder 3 (fifth session). -/

namespace JoGlobal.Y2026
open TaxKernel TaxKernel.Global JoGlobal

def joCap26 : Int := 12 * 3733

def social26 : Family :=
  { name := "2200 social security (employer)", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, i) =>
        charge .sscEmployer "اشتراكات الضمان الاجتماعي (المنشأة)" a.wages (fun w => min (pos w) joCap26)
          (fun b => divR .down (joRate g a i * b) BP)
          (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
          (statute := if joRate g a i == 1425 then
              "SSL 1/2014 (to Law 11/2023; SSC Arabic consolidation to2023-04-16) art. 59(a)(1) 11 %, 24(a) 2 %, 42(a)(1) 0.75 %, 48(a) 0.5 %; ceiling 3,733 a month (2026, SSC announcement)"
            else "SSL 1/2014 art. 59(a)(1), 59(c); Regulation 45/2024 art. 3-4 (old-age 11 % reduced 40 % small / 20 % medium firm, insured under 30); 24(a), 42(a)(1), 48(a); ceiling 3,733 a month (2026)") }

def socialFamilies26 : List Family := [social26]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard joCap26 == 44796
private def hh (w : Int) : CanonGlobal := { id := "t", household := { id := "t", adults := [{ wages := w }] } }
/- 14.25 % x 44,796 = 6,383.43 in 2026; x 44,016 = 6,272.28 in 2025; below both ceilings equal. -/
#guard (social26.run [] (hh 100000) []).map (·.due) == [6383]
#guard (JoGlobal.social.run [] (hh 100000) []).map (·.due) == [6272]
#guard (social26.run [] (hh 30000) []).map (·.due) == (JoGlobal.social.run [] (hh 30000) []).map (·.due)

def o2dGl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default

-- provenance: statute (SSL 1/2014 arts. 59(a)(1), 24(a), 42(a)(1), 48(a): 14.25 %; 12345*1425/10000 = 1759.16 -> 1759 (floor))
#guard (social26.run [] (o2dGl "{\"id\":\"o2d\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"o2d\",\"adults\":[{\"age\":40,\"wages\":12345}]}}") []).map (·.due) == [1759]
-- provenance: statute (law/jo_reg45_2024.txt lines 39-40: "بنسبة (40%) للمنشأة الصغيرة" / "(20%) للمنشأة المتوسطة"; art. 2: small = 25 workers or fewer, medium 26-50; SSL art. 59(a)(1) 11 % + 24(a) 2 % + 42(a)(1) 0.75 % + 48(a) 0.5 % = 14.25 %; small firm, 10 workers, age 25: 325 + 1100*0.6 = 985 bp; 12345*985/10000 = 1215.98 -> 1215)
#guard (social26.run [] (o2dGl "{\"id\":\"o2d\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"o2d\",\"adults\":[{\"age\":25,\"wages\":12345,\"sscReduction\":true,\"employerEmployees\":10}]}}") []).map (·.due) == [1215]
-- provenance: statute (same; 25 workers is still small: 985 bp -> 1215)
#guard (social26.run [] (o2dGl "{\"id\":\"o2d\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"o2d\",\"adults\":[{\"age\":25,\"wages\":12345,\"sscReduction\":true,\"employerEmployees\":25}]}}") []).map (·.due) == [1215]
-- provenance: statute (same; 26 workers is medium: 325 + 1100*0.8 = 1205 bp; 12345*1205/10000 = 1487.57 -> 1487)
#guard (social26.run [] (o2dGl "{\"id\":\"o2d\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"o2d\",\"adults\":[{\"age\":25,\"wages\":12345,\"sscReduction\":true,\"employerEmployees\":26}]}}") []).map (·.due) == [1487]
-- provenance: statute (same; 50 workers medium, age 29: 1205 bp -> 1487)
#guard (social26.run [] (o2dGl "{\"id\":\"o2d\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"o2d\",\"adults\":[{\"age\":29,\"wages\":12345,\"sscReduction\":true,\"employerEmployees\":50}]}}") []).map (·.due) == [1487]
-- provenance: statute (Reg. 45/2024 art. 4(a)(1): only small or medium firms; 51 workers: full 14.25 % -> 1759)
#guard (social26.run [] (o2dGl "{\"id\":\"o2d\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"o2d\",\"adults\":[{\"age\":25,\"wages\":12345,\"sscReduction\":true,\"employerEmployees\":51}]}}") []).map (·.due) == [1759]
-- provenance: statute (Reg. 45/2024 art. 4(b): insured has not completed 30; age 30: full 14.25 % -> 1759)
#guard (social26.run [] (o2dGl "{\"id\":\"o2d\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"o2d\",\"adults\":[{\"age\":30,\"wages\":12345,\"sscReduction\":true,\"employerEmployees\":10}]}}") []).map (·.due) == [1759]
-- provenance: statute (SSL art. 20(b) ceiling 3,733 a month for 2026 = 44796; small-firm 985 bp: 44796*985/10000 = 4412.40 -> 4412)
#guard (social26.run [] (o2dGl "{\"id\":\"o2d\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"o2d\",\"adults\":[{\"age\":25,\"wages\":54321,\"sscReduction\":true,\"employerEmployees\":10}]}}") []).map (·.due) == [4412]

end JoGlobal.Y2026
