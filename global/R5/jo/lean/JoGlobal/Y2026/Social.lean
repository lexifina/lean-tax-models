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

end JoGlobal.Y2026
