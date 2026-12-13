import GdGlobal.Y2026.Model
import GdGlobal.Corporate

/-!
# GD 2026 exact-value pins (ltm-o7c, step 2)

Exact-value tests at inputs where each 2026 social-contribution literal changes the result.
Expected values are worked out by hand from the cited regulations, not from the model's output.
-/

namespace GdGlobal.Pins
open TaxKernel TaxKernel.Global

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default

def adult (age wages self : Int) : CanonGlobal :=
  gl s!"\{\"id\":\"p\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":\{\"id\":\"p\",\"adults\":[\{\"age\":{age},\"wages\":{wages},\"selfEmployment\":{self}}]}}"

def er (g : CanonGlobal) : List Int := (GdGlobal.Y2026.Social.sscRun26 [] g []).map (·.due)
def se (g : CanonGlobal) : List Int := (GdGlobal.Y2026.Social.selfNIRun26 g).map (·.due)

-- provenance: statute (S.R.O. 43/2023 Sched. Part I: employer 7.25 % from 1 Jan 2026, ages 16-59; 0.0725 x 50000 = 3625)
#guard er (adult 59 50000 0) == [3625]
-- provenance: statute (S.R.O. 43/2023: age 16 is inside the 16-59 class; 0.0725 x 50000 = 3625)
#guard er (adult 16 50000 0) == [3625]
-- provenance: statute (S.R.O. 43/2023: employer 1 % for age 60 and over; 0.01 x 50000 = 500)
#guard er (adult 60 50000 0) == [500]
-- provenance: statute (S.R.O. 43/2023: employer 1 % for under 16; 0.01 x 50000 = 500)
#guard er (adult 15 50000 0) == [500]
-- provenance: statute (S.R.O. 43/2023 Part III: insurable maximum 5200 a month = 62400 a year; 0.0725 x 62400 = 4524 at wages 98765)
#guard er (adult 40 98765 0) == [4524]
-- provenance: statute (S.R.O. 21/2023 Sch. II: 13.5 % of self-employed earnings; 0.135 x 10000 = 1350)
#guard se (adult 40 0 10000) == [1350]
-- provenance: statute (S.R.O. 21/2023 Sch. II and S.R.O. 43/2023 Part III: earnings capped at 62400; 0.135 x 62400 = 8424, the annual maximum)
#guard se (adult 40 0 100000) == [8424]
-- provenance: statute (S.R.O. 21/2023 reg. 6: self-employed class ages 17-59; ages 60 and 16 give no charge)
#guard se (adult 60 0 10000) == []
#guard se (adult 16 0 10000) == []
-- provenance: statute (shared maximum 8424: employee 6.25 % x 1000 = 62.5 -> 62 a month x 12 = 744; employer 0.0725 x 12000 = 870; paid 1614; self 0.135 x 20000 = 2700 < 8424 - 1614 = 6810)
#guard se (adult 40 12000 20000) == [2700]
-- provenance: statute (shared maximum 8424: employee 6.25 % x 5000 = 312.5 -> 312 x 12 = 3744; employer 0.0725 x 60000 = 4350; paid 8094; remaining 8424 - 8094 = 330 < 0.135 x 62400 = 8424)
#guard se (adult 40 60000 62400) == [330]
-- provenance: statute (Cap. 149 s. 50(1), Third Schedule para. 3, Act 27/2015: fifteen per cent of every dollar; rate 1500 bp)
#guard GdGlobal.Corporate.technicalFeeDomesticWht.rules.map (·.rateBp) == [1500]

end GdGlobal.Pins
