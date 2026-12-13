import TjGlobal.Pit

/-!
# Tajikistan 2025: social tax of insurers (employer share, 2200)

Tax Code of the Republic of Tajikistan (2021, in force 1 Jan 2022), edition of 14 May 2025, English translation copied by the
1.x TJ builder (`world/B05-former-ussr/tj/law/tc_en_20250514.txt`; the Tajik original governs):
* **art. 328 (1)**: legal entities and individual entrepreneurs-employers paying wages to resident individuals pay social
  tax as insurers; **art. 330 (1)**: base = wages, remuneration and other benefits paid for the period;
* **art. 332 (1)**: insurers 25 % (budgetary institutions), **20 %** (other organisations); (2) insured persons 1 % / 2 %
  (withheld: the employee share is in the vendored PIT line).
For insured residents' ordinary taxable wages, household.sector="public" denotes a budgetary institution,
as in the employee line. Art. 332(1), 2025 and 2026: «барои муассисаҳои буҷетӣ - 25 фоиз;
... барои ташкилотҳои дигар - 20 фоиз». The default is an organisation other than a budgetary institution.
-/

namespace TjGlobal.Social
open TaxKernel TaxKernel.Global

/-- art. 332(1), insurer share: "барои муассисаҳои буҷетӣ - 25 фоиз; барои ташкилотҳои дигар - 20 фоиз". -/
def employerPublic : Int := 2500
def employerOther : Int := 2000
-- provenance: statute (Tax Code ed. 17.06.2026 art. 332(1), exchange/law/TJ/tj_tc_20260617_tj.pdf sha256 871545b22cff88c9; in force 2026): "барои муассисаҳои буҷетӣ - 25 фоиз", "барои ташкилотҳои дигар - 20 фоиз"
theorem anchor_employer_rates : employerPublic = 25 * 100 ∧ employerOther = 20 * 100 := by decide

def fam0 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company then [] else
      let budgetary := g.household.str? "sector" == some "public"
      let rate : Int := if budgetary then employerPublic else employerOther
      let label := if budgetary then "Social tax, insurer share (25 %)" else "Social tax, insurer share (20 %)"
      (g.household.adults.zipIdx.filter fun (adult, _) => adult.wages > 0).map fun (adult, index) =>
        charge .sscEmployer label adult.wages pos (fun base => divR .down (rate * base) BP)
          (event := s!"adult {index + 1}") (level := .social) (bearer := .employer)
          (statute := "Tax Code 2021 arts. 328, 330 (1), 332 (1)") }

def families : List Family := [fam0]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.household.adults.any (fun adult => adult.selfEmployment > 0) then ["individual entrepreneurs' social tax (art. 332 (3)-(4)) is not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 100000 }] } } []).map (·.due) == [20000]

/- art. 332(1) budgetary institution 25 %, down: 98 765 x 0.25 = 24 691.25 -> 24 691. -/
-- provenance: statute (Tax Code ed. 17.06.2026 art. 332(1) "барои муассисаҳои буҷетӣ - 25 фоиз")
#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 98765 }], raw := Lean.Json.mkObj [("sector", "public")] } } []).map (·.due) == [24691]

end TjGlobal.Social
