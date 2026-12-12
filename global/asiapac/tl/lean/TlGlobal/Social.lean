import TlGlobal.Pit

/-!
# Timor-Leste: employer social security (2200)

Lei 12/2016; DL 20/2017 arts. 8–10 (republished by DL 30/2021).
-/

namespace TlGlobal.Social
open TaxKernel TaxKernel.Global

def fam0 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company then [] else
      (g.household.adults.zipIdx.map fun (adult, index) =>
        (TlTax.contributionBase g.household index adult.wages, index)).filterMap fun (base, index) =>
          if base <= 0 then none else
            some (charge .sscEmployer "Segurança social (employer 6 %)" base pos (fun b => divR .down (600 * b) BP)
              (event := s!"adult {index + 1}") (level := .social) (bearer := .employer) (statute := "Lei 12/2016; DL 20/2017")) }

def families : List Family := [fam0]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 100000 }] } } []).map (·.due) == [6000]

end TlGlobal.Social
