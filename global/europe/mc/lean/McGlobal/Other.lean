import McGlobal.Pit
import TaxKernel.Global2.Vehicle

/-!
# MC 2025: Other family not reached (grade C)

* 6000 Other taxes (none recorded by the registry): tried registry row: no other notable tax; no provision read; would unlock: a statement in the statute or the tax authority's list of taxes for 2025


* **6000 triage (pass 7)**: minor: no other national tax recorded by the registry; to confirm against the country's list of taxes

Renouvellement annuel, Monaco : AM 78-5 art. 5 modifié ; AM 2012-682 art. 2 et barèmes annuels. Ni la présence d'un véhicule, ni son prix n'établit une immatriculation renouvelable au 1er janvier. La date de paiement peut précéder l'année de validité. Voir owners/MC/VEHICLE_TIMING.md.
-/

namespace McGlobal.Other
open TaxKernel TaxKernel.Global

def registrationNotes (entity : CanonGlobal) : List String :=
  if entity.vehicles.isEmpty then [] else ["5200 Vehicle registration not computed: the renewal category, registering authority and validity period must be distinguished from the payment date."]

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := []

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if (registrationNotes g).isEmpty then (if true then ["5200 Taxes on use of goods (motor vehicle taxes): not modelled (grade C: not read in the P7 pass)"] else []) else registrationNotes g)
  ++ (if true then ["6000 Other taxes: not modelled (grade C: registry row: no other notable tax; no provision read)"] else [])


end McGlobal.Other
