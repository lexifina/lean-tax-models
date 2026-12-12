import TaxKernel.Global
import R5Common
import TaxKernel.WellFormed

/-!
# Algeria 2025: droit de mutation à titre onéreux d'immeubles (4400)

Code de l'enregistrement, DGI edition 2023 in French (`law/dgi_cenr_2023_fr.pdf`, an archived copy 2023-02-02 of
`mfdgi.gov.dz/images/pdf/codes_fiscaux/CENR_2023_fr.pdf`; the 2025 Arabic edition `law/dgi_cenr_2025_ar.pdf`, an archived copy
2025-02-24, dropfiles catid 776 id 2520):
* art. 252: sales and all acts transferring the ownership or usufruct of immovable property for consideration "sont
  assujettis à un droit de 5%" (last amended by LF 1999 art. 32); art. 255: property abroad 3 %.
* art. 258: exemptions (young entrepreneurs' schemes, public land bodies, savings-scheme flats sold by the OPGI, …) not
  applied.
The duty is on the price stated in the deed (art. 256 lets the administration correct it). Taxe de publicité foncière
not computed. **Grade A** (statute read).
-/

namespace DzGlobal
open TaxKernel TaxKernel.Global R5Common

def mutation : TransferDuty := { name := "droit de mutation (رسم نقل الملكية)", sched := Schedule.flat 500 }

-- provenance: property (well-formedness of the parameter record)
theorem mutation_valid : TaxKernel.Global.TransferDuty.wf mutation = true := by decide

def transfers : Family :=
  { name := "4400 droits d'enregistrement (mutations immobilières)", covers := [.transactions],
    run := fun _ g _ => mutation.charges g.purchases "Code de l'enregistrement art. 252 (5 %)" }

/-- Taxe de publicité foncière on the same deed (2 Dec 2026). Code de l'enregistrement art. 353-1: «Il est perçu, à
l'occasion de l'exécution de la formalité de publicité foncière dans les conservations foncières, une taxe dite de
publicité foncière, pour : 1°) les actes ... portant mutation ... de droit de propriété immobilier»; art. 353-2 1):
«1%, calculé sur la valeur de l'immeuble ou des immeubles, déclarée dans le document à publier, pour les actes ...
portant ou constatant, entre vifs, une mutation ou constitution de droits réels immobiliers»; art. 353-10: «à la
charge de l'acquéreur». Exemptions of arts. 353-5 and 353-6 are not inputs. It is a tax of its own, booked on its own
line under heading 6000, outside the 4400 charge, which is the 5 % droit de mutation of art. 252 alone. -/
def publiciteFonciere : TransferDuty := { name := "taxe de publicité foncière (رسم الإشهار العقاري)", sched := Schedule.flat 100 }

-- provenance: property (well-formedness of the parameter record)
theorem publiciteFonciere_valid : TaxKernel.Global.TransferDuty.wf publiciteFonciere = true := by decide

def publicite : Family :=
  { name := "6000 taxe de publicité foncière (art. 353-2)", covers := [.other],
    run := fun _ g _ => g.purchases.filterMap fun p =>
      if !p.kind.isRealEstate then none else
      let a := publiciteFonciere.amount p
      if a ≤ 0 then none else
      some (flatCharge .other "Taxe de publicité foncière (1 %)" a (event := "purchase") (base := p.price)
        (statute := "Code de l'enregistrement arts. 353-1, 353-2 1) (1 % of the declared value), 353-10 (acquirer)")) }

def transfersUnsupported (g : CanonGlobal) : List String :=
  if g.purchases.any (fun p => p.kind.isRealEstate) then
    ["registration duty: art. 258 exemptions and the arts. 353-5, 353-6 exemptions from the taxe de publicité foncière not applied"] else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard mutation.amount { kind := .home, price := 10000000 } == 500000
#guard publiciteFonciere.amount { kind := .home, price := 10000000 } == 100000

end DzGlobal
