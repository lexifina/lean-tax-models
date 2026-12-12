import TaxKernel.Global2
import R5Common

/-!
# Morocco 2025: taxe spéciale annuelle sur les véhicules (vignette, 5200)

Code général des impôts, DGI 2025 edition (`law/cgi2025fr.txt`), Livre III Titre II:
* art. 259: vehicles registered in Morocco circulating on public roads (motorcycles and agricultural vehicles excluded);
* art. 260-15° (LF 73-16): electric and hybrid (electric and thermal) vehicles exempt; 260-3° taxis exempt;
* art. 262-I-A (LF 22-12, from 1/1/2013): vehicles up to 3 000 kg total laden weight (and non-professional 4x4 of any
  weight), by fiscal horsepower: petrol below 8 CV **350 DH**, 8 to 10 CV **650 DH**, 11 to 14 CV **3 000 DH**, 15 CV and
  above **8 000 DH**; diesel **700 / 1 500 / 6 000 / 20 000 DH**; diesel pick-ups of natural persons at the petrol tariff;
* art. 261-III: “La taxe couvre le véhicule assujetti pour la période d’imposition, même en cas de changement de propriétaire au cours de cette période.”
* art. 262-II: “une fraction de taxe égale au produit d’un douzième de la taxe annuelle multiplié par le nombre de mois restant à courir de la date de mise en circulation au Maroc ... jusqu’au 31 décembre”; “toute fraction de mois est comptée pour un mois entier.”
Model: cars (`vehicleKind` "car") by `fiscalHp` and `fuel`; full annual tax for an existing registration regardless of held `months`; 1/12 per calendar month from first registration through December, inclusive, when `registeredThisYear`/`firstRegYear` and `firstRegMonth` are given. Missing month leaves the amount uncomputed.
Weight-based tariffs (262-I-B, C: above 3 000 kg) and LPG or other fuels: no rule (listed). **Grade A** (code text read).
-/

namespace MaGlobal
open TaxKernel TaxKernel.Global

def tsavaPetrol : VehicleTax :=
  { name := "taxe spéciale annuelle sur les véhicules", kinds := ["car"], fuels := [.petrol],
    parts := [(.fiscalHp, QtyTable.ofCeilings [(7, 350), (10, 650), (14, 3000)] 8000)],
    statute := "CGI art. 259, 262-I-A (essence: 350 / 650 / 3 000 / 8 000 DH), 262-II" }

def tsavaDiesel : VehicleTax :=
  { name := "taxe spéciale annuelle sur les véhicules", kinds := ["car"], fuels := [.diesel],
    parts := [(.fiscalHp, QtyTable.ofCeilings [(7, 700), (10, 1500), (14, 6000)] 20000)],
    statute := "CGI art. 259, 262-I-A (gasoil: 700 / 1 500 / 6 000 / 20 000 DH), 262-II" }

def tsavaExempt : VehicleTax :=
  { name := "taxe spéciale annuelle sur les véhicules", kinds := ["car"], fuels := [.electric, .hybrid, .pluginHybrid],
    statute := "CGI art. 260-15° (électriques et hybrides exonérés)" }

def tsava : List VehicleTax := [tsavaPetrol, tsavaDiesel, tsavaExempt]

def tsavaTimingMissing (g : CanonGlobal) (v : Vehicle) : Bool :=
  v.newReg && v.firstRegMonth == 0 &&
    (tsavaPetrol.computesIn g v || tsavaDiesel.computesIn g v)

def tsavaCharges (g : CanonGlobal) : List Charge :=
  g.vehicles.zipIdx.flatMap fun (v, k) =>
    if tsavaTimingMissing g v then [] else
      let vr := if v.newReg && v.firstRegMonth != 0 then
        { v with months := 13 - v.firstRegMonth } else v
      (tsava.filter (·.computesIn g v)).map fun t =>
        ({ t with proRata := v.newReg }).toChargeIn g vr k

def vehicles : Family :=
  { vehicleTaxFamily "taxe spéciale annuelle sur les véhicules" tsava with
    run := fun _ g _ => tsavaCharges g }

def vehiclesUnsupported (g : CanonGlobal) : List String :=
  vehicleTaxUnknown "taxe spéciale annuelle sur les véhicules" tsava g
  ++ vehicleTaxUnmatched "taxe spéciale annuelle sur les véhicules" tsava g
  ++ (g.vehicles.zipIdx.filterMap fun (v, k) =>
        if tsavaTimingMissing g v then
          some s!"5200 taxe spéciale annuelle sur les véhicules: vehicle {k + 1} ({v.source}): firstRegMonth not given (grade C)"
        else none)
  ++ (if g.vehicles.isEmpty then [] else
      ["vignette: cars taken as up to 3 000 kg (262-I-A); diesel pick-ups of natural persons (petrol tariff) and taxis (exempt) not distinguished"])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (QtyTable.ofCeilings [(7, 350), (10, 650), (14, 3000)] 8000).amount 7 == 350
#guard (QtyTable.ofCeilings [(7, 350), (10, 650), (14, 3000)] 8000).amount 8 == 650
#guard (QtyTable.ofCeilings [(7, 700), (10, 1500), (14, 6000)] 20000).amount 15 == 20000

end MaGlobal
