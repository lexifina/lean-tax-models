import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Alaska biennial vehicle registration fee and municipal motor vehicle registration tax, 2026
(AS 28.10.421, 28.10.431) 

Official text read (akleg.gov/basis/statutes.asp, print view, read 4 Dec 2026 from the laptop route):
* AS 28.10.421 (sha256 24c6205af89e296b): "(b) The biennial registration fees under this subsection are imposed within
  the following classifications for (1) a vehicle not exceeding 10,000 pounds unladen weight ... that is a
  (A) passenger vehicle, low-speed vehicle, pick-up truck, truck, or van not used or maintained for the transportation
  of persons or property for hire or for other commercial use and not registered in the name of a company or business
  ..... $100"; (a)(2) "an additional fee of $10 shall be added ... for registration not conducted by mail, on the
  department's Internet website, or at an emissions inspection station or contract office".
* AS 28.10.431 (sha256 5b5a4268cd86c15f): "(a) There is levied a motor vehicle registration tax within each
  municipality that elects ... (b) The biennial tax is levied upon motor vehicles subject to the registration fee under
  AS 28.10.411 and 28.10.421 and is based on the age of vehicles as determined by model year in the first year of the
  biennial period": vehicles of 28.10.421(b)(1)(A), by year 1st-8th or over: $121, $99, $77, $55, $39, $28, $19, $16.

Input: a vehicle asset (`kind` "vehicle", `region` "AK", top-level `assets` or `household.assets`), non-commercial
passenger/pick-up/van under 10,000 lb, with `modelYear`; charged when its biennial registration falls in 2026
(`akRegistrationDue` true, the default); `akMunicipalRegistrationTax` true when the owner's municipality has elected
the AS 28.10.431 tax; `akInPersonRegistration` true adds the $10 fee.
-/
namespace UsGlobal.AlaskaVehicleRegistration
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

/-- AS 28.10.431(b)(2): tax by year of the biennial period's first year since model year (1st..8th or over). -/
def regTax (year modelYear : Int) : Int :=
  let k := year - modelYear + 1
  let tbl : List Int := [121, 99, 77, 55, 39, 28, 19, 16]
  if k ≤ 1 then 121 else tbl.getD ((min k 8 - 1).toNat) 16

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard regTax 2026 2026 == 121
#guard regTax 2026 2023 == 55
#guard regTax 2026 2010 == 16

def charges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let topAssets := match g.raw.getObjValD TaxKernel.K.«assets».name with | .arr a => a.toList | _ => []
  let hhAssets := match (g.raw.getObjValD TaxKernel.K.«household».name).getObjValD TaxKernel.K.«assets».name with | .arr a => a.toList | _ => []
  (topAssets ++ hhAssets).zipIdx.flatMap fun (a, i) =>
    if TaxKernel.K.«kind».str a != "vehicle" || TaxKernel.K.«region».str a != "AK" || !TaxKernel.K.«akRegistrationDue».bool a true then [] else
    if TaxKernel.K.«commercial».bool a || !TaxKernel.K.«modelYear».has a then [] else
    let fee : Int := 100 + (if TaxKernel.K.«akInPersonRegistration».bool a then 10 else 0)
    let tax : Int := if TaxKernel.K.«akMunicipalRegistrationTax».bool a then regTax 2026 (TaxKernel.K.«modelYear».int a) else 0
    [flatCharge .useOfGoods "Alaska vehicle registration fee (biennial)" fee (event := s!"asset {i + 1}") (level := .state)
      (statute := s!"AS 28.10.421(b)(1)(A), (a)(2): passenger vehicle biennial registration 100{if fee > 100 then " + 10 in person" else ""}; 2026")] ++
    (if tax == 0 then [] else
      [flatCharge .useOfGoods "Alaska vehicle registration tax (municipal, biennial)" tax (event := s!"asset {i + 1}") (level := .local)
        (statute := s!"AS 28.10.431(b)(2): model year {TaxKernel.K.«modelYear».int a}, year {regTax 2026 (TaxKernel.K.«modelYear».int a)} dollars by age; municipality elected the tax; 2026")])

def family : Family :=
  { name := "1349 Alaska vehicle registration fee and registration tax 2026",
    covers := [],
    run := fun _ g _ => charges g }

def families : List Family := [family]

end UsGlobal.AlaskaVehicleRegistration
