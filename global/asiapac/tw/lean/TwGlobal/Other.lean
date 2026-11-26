import TwGlobal.Pit
import TaxKernel.Global2

/-!
# Taiwan 2025: other taxes and cited absences (P7)

Generated from the R3 registry for every P3-P7 heading that no other family file models, cites or
lists: a cited absence where the registry records the tax as not levied, a C entry (not modelled) where it is levied.
-/

namespace TwGlobal.Other
open TaxKernel TaxKernel.Global

def pOt9privateCar : VehicleTax :=
  { name := "使用牌照稅", kinds := ["car"],
    fuels := [.petrol, .diesel, .hybrid, .pluginHybrid, .lpg, .cng, .other],
    parts := [(.engineCcm, QtyTable.ofCeilings
      [(500, 1620), (600, 2160), (1200, 4320), (1800, 7120), (2400, 11230),
       (3000, 15210), (4200, 28220), (5400, 46170), (6600, 69690), (7800, 117000)] 151200)],
    proRataDays := true,
    statute := "使用牌照稅法 art. 3, 5, 6 annex 1 and art. 9; Ministry of Justice official schedule unchanged through 2025" }

def families : List Family :=
  [{ name := "5200 使用牌照稅 (private passenger cars)", covers := [.useOfGoods],
     run := fun _args g _prev => if g.entity == .company then [] else vehicleTaxCharges [pOt9privateCar] g (firstOnly := true) }]


def absent : List Absent :=
  []

def notes : List String := ["TW P7: 0 cited absences, 0 levied taxes not modelled"]

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

#guard absent.length == 0

end TwGlobal.Other
