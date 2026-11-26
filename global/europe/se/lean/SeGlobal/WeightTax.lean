import TaxKernel.Global2

/-!
Swedish annual Fordonsskatt on older class-I passenger cars.
Lag (2006:228) 2, 3 and 6 §§ and annex A.1-A.2, as amended through SFS 2014:1503:
https://data.riksdagen.se/dokument/sfs-2006-228.html
The annex gives 913/2298 kr through 900 kg, then 1129/2863 kr at 901 kg,
plus 214/564 kr per full 100 kg above 901 kg (non-diesel/diesel).
The weight profile covers first-registration years through 2005 with Euro class at most 3.
The common family checks the statutory vehicle year and professional-use facts
for the veteran exemption (Lag 2006:228 4 §; VTSL 2 kap. 2 §).
The table covers
service weight through 3000 kg. Other legacy categories remain unmodelled.
-/
namespace SeGlobal.WeightTax
open TaxKernel TaxKernel.Global

def petrolAmounts : QtyTable := QtyTable.ofCeilings [
    (900, 91300),
    (1000, 112900),
    (1100, 134300),
    (1200, 155700),
    (1300, 177100),
    (1400, 198500),
    (1500, 219900),
    (1600, 241300),
    (1700, 262700),
    (1800, 284100),
    (1900, 305500),
    (2000, 326900),
    (2100, 348300),
    (2200, 369700),
    (2300, 391100),
    (2400, 412500),
    (2500, 433900),
    (2600, 455300),
    (2700, 476700),
    (2800, 498100),
    (2900, 519500),
    (3000, 540900)
  ] 0

def dieselAmounts : QtyTable := QtyTable.ofCeilings [
    (900, 229800),
    (1000, 286300),
    (1100, 342700),
    (1200, 399100),
    (1300, 455500),
    (1400, 511900),
    (1500, 568300),
    (1600, 624700),
    (1700, 681100),
    (1800, 737500),
    (1900, 793900),
    (2000, 850300),
    (2100, 906700),
    (2200, 963100),
    (2300, 1019500),
    (2400, 1075900),
    (2500, 1132300),
    (2600, 1188700),
    (2700, 1245100),
    (2800, 1301500),
    (2900, 1357900),
    (3000, 1414300)
  ] 0

def rules : List VehicleTax :=
  [ { name := "Fordonsskatt", kinds := ["car"], fuels := [.petrol, .hybrid, .pluginHybrid, .electric, .lpg, .cng, .hydrogen, .other],
      regFrom := 1, regTo := 2005, when := [(.euroClass, -1, 3), (.massKg, 0, 3000)],
      parts := [(.massKg, petrolAmounts)], multiplierBp := 100,
      statute := "Lag (2006:228) 2, 3, 6 §§, annex A.1; SFS 2014:1503" },
    { name := "Fordonsskatt", kinds := ["car"], fuels := [.diesel],
      regFrom := 1, regTo := 2005, when := [(.euroClass, -1, 3), (.massKg, 0, 3000)],
      parts := [(.massKg, dieselAmounts)], multiplierBp := 100,
      statute := "Lag (2006:228) 2, 3, 6 §§, annex A.2; SFS 2014:1503" } ]

end SeGlobal.WeightTax
