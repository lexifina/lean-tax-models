import ArGlobal.Transfers
import TaxKernel.WellFormed

/-!
# Argentina 2026: Impuesto Inmobiliario (CABA), builder B16 (research ar 18, reviewer R1, A)

Ley 6.927 (Ley Tarifaria 2026 de la Ciudad Autónoma de Buenos Aires), Anexo art. 41 (was Ley 6.806 art. 43):
"II = CF + (VFH - lm) x al x USC", same rates 0,60 % to 1,20 %, segment limits raised (y2026/research/src/ar/r1/
ley6927_feerr_anx.txt, from ley6927_feerr_anx.pdf, sha256 318aad34...): A 0-19.150.000 (CF 0, 0,60 %), B to
28.100.000 (114.900, 0,65 %), C to 40.000.000 (173.075, 0,70 %), D to 58.000.000 (256.375, 0,75 %), E to 87.000.000
(391.375, 0,80 %), F to 140.000.000 (623.375, 0,85 %), G to 270.000.000 (1.073.875, 0,90 %), H to 900.000.000
(2.243.875, 1,00 %), I to 5.500.000.000 (8.543.875, 1,10 %), J above (59.143.875, 1,20 %); art. 43: USC = 1. Each
cuota fija is the tax of the lower segments, so the table is the marginal schedule below (checked on every segment).
Not amended by Leyes 6.942 / 6.948. The rest of the 2025 family (assets read, every property taken as in CABA, art. 46
cap and exemptions not applied: the 2025 notes) is unchanged.
-/

namespace ArGlobal.Y2026.Transfers
open TaxKernel TaxKernel.Global AmerCommon ArGlobal ArGlobal.Transfers

def inmob26 : PropertyTax :=
  { inmob with sched := Schedule.ofList [(0, 60), (19150000, 65), (28100000, 70), (40000000, 75), (58000000, 80),
      (87000000, 85), (140000000, 90), (270000000, 100), (900000000, 110), (5500000000, 120)] }

-- provenance: property (well-formedness of the parameter record)
theorem inmob26_valid : TaxKernel.Global.PropertyTax.wf inmob26 = true := by decide

def inmobF26 : Family :=
  cabaPropertyFamily "4100 impuesto inmobiliario (CABA)" inmob26 "Ley Tarifaria 2026 de la Ciudad Autónoma de Buenos Aires (Ley 6.927, Anexo) art. 41: II = CF + (VFH - lm) x al x USC, segments A-J 0,60 % to 1,20 % of the Valuación Fiscal Homogénea, limits from $19.150.000 (A) to $5.500.000.000 (J); art. 43: USC = 1 (research ar 18, reviewer R1, A; builder B16)"

def families : List Family := [inmobF26]

-- every segment's lower limit gives its cuota fija (Ley 6.927 Anexo art. 41 table): B 114.900 ... J 59.143.875
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [19150000, 28100000, 40000000, 58000000, 87000000, 140000000, 270000000, 900000000, 5500000000].map
  (fun v => inmob26.amount { kind := .home, value := v }) ==
  [114900, 173075, 256375, 391375, 623375, 1073875, 2243875, 8543875, 59143875]
-- J: 59.143.875 + 1,20 % of 500.000.000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard inmob26.amount { kind := .home, value := 6000000000 } == 65143875
-- year boundary: the 2026 limit of A (19.150.000) is in B under the 2025 table (107.700 + 0,65 % of 1.200.000)
#guard inmob.amount { kind := .home, value := 19150000 } == 115500
-- 260.000.000: 2.153.875 in 2026 (segment G), 2.160.225 in 2025
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard inmob26.amount { kind := .home, value := 260000000 } == 2153875
#guard inmob.amount { kind := .home, value := 260000000 } == 2160225
#guard inmob26.amount { kind := .deposits, value := 100000000 } == 0

end ArGlobal.Y2026.Transfers
