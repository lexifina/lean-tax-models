import RsGlobal.Model
import RsGlobal.Y2026.Model
/-! Exact-value pins (O5C, 13 Dec 2026) for literal sites in the 2026 computation path.
Expected values are worked out by hand from the cited texts (saved under `../law/`). -/
open TaxKernel TaxKernel.Global

-- provenance: statute (ZPI čl. 11 st. 1 t. 3, law/zpi.txt l.591-598: "(1) do 10.000.000 dinara Do 0,40%", "(2) od 10.000.000 do 25.000.000 dinara ... do 0,6% na iznos preko 10.000.000 dinara"; Belgrade maximum rates, in force 2026)
-- 10000000*0.40% + 2345678*0.60% = 40000 + 14074.068 = 54074.07 -> 54074
#guard RsGlobal.Property.nonBookBuildingTax 12345678 == 54074
-- provenance: statute (ZPI čl. 11 st. 1 t. 3, law/zpi.txt l.597: "(3) od 25.000.000 do 50.000.000 dinara ... do 1,0% na iznos preko 25.000.000 dinara")
-- 40000 + 15000000*0.6% (90000) + 8333333*1.0% (83333.33) = 213333.33 -> 213333
#guard RsGlobal.Property.nonBookBuildingTax 33333333 == 213333
-- provenance: statute (ZPI čl. 11 st. 1 t. 3, law/zpi.txt l.598: "(4) preko 50.000.000 dinara ... do 2,0% na iznos preko 50.000.000 dinara")
-- 40000 + 90000 + 25000000*1.0% (250000) + 11234567*2.0% (224691.34) = 604691.34 -> 604691
#guard RsGlobal.Property.nonBookBuildingTax 61234567 == 604691
-- provenance: statute (ZPI čl. 12, law/zpi.txt l.667-669: "ne plaća obveznik kad ukupna osnovica ... ne prelazi iznos od 400.000 dinara")
-- base 400001 > 400000: other building, 400001*0.40% = 1600.004 -> 1600 (existing guard p6 pins 400000 -> 0)
#guard (RsGlobal.Property.prop4100Charges { id := "q1", household := { id := "q1" }, assets := [{ kind := .realEstate, value := 400001, assessed := 400001 }] }).map (·.due) == [1600]

-- provenance: statute (Zakon o doprinosima čl. 44 st. 1 t. 2, law/zdoprinosi_cl44_gl_20230101.txt l.5: "за обавезно здравствено осигурање - 10,3%", in force 2026)
-- pension 1234567 (below 12*732820): 1234567*10.3% = 127160.40 -> 127160
#guard (RsGlobal.Social.pensionPayerCharges 732820 { id := "s", household := { id := "s", adults := [{ pension := 1234567 }] } }).map (·.due) == [127160]

-- provenance: statute (Zakon o doprinosima čl. 44 st. 1, law/zdoop44_gl_20230101.txt l.4-6: "24%", "10,3%", "0,75%"; 2026 bases SG 112/2025 law/akt2025_112-47_*base2026)
-- self-employed, base 5000000 (between 12*51297 and 12*732820): 24% 1200000 + 10.3% 515000 + 0.75% 37500 = 1752500
#guard RsTax26.selfSscForAdult none { selfEmployment := 5000000 } == 1752500
-- with wage income (insured on employment): pension contribution only, 5000000*24% = 1200000
#guard RsTax26.selfSscForAdult none { selfEmployment := 5000000, wages := 1 } == 1200000
-- pensioner: 24% + 0.75% = 1200000 + 37500 = 1237500
#guard RsTax26.selfSscForAdult none { selfEmployment := 5000000, pension := 1 } == 1237500
-- above the annual maximum: base 12*732820 = 8793840; 8793840*(24%+10.3%+0.75%) = 2110521.6 + 905765.52 + 65953.8 = 3082241 (rounded per rate: 2110522 + 905766 + 65954 = 3082242)
#guard RsTax26.selfSscForAdult none { selfEmployment := 99999999 } == 3082242

-- provenance: statute (ZPDG čl. 38, law/rs_zpdg_mfin_consolidation_sg80-2026_20261127.txt l.533: "Стопа пореза на приходе од самосталне делатности износи 10%")
example : RsTax26.selfRate = 1000 := rfl
