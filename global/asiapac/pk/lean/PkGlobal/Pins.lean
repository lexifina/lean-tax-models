import PkGlobal.Corporate
import PkGlobal.Consumption
import PkGlobal.Y2026.Req74BonusSharesCgt

/-!
# PkGlobal: exact-value pins for literals a +1 change did not break (ltm-o7c, probe/pk.survivors.tsv)
Expected values come from the saved statute texts in `law/` and arithmetic, never from the model's output.
-/

namespace PkGlobal.Pins
open TaxKernel TaxKernel.Global

/- ITO 2001 First Schedule Part I Division IX (s. 113 minimum tax), FBR text amended up to 30.06.2026
   (law/ito2001_fbr_upto20260630_20261211.txt): S.No 1 "Sui Southern Gas Company Limited and Sui Northern Gas
   Pipelines Limited (for the cases where annual turnover exceeds rupees one billion.)" 0.75 % (75 bp); S.No 2
   "Oil refineries" 0.5 % (50 bp); S.No 3 rice mills and dealers 0.25 % (25 bp); "In all other cases" 1.25 % (125 bp).
   The pharma/FMCG/cigarette distributor entry of S.No 3 is omitted by the Finance Act 2026 (later = true).
   Boundary: turnover 1 000 000 001 exceeds one billion -> 75; exactly 1 000 000 000 does not -> 125. -/
-- provenance: statute (ITO 2001 First Schedule Part I Division IX S.No 1, FBR text to 30.06.2026)
#guard PkGlobal.Corporate.minimum113Rate false { flags := ["suiSouthernGasCompany"], turnover := 1000000001 } == 75
-- provenance: statute (ITO 2001 First Schedule Part I Division IX S.No 1 "exceeds rupees one billion")
#guard PkGlobal.Corporate.minimum113Rate false { flags := ["suiSouthernGasCompany"], turnover := 1000000000 } == 125
-- provenance: statute (ITO 2001 First Schedule Part I Division IX S.No 1, TY2027 text unchanged)
#guard PkGlobal.Corporate.minimum113Rate true { flags := ["suiNorthernGasPipelines"], turnover := 1234567891 } == 75
-- provenance: statute (ITO 2001 First Schedule Part I Division IX S.No 2 "Oil refineries" 0.5%)
#guard PkGlobal.Corporate.minimum113Rate true { flags := ["oilRefinery"], turnover := 987654321 } == 50
-- provenance: statute (ITO 2001 First Schedule Part I Division IX S.No 3 rice mills and dealers 0.25%)
#guard PkGlobal.Corporate.minimum113Rate true { flags := ["riceMillOrDealer"], turnover := 987654321 } == 25
-- provenance: statute (ITO 2001 First Schedule Part I Division IX S.No 3(a) distributors 0.25% in TY2026 text, FBR 31.07.2025)
#guard PkGlobal.Corporate.minimum113Rate false { flags := ["pharmaFMCGCigaretteDistributor"] } == 25
-- provenance: statute (Finance Act 2026 omits S.No 3(a); "In all other cases" 1.25%)
#guard PkGlobal.Corporate.minimum113Rate true { flags := ["pharmaFMCGCigaretteDistributor"] } == 125

/- Federal Excise Act 2005 First Schedule Table I S.No 9/10 (law/pk_fea2005_fbr_upto2026-06-30.txt):
   "where on-pack printed retail price exceeds twelve thousand five hundred rupees per thousand cigarettes"
   "Rupees sixteen thousand five hundred per thousand cigarettes", otherwise "Rupees five thousand and fifty".
   quantity is in thousandths of a stick: 123 457 = 123.457 sticks. Threshold price for that quantity
   = 12 500 x 123 457 / 1 000 000 = 1 543.2125 rupees. amount 1 544 > 1 543.2125 -> 16 500;
   amount 1 543 < 1 543.2125 -> 5 050. Duty at 16 500: 123 457 x 16 500 / 10^6 = 2 037.04 -> 2 037 (rounded down). -/
-- provenance: statute (FEA 2005 First Schedule Table I S.No 9)
#guard PkGlobal.Consumption.fedCigRate { good := .cigarettes, amount := 1544, quantity := 123457 } == 16500
-- provenance: statute (FEA 2005 First Schedule Table I S.No 10)
#guard PkGlobal.Consumption.fedCigRate { good := .cigarettes, amount := 1543, quantity := 123457 } == 5050
-- provenance: statute (FEA 2005 First Schedule Table I S.No 9, arithmetic 123457 x 16500 / 10^6 = 2037.04)
#guard PkGlobal.Consumption.fedCig { good := .cigarettes, amount := 1544, quantity := 123457 } == 2037

/- ITO 2001 First Schedule Part I Division VII, securities acquired on or after 1 July 2022 and on or before
   30 June 2024: holding period not exceeding one year 15 %; 1-2 years 12.5 %; 2-3 years 10 %; 3-4 years 7.5 %;
   4-5 years 5 %; 5-6 years 2.5 %; exceeding six years 0 %. Non-boundary dates (acquired 2022-07-01). -/
-- provenance: statute (ITO 2001 First Schedule Part I Division VII, holding not exceeding one year 15%)
#guard PkGlobal.Y2026.Req74BonusSharesCgt.cgtRatePermille "2022-07-01" "2023-03-15" == 150
-- provenance: statute (ITO Division VII, 1 to 2 years 12.5%)
#guard PkGlobal.Y2026.Req74BonusSharesCgt.cgtRatePermille "2022-07-01" "2023-12-01" == 125
-- provenance: statute (ITO Division VII, 2 to 3 years 10%)
#guard PkGlobal.Y2026.Req74BonusSharesCgt.cgtRatePermille "2022-07-01" "2024-12-01" == 100
-- provenance: statute (ITO Division VII, 3 to 4 years 7.5%)
#guard PkGlobal.Y2026.Req74BonusSharesCgt.cgtRatePermille "2022-07-01" "2025-12-01" == 75
-- provenance: statute (ITO Division VII, 4 to 5 years 5%)
#guard PkGlobal.Y2026.Req74BonusSharesCgt.cgtRatePermille "2022-07-01" "2026-12-01" == 50
-- provenance: statute (ITO Division VII, 5 to 6 years 2.5%)
#guard PkGlobal.Y2026.Req74BonusSharesCgt.cgtRatePermille "2022-07-01" "2027-12-01" == 25
-- provenance: statute (ITO Division VII, exceeding six years 0%)
#guard PkGlobal.Y2026.Req74BonusSharesCgt.cgtRatePermille "2022-07-01" "2028-12-01" == 0

end PkGlobal.Pins
