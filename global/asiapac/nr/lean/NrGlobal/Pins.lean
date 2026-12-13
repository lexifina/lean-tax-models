import NrGlobal.Consumption
open TaxKernel TaxKernel.Global NrGlobal.Consumption

/- Exact-value pins for the 2026 import excise per-litre / per-stick rates and the
   alcohol-strength band edges in `exciseOn`.
   Text: Customs Tariff Act 2014 Schedule 1 (reprint 14 June 2024, in force 2026),
   file law/nr_customs_tariff_sch1_mirror.md, SHA-256 prefix d52c5c3a3153812e.
   Operative words: "2203.00.10 --- of alcoholic strength of 3.5% or less ... $4.80 per lt";
   "2203.00.20 ... exceeding 3.5% ... not exceeding 4.9% ... $5.20 per lt"; "2203.00.30 ... exceeding 4.9% ... $5.90";
   "2204.21.10 ... 10% or less ... $9.00"; "2204.21.20 ... exceeding 10.0% but not exceeding 13.5% ... $9.50";
   "2204.21.30 ... exceeding 13.5% ... $10.50"; "2710.12.10 Motor spirits ... 0.60 per litre";
   "2710.12.30 Diesel fuel automotive and Marine ... 0.60 per litre"; "2402.20 ... $0.45 per stick".
   Input: quantity 19870000 thousandths = 19,870 litres (or sticks). Arithmetic (rounded down to $):
   19870 x 4.80 = 95376; x 5.20 = 103324; x 5.90 = 117233; x 9.00 = 178830; x 9.50 = 188765;
   x 10.50 = 208635; x 0.60 = 11922; x 0.45 = 8941.5 -> 8941.
   abvBp: basis points of alcohol by volume (350 = 3.5 %). -/

-- provenance: statute (Customs Tariff Act 2014 Sch.1 2203.00.10, $4.80/lt at 3.5 % or less: 19870 x 4.80 = 95376)
#guard (exciseOn {good := .beer, amount := 1, quantity := 19870000, abvBp := 350}).map (·.1) == some 95376
-- provenance: statute (Sch.1 2203.00.20, $5.20/lt above 3.5 %: 19870 x 5.20 = 103324)
#guard (exciseOn {good := .beer, amount := 1, quantity := 19870000, abvBp := 351}).map (·.1) == some 103324
-- provenance: statute (Sch.1 2203.00.20, $5.20/lt not exceeding 4.9 %: 19870 x 5.20 = 103324)
#guard (exciseOn {good := .beer, amount := 1, quantity := 19870000, abvBp := 490}).map (·.1) == some 103324
-- provenance: statute (Sch.1 2203.00.30, $5.90/lt above 4.9 %: 19870 x 5.90 = 117233)
#guard (exciseOn {good := .beer, amount := 1, quantity := 19870000, abvBp := 491}).map (·.1) == some 117233
-- provenance: statute (Sch.1 2204.21.10, $9.00/lt at 10 % or less: 19870 x 9.00 = 178830)
#guard (exciseOn {good := .wine, amount := 1, quantity := 19870000, abvBp := 1000}).map (·.1) == some 178830
-- provenance: statute (Sch.1 2204.21.20, $9.50/lt above 10 %: 19870 x 9.50 = 188765)
#guard (exciseOn {good := .wine, amount := 1, quantity := 19870000, abvBp := 1001}).map (·.1) == some 188765
-- provenance: statute (Sch.1 2204.21.20, $9.50/lt not exceeding 13.5 %: 19870 x 9.50 = 188765)
#guard (exciseOn {good := .wine, amount := 1, quantity := 19870000, abvBp := 1350}).map (·.1) == some 188765
-- provenance: statute (Sch.1 2204.21.30, $10.50/lt above 13.5 %: 19870 x 10.50 = 208635)
#guard (exciseOn {good := .wine, amount := 1, quantity := 19870000, abvBp := 1351}).map (·.1) == some 208635
-- provenance: statute (Sch.1 2710.12.10, 0.60 per litre motor spirit: 19870 x 0.60 = 11922)
#guard (exciseOn {good := .petrol, amount := 1, quantity := 19870000}).map (·.1) == some 11922
-- provenance: statute (Sch.1 2710.12.30, 0.60 per litre diesel: 19870 x 0.60 = 11922)
#guard (exciseOn {good := .diesel, amount := 1, quantity := 19870000}).map (·.1) == some 11922
-- provenance: statute (Sch.1 2402.20, $0.45 per stick: 19870 x 0.45 = 8941.5, rounded down 8941)
#guard (exciseOn {good := .cigarettes, amount := 1, quantity := 19870000}).map (·.1) == some 8941
