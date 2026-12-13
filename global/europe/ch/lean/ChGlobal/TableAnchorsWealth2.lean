/-! GE, JU, TI and AR wealth tariffs, parsed by `the build tools` (A17) from the saved official texts
(ch/law/ARCHIVE_INDEX.tsv), which the parser alone reads:
  wealth_AR_art-052_switzerland-appenzell-ausserrhoden-law.md sha256 9412eec6c68f61fadf991ef0a80ed1ff2bbcd3c6d2a499bc468164dd2f55a69c
  wealth_AR_estv_ar_2025_1000000.json sha256 8f4860cbe172c01ac7027c2a3e2a7e93fa5f6722af2e8c0be983d6b3e4e3ca85
  wealth_AR_estv_ar_2025_250000.json sha256 775f532f6c834f98eab565c8a9f6631f769f789c2f4fce176ab3779666bedead
  wealth_AR_estv_ar_2025_251000.json sha256 2f28f8463f1a6384edf7859a8efd569a3abe383b702aaf95e1be0dc142ed5e47
  wealth_AR_estv_ar_2025_300000.json sha256 a31a443b9064220209a264123e9b6d912e8f9db88181d61275cf9600fbcc5fea
  wealth_AR_estv_ar_2026_300000.json sha256 a31a443b9064220209a264123e9b6d912e8f9db88181d61275cf9600fbcc5fea
  wealth_GE_art-018_v2026_switzerland-geneva-law.md sha256 2e4639bfa004fc17c6f98079cf9df9e66b45716d6d59d8004d252e9fe24e73a7
  wealth_GE_rcepf_d3-08-05_v2025_wb20250121.txt sha256 d2ea92c370024c7ad62fc77cd1348374628fc98ba06dfece47fea0106d6c2496
  wealth_GE_rcepf_d3-08-05_v2026_20261212.txt sha256 4699ac9679e1815638f3cea17fea680869e67a7113b57a1eb342b6f38b8d6f43
  wealth_JU_641.111.23_af2025_rsju_20261212.txt sha256 7a07e74e065b157dd67634b455e6616ef377aff0b0d2acc3267deff8e047e7b8
  wealth_TI_lt580_wb20250915.txt sha256 06b2642f2fac1167d9b20b5b126db070c4eed3c0a2c0916bfc1f8d6ad979ddec
  wealth_TI_lt580_wb20260208.txt sha256 1a27521f6205ca51f69be07d5c7dd5e50e4077fb08e0bd1f6ddf37bde6c522cb
GE RCEPF Art. 18: rows (lower bound CHF, rate, cumulative tax of the bands below in 1/1,000,000 CHF); base rates in
1/1,000,000, additional-tax rates in 1/10,000,000; the parser checks each printed total = previous total + band maximum.
JU: Arrêté 641.111.23 for 2025 (LI Art. 48). TI: LT Art. 49 (same text on 15.9.2025 and 8.2.2026; the parser checks the
printed tax at each category maximum). AR: StG Art. 52; arEstv = (taxable wealth, ESTV FortuneSimpleTaxCanton, CHF).
Do not edit. -/

namespace ChWealthAnchors2

def geBaseRows25 : List (Int × Int × Int) := [(0, 1490, 0), (118399, 1910, 176400000), (236796, 2340, 402550000), (355194, 2550, 679600000), (473592, 2760, 981500000), (710388, 2980, 1635050000), (947183, 3190, 2340700000), (1183978, 3400, 3096100000), (1420774, 3610, 3901200000), (1775967, 3830, 5183450000)]
def geAddTarif25 : List (Int × Int) := [(0, 0), (118399, 956), (236796, 1169), (355194, 2550), (473592, 2763), (710388, 4463), (947183, 4781), (1183978, 6800), (1420774, 7225), (1775967, 9563), (3551933, 11475)]
def geBaseRows26 : List (Int × Int × Int) := [(0, 1490, 0), (118723, 1910, 176900000), (237444, 2340, 403650000), (356166, 2550, 681450000), (474887, 2760, 984200000), (712331, 2980, 1639550000), (949773, 3190, 2347150000), (1187216, 3400, 3104600000), (1424659, 3610, 3911900000), (1780824, 3830, 5197650000)]
def geAddRows26 : List (Int × Int × Int) := [(0, 0, 0), (118723, 956, 0), (237444, 1169, 11350000), (356166, 2550, 25250000), (474887, 2763, 55500000), (712331, 4463, 121100000), (949773, 4781, 227050000), (1187216, 6800, 340550000), (1424659, 7225, 502000000), (1780824, 9563, 759350000), (3561647, 11475, 2462350000)]
def juTarif : List (Int × Int) := [(0, 500), (112000, 750), (448000, 950), (841000, 1100), (1683000, 1200)]
def juFree : Int := 58000
def tiTarif : List (Int × Int) := [(0, 1000), (200000, 2000), (280000, 2500), (700000, 3000), (1380000, 2500)]
def tiFree : Int := 200000
def arLimit : Int := 250000
def arLow : Int := 500
def arHigh : Int := 550
def arEstv : List (Int × Int) := [(250000, 125), (251000, 126), (300000, 153), (1000000, 538)]
def arEstv2026 : List (Int × Int) := [(300000, 153)]

end ChWealthAnchors2
