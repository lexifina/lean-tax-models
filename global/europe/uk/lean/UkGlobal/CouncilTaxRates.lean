import UkGlobal.TableAnchors8
import UkGlobal.TableAnchors25
import UkGlobal.TableAnchorsScotland25
import UkGlobal.TableAnchorsScotland
import UkGlobal.TableAnchors
/-!
# English billing-authority area Band D council tax (2025-26 and 2026-27) and Scottish council tax

* **LGFA 1992 s. 30(1)-(2)** (`https://www.legislation.gov.uk/ukpga/1992/14/section/30/2025-04-01`, point-in-time
  2025-04-01 and `owners/UK/sources/lgfa1992_s30_2026-04-06.html`): "(1) For each financial year and each category of
  dwellings in its area, a billing authority shall, in accordance with subsection (2) below, set an amount of council
  tax. (2) An amount so set shall be calculated by taking the aggregate of— (a) the amount which, in relation to the
  year and the category of dwellings, has been calculated (or last calculated) by the authority in accordance with—
  (i) in the case of a billing authority in England, sections 31A, 31B and 34 to 36 below ... and (b) any amounts
  which ... have been calculated in accordance with sections 42A, 42B and 45 to 47 below and have been stated (or last
  stated) in accordance with section 40 below in precepts issued to the authority by major precepting authorities"
  (and s. 30(10)-(11) for the Greater London Authority).
* **LGFA 1992 s. 5(1)-(2)** (`uk/law/lgfa1992_s5_2025-04-01.html`): bands A-H in proportion "6: 7: 8: 9: 11: 13: 15: 18".
* **2025-26 English billing-authority area Band D amounts** (sub-national level: English billing authority area,
  in force 1 April 2025 to 31 March 2026): MHCLG official statistics "Council Tax levels set by local authorities in
  England 2025 to 2026" (revised), Table 9 "Area council tax for a dwelling occupied by two adults by band 2025 to 2026"
  (`uk/law/ct_levels_2025-26_tables1-9.ods`, SHA-256 `7d9f98b6c152d276d7fb672db0a7cec866df24e175bb28ebb55cbe845a8afbc3`),
  verified identical on all 296 authorities to CTR1 Line 17 "Average (Band D 2 adult equivalent) council tax for area of
  the billing authority including both local and major precepts" (`owners/UK/sources/mhclg_ct_table10_2025-26.ods`,
  SHA-256 `79766eb7b591a4f49e1e9f95cb6b0a232c7a9165945de9acb076769c002e6e5c`).
* **2026-27 English billing-authority area Band D amounts** (sub-national level: English billing authority area,
  in force 1 April 2026 to 31 March 2027): MHCLG "Council Tax levels: Local Authority Level data for 2026-27"
  (published 25 March 2026, `owners/UK/sources/mhclg_ct_table10_2026-27.ods`,
  SHA-256 `b5b8345743fb722e48699243d1654a3e35b96c89a14c6eb26888035c3e38feb0`), `Data_Billing` column 37:
  "17. Average (Band D 2 adult equivalent) council tax for area of the billing authority including both local and major
  precepts. (Lines 8+ 16(a) + 16(b) + 16(c) +16(d))".
-/
namespace UkGlobal.CouncilTaxRates

/-- 2025-26 English billing-authority amounts (MHCLG Tables 8a/8c) retained for areas not yet migrated to the statutory aggregate. -/
def bandDByONS : List (String × Int) := [
  ("E06000001", 208344),
  ("E06000002", 207434),
  ("E06000003", 199449),
  ("E06000004", 203898),
  ("E06000005", 195911),
  ("E06000006", 184666),
  ("E06000007", 186779),
  ("E06000008", 196493),
  ("E06000009", 202508),
  ("E06000010", 178442),
  ("E06000011", 187538),
  ("E06000012", 195204),
  ("E06000013", 180036),
  ("E06000014", 173105),
  ("E06000015", 180874),
  ("E06000016", 202084),
  ("E06000017", 221895),
  ("E06000018", 226288),
  ("E06000019", 196936),
  ("E06000020", 161367),
  ("E06000021", 169900),
  ("E06000022", 182306),
  ("E06000023", 220026),
  ("E06000024", 179375),
  ("E06000025", 193133),
  ("E06000026", 193254),
  ("E06000027", 194696),
  ("E06000030", 177778),
  ("E06000031", 174942),
  ("E06000032", 192362),
  ("E06000033", 179874),
  ("E06000034", 179712),
  ("E06000035", 184232),
  ("E06000036", 169677),
  ("E06000037", 192141),
  ("E06000038", 211752),
  ("E06000039", 192309),
  ("E06000040", 142034),
  ("E06000041", 193104),
  ("E06000042", 175972),
  ("E06000043", 207675),
  ("E06000044", 181762),
  ("E06000045", 190314),
  ("E06000046", 200370),
  ("E06000047", 203070),
  ("E06000049", 188204),
  ("E06000050", 197809),
  ("E06000051", 180667),
  ("E06000052", 198720),
  ("E06000054", 188699),
  ("E06000055", 191569),
  ("E06000056", 183974),
  ("E06000057", 217103),
  ("E06000058", 185541),
  ("E06000059", 210105),
  ("E06000060", 194065),
  ("E06000061", 182706),
  ("E06000062", 186698),
  ("E06000063", 190746),
  ("E06000064", 191897),
  ("E06000065", 193954),
  ("E06000066", 185832),
  ("E07000008", 23213),
  ("E07000009", 14214),
  ("E07000010", 25479),
  ("E07000011", 16586),
  ("E07000012", 17540),
  ("E07000032", 19785),
  ("E07000033", 20895),
  ("E07000034", 19651),
  ("E07000035", 24407),
  ("E07000036", 22022),
  ("E07000037", 22419),
  ("E07000038", 21667),
  ("E07000039", 18524),
  ("E07000040", 17178),
  ("E07000041", 18576),
  ("E07000042", 23912),
  ("E07000043", 21668),
  ("E07000044", 19666),
  ("E07000045", 20228),
  ("E07000046", 19517),
  ("E07000047", 26941),
  ("E07000061", 28604),
  ("E07000062", 30769),
  ("E07000063", 23499),
  ("E07000064", 23110),
  ("E07000065", 22114),
  ("E07000066", 30456),
  ("E07000067", 20601),
  ("E07000068", 21700),
  ("E07000069", 29016),
  ("E07000070", 22807),
  ("E07000071", 22444),
  ("E07000072", 17199),
  ("E07000073", 28890),
  ("E07000074", 23201),
  ("E07000075", 26766),
  ("E07000076", 19952),
  ("E07000077", 18202),
  ("E07000078", 24479),
  ("E07000079", 15893),
  ("E07000080", 21195),
  ("E07000081", 23704),
  ("E07000082", 24308),
  ("E07000083", 14936),
  ("E07000084", 14642),
  ("E07000085", 15192),
  ("E07000086", 14378),
  ("E07000087", 19142),
  ("E07000088", 26301),
  ("E07000089", 20410),
  ("E07000090", 23976),
  ("E07000091", 20577),
  ("E07000092", 23969),
  ("E07000093", 17560),
  ("E07000094", 18851),
  ("E07000095", 16324),
  ("E07000096", 23615),
  ("E07000098", 21006),
  ("E07000099", 26778),
  ("E07000102", 20636),
  ("E07000103", 30851),
  ("E07000105", 19358),
  ("E07000106", 24705),
  ("E07000107", 18864),
  ("E07000108", 22077),
  ("E07000109", 23796),
  ("E07000110", 30168),
  ("E07000111", 25101),
  ("E07000112", 30481),
  ("E07000113", 20664),
  ("E07000114", 27105),
  ("E07000115", 24530),
  ("E07000116", 21120),
  ("E07000117", 34458),
  ("E07000118", 21599),
  ("E07000119", 23217),
  ("E07000120", 27646),
  ("E07000121", 26430),
  ("E07000122", 30752),
  ("E07000123", 36445),
  ("E07000124", 17069),
  ("E07000125", 31766),
  ("E07000126", 23678),
  ("E07000127", 23858),
  ("E07000128", 23308),
  ("E07000129", 19479),
  ("E07000130", 17310),
  ("E07000131", 18329),
  ("E07000132", 15987),
  ("E07000133", 23776),
  ("E07000134", 18403),
  ("E07000135", 26164),
  ("E07000136", 26155),
  ("E07000137", 17154),
  ("E07000138", 31698),
  ("E07000139", 20005),
  ("E07000140", 21576),
  ("E07000141", 18937),
  ("E07000142", 24876),
  ("E07000143", 12046),
  ("E07000144", 13616),
  ("E07000145", 19249),
  ("E07000146", 16913),
  ("E07000147", 17352),
  ("E07000148", 30611),
  ("E07000149", 17514),
  ("E07000170", 20713),
  ("E07000171", 20590),
  ("E07000172", 19366),
  ("E07000173", 19450),
  ("E07000174", 20654),
  ("E07000175", 19860),
  ("E07000176", 18294),
  ("E07000177", 15850),
  ("E07000178", 35672),
  ("E07000179", 15124),
  ("E07000180", 16169),
  ("E07000181", 12938),
  ("E07000192", 25130),
  ("E07000193", 21573),
  ("E07000194", 19785),
  ("E07000195", 22304),
  ("E07000196", 14534),
  ("E07000197", 17875),
  ("E07000198", 18596),
  ("E07000199", 20876),
  ("E07000200", 19373),
  ("E07000202", 41958),
  ("E07000203", 17503),
  ("E07000207", 25814),
  ("E07000208", 23292),
  ("E07000209", 20409),
  ("E07000210", 21128),
  ("E07000211", 26487),
  ("E07000212", 19614),
  ("E07000213", 22886),
  ("E07000214", 26033),
  ("E07000215", 25232),
  ("E07000216", 21386),
  ("E07000217", 29811),
  ("E07000218", 24275),
  ("E07000219", 27147),
  ("E07000220", 22363),
  ("E07000221", 16912),
  ("E07000222", 18760),
  ("E07000223", 34371),
  ("E07000224", 21462),
  ("E07000225", 19206),
  ("E07000226", 23904),
  ("E07000227", 18259),
  ("E07000228", 19643),
  ("E07000229", 27567),
  ("E07000234", 25748),
  ("E07000235", 18260),
  ("E07000236", 27764),
  ("E07000237", 21945),
  ("E07000238", 12821),
  ("E07000239", 25058),
  ("E07000240", 20800),
  ("E07000241", 24471),
  ("E07000242", 20104),
  ("E07000243", 24641),
  ("E07000244", 19215),
  ("E07000245", 20367),
  ("E08000001", 186026),
  ("E08000002", 201533),
  ("E08000003", 178378),
  ("E08000004", 205375),
  ("E08000005", 205884),
  ("E08000006", 205277),
  ("E08000007", 207606),
  ("E08000008", 191199),
  ("E08000009", 172159),
  ("E08000010", 163090),
  ("E08000011", 193251),
  ("E08000012", 214723),
  ("E08000013", 188175),
  ("E08000014", 204354),
  ("E08000015", 198244),
  ("E08000017", 171555),
  ("E08000018", 187063),
  ("E08000021", 211564),
  ("E08000022", 204050),
  ("E08000023", 201523),
  ("E08000024", 179598),
  ("E08000025", 192731),
  ("E08000026", 210342),
  ("E08000027", 172888),
  ("E08000028", 182376),
  ("E08000029", 175566),
  ("E08000030", 218858),
  ("E08000031", 210429),
  ("E08000032", 187188),
  ("E08000033", 193751),
  ("E08000034", 196440),
  ("E08000035", 181313),
  ("E08000036", 180173),
  ("E08000037", 228222),
  ("E08000038", 187842),
  ("E08000039", 202899),
  ("E09000002", 160776),
  ("E09000003", 154514),
  ("E09000004", 176765),
  ("E09000005", 164277),
  ("E09000006", 155208),
  ("E09000007", 161631),
  ("E09000008", 199010),
  ("E09000009", 155064),
  ("E09000010", 167364),
  ("E09000011", 152143),
  ("E09000012", 147613),
  ("E09000013", 96104),
  ("E09000014", 171756),
  ("E09000015", 190548),
  ("E09000016", 182317),
  ("E09000017", 146200),
  ("E09000018", 159544),
  ("E09000019", 152172),
  ("E09000020", 110121),
  ("E09000021", 199896),
  ("E09000022", 146357),
  ("E09000023", 164475),
  ("E09000024", 160405),
  ("E09000025", 136558),
  ("E09000026", 169929),
  ("E09000027", 188169),
  ("E09000028", 138752),
  ("E09000029", 177934),
  ("E09000030", 126419),
  ("E09000031", 178727),
  ("E09000032", 50737),
  ("E09000033", 52724)
]

set_option maxRecDepth 100000 in
-- provenance: statute (expected table parsed from the official source law/mhclg_ct_levels_2025-26_tables1-9_revised.ods (Tables 8a, 8c), sha256 7d9f98b6c152d276d7fb672db0a7cec866df24e175bb28ebb55cbe845a8afbc3; parser the build tools)
/-- Every one of the 294 retained 2025-26 billing-authority amounts is MHCLG's Table 8a / 8c figure (excluding parish
precepts) for that authority. -/
theorem bandDByONS_matches_source :
    bandDByONS.length = 294 ∧ bandDByONS.all (fun r => UkTableAnchors.expectedBandD8ac25.contains r) = true := by
  decide +kernel

/-- LGFA 1992 s. 30(1)–(2): 2025-26 English area Band D in pence, MHCLG CTR1 Line 17:
“Average (Band D 2 adult equivalent) council tax for area of the billing authority including both local and major precepts.” -/
def areaBandDByONS25 : List (String × Int) := [
  ("E06000008", 233717), -- Blackburn with Darwen: CTR1 Line 17 GBP 2337.17
  ("E06000009", 239221), -- Blackpool: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2392.21 including major precepts; no local precept
  ("E06000013", 223809), -- North Lincolnshire: CTR1 Line 17 GBP 2238.09
  ("E06000015", 219575), -- Derby: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2195.75 including major precepts; no local precept
  ("E06000016", 240772), -- Leicester: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2407.72 including major precepts; no local precept
  ("E06000020", 214619), -- Telford and Wrekin: CTR1 Line 17 GBP 2146.19
  ("E06000021", 207834), -- Stoke-on-Trent: CTR1 Line 17 GBP 2078.34
  ("E06000030", 231763), -- Swindon: CTR1 Line 17 GBP 2317.63
  ("E06000033", 215465), -- Southend-on-Sea: CTR1 Line 17 GBP 2154.65
  ("E06000034", 214506), -- Thurrock: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2145.06 including major precepts; no local precept
  ("E06000038", 248711), -- Reading: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2487.11 including major precepts; no local precept
  ("E06000044", 218092), -- Portsmouth: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2180.92 including major precepts; no local precept
  ("E06000045", 226644), -- Southampton: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2266.44 including major precepts; no local precept
  ("E06000049", 233261), -- Cheshire East: CTR1 Line 17 GBP 2332.61
  ("E06000050", 239203), -- Cheshire West and Chester: CTR1 Line 17 GBP 2392.03
  ("E06000053", 195003), -- Isles of Scilly: CTR1 Line 17 GBP 1950.03
  ("E06000055", 235094), -- Bedford: CTR1 Line 17 GBP 2350.94
  ("E06000056", 239414), -- Central Bedfordshire: CTR1 Line 17 GBP 2394.14
  ("E06000057", 246463), -- Northumberland: CTR1 Line 17 GBP 2464.63
  ("E06000058", 226478), -- Bournemouth, Christchurch and Poole: CTR1 Line 17 GBP 2264.78
  ("E06000063", 239390), -- Cumberland: CTR1 Line 17 GBP 2393.90
  ("E06000064", 238900), -- Westmorland and Furness: CTR1 Line 17 GBP 2389.00
  ("E07000036", 226006), -- Erewash: CTR1 Line 17 GBP 2260.06
  ("E07000042", 252117), -- Mid Devon: CTR1 Line 17 GBP 2521.17
  ("E07000043", 251466), -- North Devon: CTR1 Line 17 GBP 2514.66
  ("E07000061", 253249), -- Eastbourne: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2532.49 including major precepts; no local precept
  ("E07000062", 255414), -- Hastings: CTR1 Line 17 GBP 2554.14
  ("E07000068", 216672), -- Brentwood: CTR1 Line 17 GBP 2166.72
  ("E07000073", 221643), -- Harlow: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2216.43 including major precepts; no local precept
  ("E07000075", 226800), -- Rochford: CTR1 Line 17 GBP 2268.00
  ("E07000076", 217846), -- Tendring: CTR1 Line 17 GBP 2178.46
  ("E07000081", 224616), -- Gloucester: CTR1 Line 17 GBP 2246.16
  ("E07000084", 214787), -- Basingstoke and Deane: CTR1 Line 17 GBP 2147.87
  ("E07000088", 223614), -- Gosport: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2236.14 including major precepts; no local precept
  ("E07000090", 221289), -- Havant: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2212.89 including major precepts; no local precept
  ("E07000095", 219811), -- Broxbourne: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2198.11 including major precepts; no local precept
  ("E07000107", 228055), -- Dartford: CTR1 Line 17 GBP 2280.55
  ("E07000118", 234285), -- Chorley: CTR1 Line 17 GBP 2342.85
  ("E07000125", 242437), -- Rossendale: CTR1 Line 17 GBP 2424.37
  ("E07000128", 236573), -- Wyre: CTR1 Line 17 GBP 2365.73
  ("E07000129", 240677), -- Blaby: CTR1 Line 17 GBP 2406.77
  ("E07000133", 235068), -- Melton: CTR1 Line 17 GBP 2350.68
  ("E07000134", 233810), -- North West Leicestershire: CTR1 Line 17 GBP 2338.10
  ("E07000135", 233002), -- Oadby and Wigston: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2330.02 including major precepts; no local precept
  ("E07000138", 226098), -- Lincoln: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2260.98 including major precepts; no local precept
  ("E07000140", 220531), -- South Holland: CTR1 Line 17 GBP 2205.31
  ("E07000141", 218695), -- South Kesteven: CTR1 Line 17 GBP 2186.95
  ("E07000142", 227977), -- West Lindsey: CTR1 Line 17 GBP 2279.77
  ("E07000143", 232859), -- Breckland: CTR1 Line 17 GBP 2328.59
  ("E07000178", 255713), -- Oxford: CTR1 Line 17 GBP 2557.13
  ("E07000208", 241684), -- Epsom and Ewell: CTR1 Line 17 GBP 2416.84
  ("E07000212", 238006), -- Runnymede: CTR1 Line 17 GBP 2380.06
  ("E07000214", 246786), -- Surrey Heath: CTR1 Line 17 GBP 2467.86
  ("E07000219", 239813), -- Nuneaton and Bedworth: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2398.13 including major precepts; no local precept
  ("E07000221", 237991), -- Stratford-on-Avon: CTR1 Line 17 GBP 2379.91
  ("E07000226", 230649), -- Crawley: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2306.49 including major precepts; no local precept
  ("E07000229", 234312), -- Worthing: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2343.12 including major precepts; no local precept
  ("E07000235", 228082), -- Malvern Hills: CTR1 Line 17 GBP 2280.82
  ("E07000238", 220098), -- Wychavon: CTR1 Line 17 GBP 2200.98
  ("E08000002", 241458), -- Bury: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2414.58 including major precepts; no local precept
  ("E08000005", 245809), -- Rochdale: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2458.09 including major precepts; no local precept
  ("E08000006", 245202), -- Salford: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2452.02 including major precepts; no local precept
  ("E08000007", 247531), -- Stockport: CTR1 Line 17 GBP 2475.31
  ("E08000008", 231180), -- Tameside: CTR1 Line 17 GBP 2311.80
  ("E08000010", 203128), -- Wigan: CTR1 Line 17 GBP 2031.28
  ("E08000013", 228853), -- St Helens: CTR1 Line 17 GBP 2288.53
  ("E08000015", 238166), -- Wirral: CTR1 Line 17 GBP 2381.66
  ("E08000018", 228326), -- Rotherham: CTR1 Line 17 GBP 2283.26
  ("E08000022", 233645), -- North Tyneside: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2336.45 including major precepts; no local precept
  ("E08000027", 203857), -- Dudley: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2038.57 including major precepts; no local precept
  ("E08000028", 213345), -- Sandwell: CTR1 Line 17 GBP 2133.45
  ("E08000029", 208781), -- Solihull: CTR1 Line 17 GBP 2087.81
  ("E08000030", 249827), -- Walsall: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2498.27 including major precepts; no local precept
  ("E08000031", 241398), -- Wolverhampton: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2413.98 including major precepts; no local precept
  ("E08000036", 218593), -- Wakefield: CTR1 Line 17 GBP 2185.93
  ("E08000038", 224135), -- Barnsley: CTR1 Line 17 GBP 2241.35
  ("E09000001", 127407), -- City of London: CTR1 Line 17 GBP 1274.07
  ("E09000002", 209814), -- Barking and Dagenham: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2098.14 including major precepts; no local precept
  ("E09000004", 225803), -- Bexley: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2258.03 including major precepts; no local precept
  ("E09000005", 213315), -- Brent: CTR1 Line 17 GBP 2133.15
  ("E09000009", 204102), -- Ealing: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2041.02 including major precepts; no local precept
  ("E09000015", 239586), -- Harrow: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2395.86 including major precepts; no local precept
  ("E09000016", 231355), -- Havering: CTR1 Line 17 GBP 2313.55
  ("E09000017", 195238), -- Hillingdon: CTR1 Line 17 GBP 1952.38
  ("E09000018", 208582), -- Hounslow: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2085.82 including major precepts; no local precept
  ("E09000020", 159159), -- Kensington and Chelsea: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 1591.59 including major precepts; no local precept
  ("E09000021", 248934), -- Kingston upon Thames: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2489.34 including major precepts; no local precept
  ("E09000022", 195395), -- Lambeth: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 1953.95 including major precepts; no local precept
  ("E09000023", 213513), -- Lewisham: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2135.13 including major precepts; no local precept
  ("E09000026", 218967), -- Redbridge: CTR1 Line 17 GBP 2189.67
  ("E09000027", 237207), -- Richmond upon Thames: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2372.07 including major precepts; no local precept
  ("E09000029", 226972), -- Sutton: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2269.72 including major precepts; no local precept
  ("E09000030", 175457), -- Tower Hamlets: CTR1 Line 17 GBP 1754.57
  ("E09000032", 99775), -- Wandsworth: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 997.75 including major precepts; no local precept
  ("E09000033", 101900), -- Westminster: CTR1 Line 17 GBP 1019.00
  ("E06000001", 249853), -- Hartlepool: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2498.53 including major and local precepts
  ("E06000002", 248765), -- Middlesbrough: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2487.65 including major and local precepts
  ("E06000003", 242447), -- Redcar and Cleveland: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2424.47 including major and local precepts
  ("E06000004", 246874), -- Stockton-on-Tees: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2468.74 including major and local precepts
  ("E06000005", 237160), -- Darlington: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2371.60 including major and local precepts
  ("E06000006", 224934), -- Halton: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2249.34 including major and local precepts
  ("E06000007", 228140), -- Warrington: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2281.40 including major and local precepts
  ("E06000010", 218252), -- Kingston upon Hull: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2182.52 including major and local precepts
  ("E06000011", 234355), -- East Riding of Yorkshire: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2343.55 including major and local precepts
  ("E06000012", 237101), -- North East Lincolnshire: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2371.01 including major and local precepts
  ("E06000014", 217505), -- York: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2175.05 including major and local precepts
  ("E06000017", 267101), -- Rutland: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2671.01 including major and local precepts
  ("E06000018", 265619), -- Nottingham: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2656.19 including major and local precepts
  ("E06000019", 244917), -- Herefordshire: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2449.17 including major and local precepts
  ("E06000022", 226580), -- Bath and North East Somerset: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2265.80 including major and local precepts
  ("E06000023", 258389), -- Bristol: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2583.89 including major and local precepts
  ("E06000024", 229494), -- North Somerset: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2294.94 including major and local precepts
  ("E06000025", 242790), -- South Gloucestershire: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2427.90 including major and local precepts
  ("E06000026", 232542), -- Plymouth: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2325.42 including major and local precepts
  ("E06000027", 235064), -- Torbay: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2350.64 including major and local precepts
  ("E06000031", 218572), -- Peterborough: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2185.72 including major and local precepts
  ("E06000032", 232043), -- Luton: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2320.43 including major and local precepts
  ("E06000035", 221538), -- Medway: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2215.38 including major and local precepts
  ("E06000036", 215521), -- Bracknell Forest: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2155.21 including major and local precepts
  ("E06000037", 238284), -- West Berkshire: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2382.84 including major and local precepts
  ("E06000039", 229855), -- Slough: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2298.55 including major and local precepts
  ("E06000040", 182350), -- Windsor and Maidenhead: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 1823.50 including major and local precepts
  ("E06000041", 237611), -- Wokingham: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2376.11 including major and local precepts
  ("E06000042", 225798), -- Milton Keynes: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2257.98 including major and local precepts
  ("E06000043", 245678), -- Brighton and Hove: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2456.78 including major and local precepts
  ("E06000046", 249336), -- Isle of Wight: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2493.36 including major and local precepts
  ("E06000047", 255117), -- Durham: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2551.17 including major and local precepts
  ("E06000051", 231880), -- Shropshire: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2318.80 including major and local precepts
  ("E06000052", 245992), -- Cornwall: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2459.92 including major and local precepts
  ("E06000054", 244340), -- Wiltshire: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2443.40 including major and local precepts
  ("E06000059", 263030), -- Dorset: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2630.30 including major and local precepts
  ("E06000060", 240153), -- Buckinghamshire: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2401.53 including major and local precepts
  ("E06000061", 230193), -- North Northamptonshire: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2301.93 including major and local precepts
  ("E06000062", 236251), -- West Northamptonshire: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2362.51 including major and local precepts
  ("E06000065", 241826), -- North Yorkshire: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2418.26 including major and local precepts
  ("E06000066", 243862), -- Somerset: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2438.62 including major and local precepts
  ("E07000008", 235541), -- Cambridge: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2355.41 including major and local precepts
  ("E07000009", 237413), -- East Cambridgeshire: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2374.13 including major and local precepts
  ("E07000010", 243281), -- Fenland: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2432.81 including major and local precepts
  ("E07000011", 243967), -- Huntingdonshire: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2439.67 including major and local precepts
  ("E07000012", 241452), -- South Cambridgeshire: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2414.52 including major and local precepts
  ("E07000032", 229798), -- Amber Valley: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2297.98 including major and local precepts
  ("E07000033", 244751), -- Bolsover: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2447.51 including major and local precepts
  ("E07000034", 223312), -- Chesterfield: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2233.12 including major and local precepts
  ("E07000035", 233242), -- Derbyshire Dales: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2332.42 including major and local precepts
  ("E07000037", 227552), -- High Peak: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2275.52 including major and local precepts
  ("E07000038", 235493), -- North East Derbyshire: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2354.93 including major and local precepts
  ("E07000039", 223186), -- South Derbyshire: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2231.86 including major and local precepts
  ("E07000040", 246140), -- East Devon: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2461.40 including major and local precepts
  ("E07000041", 237990), -- Exeter: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2379.90 including major and local precepts
  ("E07000044", 249175), -- South Hams: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2491.75 including major and local precepts
  ("E07000045", 251283), -- Teignbridge: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2512.83 including major and local precepts
  ("E07000046", 247912), -- Torridge: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2479.12 including major and local precepts
  ("E07000047", 257429), -- West Devon: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2574.29 including major and local precepts
  ("E07000063", 262739), -- Lewes: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2627.39 including major and local precepts
  ("E07000064", 256129), -- Rother: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2561.29 including major and local precepts
  ("E07000065", 260844), -- Wealden: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2608.44 including major and local precepts
  ("E07000066", 224463), -- Basildon: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2244.63 including major and local precepts
  ("E07000067", 219467), -- Braintree: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2194.67 including major and local precepts
  ("E07000069", 222721), -- Castle Point: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2227.21 including major and local precepts
  ("E07000070", 220697), -- Chelmsford: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2206.97 including major and local precepts
  ("E07000071", 219208), -- Colchester: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2192.08 including major and local precepts
  ("E07000072", 218669), -- Epping Forest: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2186.69 including major and local precepts
  ("E07000074", 223283), -- Maldon: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2232.83 including major and local precepts
  ("E07000077", 223745), -- Uttlesford: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2237.45 including major and local precepts
  ("E07000078", 225828), -- Cheltenham: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2258.28 including major and local precepts
  ("E07000079", 227670), -- Cotswold: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2276.70 including major and local precepts
  ("E07000080", 232688), -- Forest of Dean: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2326.88 including major and local precepts
  ("E07000082", 236937), -- Stroud: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2369.37 including major and local precepts
  ("E07000083", 222655), -- Tewkesbury: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2226.55 including major and local precepts
  ("E07000085", 223164), -- East Hampshire: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2231.64 including major and local precepts
  ("E07000086", 222768), -- Eastleigh: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2227.68 including major and local precepts
  ("E07000087", 216455), -- Fareham: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2164.55 including major and local precepts
  ("E07000089", 228515), -- Hart: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2285.15 including major and local precepts
  ("E07000091", 230337), -- New Forest: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2303.37 including major and local precepts
  ("E07000092", 221282), -- Rushmoor: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2212.82 including major and local precepts
  ("E07000093", 219653), -- Test Valley: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2196.53 including major and local precepts
  ("E07000094", 225122), -- Winchester: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2251.22 including major and local precepts
  ("E07000096", 229423), -- Dacorum: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2294.23 including major and local precepts
  ("E07000098", 228922), -- Hertsmere: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2289.22 including major and local precepts
  ("E07000099", 233261), -- North Hertfordshire: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2332.61 including major and local precepts
  ("E07000102", 230647), -- Three Rivers: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2306.47 including major and local precepts
  ("E07000103", 234338), -- Watford: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2343.38 including major and local precepts
  ("E07000105", 231119), -- Ashford: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2311.19 including major and local precepts
  ("E07000106", 232173), -- Canterbury: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2321.73 including major and local precepts
  ("E07000108", 236445), -- Dover: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2364.45 including major and local precepts
  ("E07000109", 231306), -- Gravesham: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2313.06 including major and local precepts
  ("E07000110", 240378), -- Maidstone: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2403.78 including major and local precepts
  ("E07000111", 241944), -- Sevenoaks: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2419.44 including major and local precepts
  ("E07000112", 243735), -- Folkestone and Hythe: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2437.35 including major and local precepts
  ("E07000113", 230572), -- Swale: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2305.72 including major and local precepts
  ("E07000114", 239123), -- Thanet: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2391.23 including major and local precepts
  ("E07000115", 237477), -- Tonbridge and Malling: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2374.77 including major and local precepts
  ("E07000116", 234720), -- Tunbridge Wells: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2347.20 including major and local precepts
  ("E07000117", 245583), -- Burnley: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2455.83 including major and local precepts
  ("E07000119", 238778), -- Fylde: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2387.78 including major and local precepts
  ("E07000120", 238002), -- Hyndburn: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2380.02 including major and local precepts
  ("E07000121", 240750), -- Lancaster: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2407.50 including major and local precepts
  ("E07000122", 253519), -- Pendle: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2535.19 including major and local precepts
  ("E07000123", 247785), -- Preston: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2477.85 including major and local precepts
  ("E07000124", 229958), -- Ribble Valley: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2299.58 including major and local precepts
  ("E07000126", 235212), -- South Ribble: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2352.12 including major and local precepts
  ("E07000127", 236212), -- West Lancashire: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2362.12 including major and local precepts
  ("E07000130", 232750), -- Charnwood: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2327.50 including major and local precepts
  ("E07000131", 232496), -- Harborough: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2324.96 including major and local precepts
  ("E07000132", 230414), -- Hinckley and Bosworth: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2304.14 including major and local precepts
  ("E07000136", 223662), -- Boston: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2236.62 including major and local precepts
  ("E07000137", 220157), -- East Lindsey: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2201.57 including major and local precepts
  ("E07000139", 226106), -- North Kesteven: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2261.06 including major and local precepts
  ("E07000144", 232799), -- Broadland: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2327.99 including major and local precepts
  ("E07000145", 230513), -- Great Yarmouth: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2305.13 including major and local precepts
  ("E07000146", 231863), -- Kings Lynn and West Norfolk: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2318.63 including major and local precepts
  ("E07000147", 234113), -- North Norfolk: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2341.13 including major and local precepts
  ("E07000148", 239159), -- Norwich: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2391.59 including major and local precepts
  ("E07000149", 236789), -- South Norfolk: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2367.89 including major and local precepts
  ("E07000170", 250663), -- Ashfield: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2506.63 including major and local precepts
  ("E07000171", 253953), -- Bassetlaw: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2539.53 including major and local precepts
  ("E07000172", 251620), -- Broxtowe: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2516.20 including major and local precepts
  ("E07000173", 250709), -- Gedling: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2507.09 including major and local precepts
  ("E07000174", 249840), -- Mansfield: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2498.40 including major and local precepts
  ("E07000175", 258222), -- Newark and Sherwood: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2582.22 including major and local precepts
  ("E07000176", 253150), -- Rushcliffe: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2531.50 including major and local precepts
  ("E07000177", 246387), -- Cherwell: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2463.87 including major and local precepts
  ("E07000179", 247444), -- South Oxfordshire: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2474.44 including major and local precepts
  ("E07000180", 245682), -- Vale of White Horse: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2456.82 including major and local precepts
  ("E07000181", 244388), -- West Oxfordshire: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2443.88 including major and local precepts
  ("E07000192", 228230), -- Cannock Chase: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2282.30 including major and local precepts
  ("E07000193", 225748), -- East Staffordshire: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2257.48 including major and local precepts
  ("E07000194", 225921), -- Lichfield: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2259.21 including major and local precepts
  ("E07000195", 224485), -- Newcastle-under-Lyme: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2244.85 including major and local precepts
  ("E07000196", 221966), -- South Staffordshire: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2219.66 including major and local precepts
  ("E07000197", 221078), -- Stafford: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2210.78 including major and local precepts
  ("E07000198", 224043), -- Staffordshire Moorlands: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2240.43 including major and local precepts
  ("E07000199", 220981), -- Tamworth: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2209.81 including major and local precepts
  ("E07000200", 223316), -- Babergh: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2233.16 including major and local precepts
  ("E07000202", 235854), -- Ipswich: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2358.54 including major and local precepts
  ("E07000203", 220843), -- Mid Suffolk: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2208.43 including major and local precepts
  ("E07000207", 244292), -- Elmbridge: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2442.92 including major and local precepts
  ("E07000209", 242889), -- Guildford: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2428.89 including major and local precepts
  ("E07000210", 240575), -- Mole Valley: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2405.75 including major and local precepts
  ("E07000211", 245920), -- Reigate and Banstead: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2459.20 including major and local precepts
  ("E07000213", 241278), -- Spelthorne: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2412.78 including major and local precepts
  ("E07000215", 247162), -- Tandridge: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2471.62 including major and local precepts
  ("E07000216", 248385), -- Waverley: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2483.85 including major and local precepts
  ("E07000217", 248203), -- Woking: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2482.03 including major and local precepts
  ("E07000218", 243178), -- North Warwickshire: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2431.78 including major and local precepts
  ("E07000220", 237804), -- Rugby: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2378.04 including major and local precepts
  ("E07000222", 235653), -- Warwick: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2356.53 including major and local precepts
  ("E07000223", 243250), -- Adur: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2432.50 including major and local precepts
  ("E07000224", 237109), -- Arun: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2371.09 including major and local precepts
  ("E07000225", 234640), -- Chichester: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2346.40 including major and local precepts
  ("E07000227", 232154), -- Horsham: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2321.54 including major and local precepts
  ("E07000228", 235649), -- Mid Sussex: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2356.49 including major and local precepts
  ("E07000234", 230272), -- Bromsgrove: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2302.72 including major and local precepts
  ("E07000236", 228933), -- Redditch: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2289.33 including major and local precepts
  ("E07000237", 223393), -- Worcester: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2233.93 including major and local precepts
  ("E07000239", 232749), -- Wyre Forest: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2327.49 including major and local precepts
  ("E07000240", 230595), -- St Albans: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2305.95 including major and local precepts
  ("E07000241", 233346), -- Welwyn Hatfield: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2333.46 including major and local precepts
  ("E07000242", 233963), -- East Hertfordshire: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2339.63 including major and local precepts
  ("E07000243", 228128), -- Stevenage: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2281.28 including major and local precepts
  ("E07000244", 222236), -- East Suffolk: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2222.36 including major and local precepts
  ("E07000245", 224300), -- West Suffolk: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2243.00 including major and local precepts
  ("E08000001", 226653), -- Bolton: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2266.53 including major and local precepts
  ("E08000003", 218303), -- Manchester: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2183.03 including major and local precepts
  ("E08000004", 245940), -- Oldham: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2459.40 including major and local precepts
  ("E08000009", 212254), -- Trafford: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2122.54 including major and local precepts
  ("E08000011", 237128), -- Knowsley: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2371.28 including major and local precepts
  ("E08000012", 254645), -- Liverpool: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2546.45 including major and local precepts
  ("E08000014", 246092), -- Sefton: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2460.92 including major and local precepts
  ("E08000017", 211050), -- Doncaster: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2110.50 including major and local precepts
  ("E08000021", 241315), -- Newcastle upon Tyne: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2413.15 including major and local precepts
  ("E08000023", 231118), -- South Tyneside: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2311.18 including major and local precepts
  ("E08000024", 209279), -- Sunderland: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2092.79 including major and local precepts
  ("E08000025", 224541), -- Birmingham: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2245.41 including major and local precepts
  ("E08000026", 241368), -- Coventry: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2413.68 including major and local precepts
  ("E08000032", 224615), -- Bradford: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2246.15 including major and local precepts
  ("E08000033", 230233), -- Calderdale: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2302.33 including major and local precepts
  ("E08000034", 232176), -- Kirklees: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2321.76 including major and local precepts
  ("E08000035", 217239), -- Leeds: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2172.39 including major and local precepts
  ("E08000037", 257846), -- Gateshead: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2578.46 including major and local precepts
  ("E08000039", 238876), -- Sheffield: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2388.76 including major and local precepts
  ("E09000003", 203552), -- Barnet: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2035.52 including major and local precepts
  ("E09000006", 204246), -- Bromley: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2042.46 including major and local precepts
  ("E09000007", 210669), -- Camden: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2106.69 including major and local precepts
  ("E09000008", 248048), -- Croydon: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2480.48 including major and local precepts
  ("E09000010", 216402), -- Enfield: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2164.02 including major and local precepts
  ("E09000011", 201181), -- Greenwich: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2011.81 including major and local precepts
  ("E09000012", 196651), -- Hackney: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 1966.51 including major and local precepts
  ("E09000013", 145142), -- Hammersmith and Fulham: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 1451.42 including major and local precepts
  ("E09000014", 220794), -- Haringey: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2207.94 including major and local precepts
  ("E09000019", 201210), -- Islington: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2012.10 including major and local precepts
  ("E09000024", 209443), -- Merton: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2094.43 including major and local precepts
  ("E09000025", 185596), -- Newham: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 1855.96 including major and local precepts
  ("E09000028", 187790), -- Southwark: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 1877.90 including major and local precepts
  ("E09000031", 227765), -- Waltham Forest: LGFA 1992 s. 30(2), CTR1 Line 17 GBP 2277.65 including major and local precepts
]

set_option maxRecDepth 100000 in
-- source: MHCLG, Council Tax levels set by local authorities in England 2025 to 2026 (revised), Table 10, CTR1 Line 17
-- provenance: statute (expected table parsed from the official source law/mhclg_ct_levels_2025-26_table10_revised.ods, sha256 79766eb7b591a4f49e1e9f95cb6b0a232c7a9165945de9acb076769c002e6e5c; parser the build tools)
/-- The 2025-26 area Band D amounts of all 296 English billing authorities are MHCLG's CTR1 Line 17 figures (same
rows; the model's list is in its own order). -/
theorem areaBandDByONS25_matches_source :
    areaBandDByONS25.length = UkTableAnchors.expectedAreaBandD25.length ∧
    UkTableAnchors.expectedAreaBandD25.all (fun r => areaBandDByONS25.contains r) = true ∧
    areaBandDByONS25.all (fun r => UkTableAnchors.expectedAreaBandD25.contains r) = true := by decide +kernel

def isAreaBandD25 (region : String) : Bool := areaBandDByONS25.any (fun row => row.1 == region)

def bandD (region : String) (fallback : Int) : Int :=
  match areaBandDByONS25.find? (fun row => row.1 == region) with
  | some row => row.2
  | none => (bandDByONS.find? (fun row => row.1 == region)).map Prod.snd |>.getD fallback

/-- LGFA 1992 ss. 5(1)-(2), 30(1)-(2): 2026-27 area Band D council tax in pence (MHCLG 2026-27 CTR1 Line 17, incl. local & major precepts). -/
def bandDByONS26 : List (String × Int) := [
  ("E06000001", 256020), -- Hartlepool: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2560.20
  ("E06000002", 254916), -- Middlesbrough: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2549.16
  ("E06000003", 254448), -- Redcar and Cleveland: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2544.48
  ("E06000004", 258983), -- Stockton-on-Tees: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2589.83
  ("E06000005", 249383), -- Darlington: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2493.83
  ("E06000006", 236661), -- Halton: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2366.61
  ("E06000007", 244761), -- Warrington: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2447.61
  ("E06000008", 245527), -- Blackburn with Darwen: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2455.27
  ("E06000009", 251322), -- Blackpool: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2513.22
  ("E06000010", 229504), -- Kingston upon Hull: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2295.04
  ("E06000011", 246608), -- East Riding of Yorkshire: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2466.08
  ("E06000012", 248385), -- North East Lincolnshire: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2483.85
  ("E06000013", 234846), -- North Lincolnshire: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2348.46
  ("E06000014", 228715), -- York: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2287.15
  ("E06000015", 230600), -- Derby: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2306.00
  ("E06000016", 252875), -- Leicester: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2528.75
  ("E06000017", 273758), -- Rutland: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2737.58
  ("E06000018", 275539), -- Nottingham: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2755.39
  ("E06000019", 257437), -- Herefordshire: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2574.37
  ("E06000020", 225626), -- Telford and Wrekin: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2256.26
  ("E06000021", 218312), -- Stoke-on-Trent: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2183.12
  ("E06000022", 238342), -- Bath and North East Somerset: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2383.42
  ("E06000023", 271368), -- Bristol: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2713.68
  ("E06000024", 249122), -- North Somerset: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2491.22
  ("E06000025", 255059), -- South Gloucestershire: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2550.59
  ("E06000026", 244185), -- Plymouth: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2441.85
  ("E06000027", 247025), -- Torbay: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2470.25
  ("E06000030", 243810), -- Swindon: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2438.10
  ("E06000031", 229347), -- Peterborough: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2293.47
  ("E06000032", 243993), -- Luton: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2439.93
  ("E06000033", 226517), -- Southend-on-Sea: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2265.17
  ("E06000034", 225468), -- Thurrock: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2254.68
  ("E06000035", 232855), -- Medway: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2328.55
  ("E06000036", 226480), -- Bracknell Forest: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2264.80
  ("E06000037", 250537), -- West Berkshire: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2505.37
  ("E06000038", 261277), -- Reading: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2612.77
  ("E06000039", 241444), -- Slough: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2414.44
  ("E06000040", 195262), -- Windsor and Maidenhead: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 1952.62
  ("E06000041", 249770), -- Wokingham: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2497.70
  ("E06000042", 237221), -- Milton Keynes: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2372.21
  ("E06000043", 258054), -- Brighton and Hove: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2580.54
  ("E06000044", 229171), -- Portsmouth: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2291.71
  ("E06000045", 238148), -- Southampton: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2381.48
  ("E06000046", 262579), -- Isle of Wight: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2625.79
  ("E06000047", 262215), -- Durham: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2622.15
  ("E06000049", 245487), -- Cheshire East: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2454.87
  ("E06000050", 251733), -- Cheshire West and Chester: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2517.33
  ("E06000051", 252818), -- Shropshire: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2528.18
  ("E06000052", 259093), -- Cornwall: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2590.93
  ("E06000053", 204796), -- Isles of Scilly: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2047.96
  ("E06000054", 257178), -- Wiltshire: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2571.78
  ("E06000055", 247174), -- Bedford: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2471.74
  ("E06000056", 251616), -- Central Bedfordshire: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2516.16
  ("E06000057", 259694), -- Northumberland: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2596.94
  ("E06000058", 243558), -- Bournemouth, Christchurch and Poole: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2435.58
  ("E06000059", 276502), -- Dorset: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2765.02
  ("E06000060", 252658), -- Buckinghamshire: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2526.58
  ("E06000061", 242396), -- North Northamptonshire: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2423.96
  ("E06000062", 248666), -- West Northamptonshire: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2486.66
  ("E06000063", 251132), -- Cumberland: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2511.32
  ("E06000064", 250799), -- Westmorland and Furness: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2507.99
  ("E06000065", 254434), -- North Yorkshire: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2544.34
  ("E06000066", 256059), -- Somerset: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2560.59
  ("E07000008", 246702), -- Cambridge: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2467.02
  ("E07000009", 248518), -- East Cambridgeshire: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2485.18
  ("E07000010", 253774), -- Fenland: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2537.74
  ("E07000011", 255640), -- Huntingdonshire: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2556.40
  ("E07000012", 253625), -- South Cambridgeshire: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2536.25
  ("E07000032", 240769), -- Amber Valley: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2407.69
  ("E07000033", 255941), -- Bolsover: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2559.41
  ("E07000034", 233949), -- Chesterfield: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2339.49
  ("E07000035", 244470), -- Derbyshire Dales: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2444.70
  ("E07000036", 236064), -- Erewash: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2360.64
  ("E07000037", 238466), -- High Peak: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2384.66
  ("E07000038", 246657), -- North East Derbyshire: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2466.57
  ("E07000039", 233961), -- South Derbyshire: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2339.61
  ("E07000040", 259546), -- East Devon: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2595.46
  ("E07000041", 249536), -- Exeter: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2495.36
  ("E07000042", 265641), -- Mid Devon: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2656.41
  ("E07000043", 264221), -- North Devon: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2642.21
  ("E07000044", 261522), -- South Hams: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2615.22
  ("E07000045", 264312), -- Teignbridge: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2643.12
  ("E07000046", 260142), -- Torridge: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2601.42
  ("E07000047", 270533), -- West Devon: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2705.33
  ("E07000061", 265428), -- Eastbourne: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2654.28
  ("E07000062", 267658), -- Hastings: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2676.58
  ("E07000063", 275617), -- Lewes: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2756.17
  ("E07000064", 270095), -- Rother: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2700.95
  ("E07000065", 272843), -- Wealden: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2728.43
  ("E07000066", 232724), -- Basildon: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2327.24
  ("E07000067", 228034), -- Braintree: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2280.34
  ("E07000068", 225814), -- Brentwood: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2258.14
  ("E07000069", 231863), -- Castle Point: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2318.63
  ("E07000070", 230018), -- Chelmsford: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2300.18
  ("E07000071", 228285), -- Colchester: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2282.85
  ("E07000072", 227721), -- Epping Forest: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2277.21
  ("E07000073", 229869), -- Harlow: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2298.69
  ("E07000074", 232837), -- Maldon: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2328.37
  ("E07000075", 236348), -- Rochford: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2363.48
  ("E07000076", 226963), -- Tendring: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2269.63
  ("E07000077", 233382), -- Uttlesford: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2333.82
  ("E07000078", 236952), -- Cheltenham: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2369.52
  ("E07000079", 239165), -- Cotswold: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2391.65
  ("E07000080", 244342), -- Forest of Dean: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2443.42
  ("E07000081", 235584), -- Gloucester: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2355.84
  ("E07000082", 249136), -- Stroud: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2491.36
  ("E07000083", 234053), -- Tewkesbury: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2340.53
  ("E07000084", 225521), -- Basingstoke and Deane: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2255.21
  ("E07000085", 234392), -- East Hampshire: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2343.92
  ("E07000086", 234221), -- Eastleigh: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2342.21
  ("E07000087", 227055), -- Fareham: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2270.55
  ("E07000088", 234429), -- Gosport: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2344.29
  ("E07000089", 240002), -- Hart: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2400.02
  ("E07000090", 232028), -- Havant: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2320.28
  ("E07000091", 241976), -- New Forest: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2419.76
  ("E07000092", 232028), -- Rushmoor: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2320.28
  ("E07000093", 230552), -- Test Valley: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2305.52
  ("E07000094", 235976), -- Winchester: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2359.76
  ("E07000095", 230643), -- Broxbourne: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2306.43
  ("E07000096", 240851), -- Dacorum: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2408.51
  ("E07000098", 240583), -- Hertsmere: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2405.83
  ("E07000099", 244852), -- North Hertfordshire: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2448.52
  ("E07000102", 242231), -- Three Rivers: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2422.31
  ("E07000103", 244670), -- Watford: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2446.70
  ("E07000105", 241016), -- Ashford: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2410.16
  ("E07000106", 241933), -- Canterbury: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2419.33
  ("E07000107", 237515), -- Dartford: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2375.15
  ("E07000108", 246174), -- Dover: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2461.74
  ("E07000109", 240824), -- Gravesham: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2408.24
  ("E07000110", 250259), -- Maidstone: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2502.59
  ("E07000111", 252236), -- Sevenoaks: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2522.36
  ("E07000112", 253875), -- Folkestone and Hythe: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2538.75
  ("E07000113", 240565), -- Swale: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2405.65
  ("E07000114", 249090), -- Thanet: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2490.90
  ("E07000115", 247183), -- Tonbridge and Malling: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2471.83
  ("E07000116", 244615), -- Tunbridge Wells: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2446.15
  ("E07000117", 254942), -- Burnley: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2549.42
  ("E07000118", 243023), -- Chorley: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2430.23
  ("E07000119", 248394), -- Fylde: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2483.94
  ("E07000120", 246598), -- Hyndburn: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2465.98
  ("E07000121", 250319), -- Lancaster: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2503.19
  ("E07000122", 264018), -- Pendle: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2640.18
  ("E07000123", 257574), -- Preston: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2575.74
  ("E07000124", 238650), -- Ribble Valley: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2386.50
  ("E07000125", 251997), -- Rossendale: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2519.97
  ("E07000126", 244266), -- South Ribble: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2442.66
  ("E07000127", 245623), -- West Lancashire: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2456.23
  ("E07000128", 246053), -- Wyre: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2460.53
  ("E07000129", 249022), -- Blaby: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2490.22
  ("E07000130", 240564), -- Charnwood: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2405.64
  ("E07000131", 238987), -- Harborough: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2389.87
  ("E07000132", 238262), -- Hinckley and Bosworth: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2382.62
  ("E07000133", 242967), -- Melton: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2429.67
  ("E07000134", 241820), -- North West Leicestershire: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2418.20
  ("E07000135", 240685), -- Oadby and Wigston: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2406.85
  ("E07000136", 230873), -- Boston: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2308.73
  ("E07000137", 227588), -- East Lindsey: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2275.88
  ("E07000138", 232308), -- Lincoln: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2323.08
  ("E07000139", 233781), -- North Kesteven: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2337.81
  ("E07000140", 227820), -- South Holland: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2278.20
  ("E07000141", 226000), -- South Kesteven: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2260.00
  ("E07000142", 235425), -- West Lindsey: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2354.25
  ("E07000143", 244367), -- Breckland: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2443.67
  ("E07000144", 243778), -- Broadland: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2437.78
  ("E07000145", 241441), -- Great Yarmouth: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2414.41
  ("E07000146", 243013), -- Kings Lynn and West Norfolk: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2430.13
  ("E07000147", 245993), -- North Norfolk: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2459.93
  ("E07000148", 250344), -- Norwich: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2503.44
  ("E07000149", 248287), -- South Norfolk: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2482.87
  ("E07000170", 260876), -- Ashfield: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2608.76
  ("E07000171", 264495), -- Bassetlaw: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2644.95
  ("E07000172", 261821), -- Broxtowe: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2618.21
  ("E07000173", 260955), -- Gedling: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2609.55
  ("E07000174", 260038), -- Mansfield: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2600.38
  ("E07000175", 268210), -- Newark and Sherwood: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2682.10
  ("E07000176", 264327), -- Rushcliffe: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2643.27
  ("E07000177", 258296), -- Cherwell: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2582.96
  ("E07000178", 267840), -- Oxford: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2678.40
  ("E07000179", 259757), -- South Oxfordshire: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2597.57
  ("E07000180", 257744), -- Vale of White Horse: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2577.44
  ("E07000181", 256695), -- West Oxfordshire: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2566.95
  ("E07000192", 237583), -- Cannock Chase: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2375.83
  ("E07000193", 235134), -- East Staffordshire: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2351.34
  ("E07000194", 235190), -- Lichfield: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2351.90
  ("E07000195", 233425), -- Newcastle-under-Lyme: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2334.25
  ("E07000196", 231367), -- South Staffordshire: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2313.67
  ("E07000197", 230268), -- Stafford: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2302.68
  ("E07000198", 233821), -- Staffordshire Moorlands: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2338.21
  ("E07000199", 230076), -- Tamworth: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2300.76
  ("E07000200", 234155), -- Babergh: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2341.55
  ("E07000202", 246825), -- Ipswich: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2468.25
  ("E07000203", 231688), -- Mid Suffolk: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2316.88
  ("E07000207", 255775), -- Elmbridge: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2557.75
  ("E07000208", 253084), -- Epsom and Ewell: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2530.84
  ("E07000209", 254730), -- Guildford: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2547.30
  ("E07000210", 251986), -- Mole Valley: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2519.86
  ("E07000211", 256661), -- Reigate and Banstead: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2566.61
  ("E07000212", 249299), -- Runnymede: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2492.99
  ("E07000213", 252644), -- Spelthorne: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2526.44
  ("E07000214", 258516), -- Surrey Heath: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2585.16
  ("E07000215", 259485), -- Tandridge: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2594.85
  ("E07000216", 260487), -- Waverley: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2604.87
  ("E07000217", 259804), -- Woking: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2598.04
  ("E07000218", 253210), -- North Warwickshire: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2532.10
  ("E07000219", 250216), -- Nuneaton and Bedworth: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2502.16
  ("E07000220", 248305), -- Rugby: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2483.05
  ("E07000221", 248417), -- Stratford-on-Avon: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2484.17
  ("E07000222", 246155), -- Warwick: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2461.55
  ("E07000223", 254828), -- Adur: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2548.28
  ("E07000224", 248724), -- Arun: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2487.24
  ("E07000225", 246968), -- Chichester: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2469.68
  ("E07000226", 241846), -- Crawley: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2418.46
  ("E07000227", 244101), -- Horsham: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2441.01
  ("E07000228", 247426), -- Mid Sussex: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2474.26
  ("E07000229", 245613), -- Worthing: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2456.13
  ("E07000234", 247865), -- Bromsgrove: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2478.65
  ("E07000235", 245092), -- Malvern Hills: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2450.92
  ("E07000236", 246295), -- Redditch: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2462.95
  ("E07000237", 240581), -- Worcester: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2405.81
  ("E07000238", 237319), -- Wychavon: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2373.19
  ("E07000239", 251247), -- Wyre Forest: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2512.47
  ("E07000240", 241922), -- St Albans: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2419.22
  ("E07000241", 245226), -- Welwyn Hatfield: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2452.26
  ("E07000242", 245478), -- East Hertfordshire: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2454.78
  ("E07000243", 239197), -- Stevenage: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2391.97
  ("E07000244", 233480), -- East Suffolk: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2334.80
  ("E07000245", 235147), -- West Suffolk: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2351.47
  ("E08000001", 239974), -- Bolton: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2399.74
  ("E08000002", 255515), -- Bury: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2555.15
  ("E08000003", 231204), -- Manchester: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2312.04
  ("E08000004", 260223), -- Oldham: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2602.23
  ("E08000005", 260083), -- Rochdale: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2600.83
  ("E08000006", 259445), -- Salford: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2594.45
  ("E08000007", 261890), -- Stockport: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2618.90
  ("E08000008", 244721), -- Tameside: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2447.21
  ("E08000009", 229170), -- Trafford: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2291.70
  ("E08000010", 215268), -- Wigan: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2152.68
  ("E08000011", 248825), -- Knowsley: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2488.25
  ("E08000012", 267359), -- Liverpool: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2673.59
  ("E08000013", 240338), -- St Helens: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2403.38
  ("E08000014", 258322), -- Sefton: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2583.22
  ("E08000015", 250059), -- Wirral: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2500.59
  ("E08000017", 216775), -- Doncaster: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2167.75
  ("E08000018", 238153), -- Rotherham: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2381.53
  ("E08000021", 254219), -- Newcastle upon Tyne: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2542.19
  ("E08000022", 246177), -- North Tyneside: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2461.77
  ("E08000023", 243443), -- South Tyneside: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2434.43
  ("E08000024", 219714), -- Sunderland: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2197.14
  ("E08000025", 236290), -- Birmingham: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2362.90
  ("E08000026", 251672), -- Coventry: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2516.72
  ("E08000027", 214484), -- Dudley: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2144.84
  ("E08000028", 224446), -- Sandwell: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2244.46
  ("E08000029", 219726), -- Solihull: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2197.26
  ("E08000030", 262748), -- Walsall: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2627.48
  ("E08000031", 253899), -- Wolverhampton: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2538.99
  ("E08000032", 236073), -- Bradford: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2360.73
  ("E08000033", 242015), -- Calderdale: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2420.15
  ("E08000034", 244107), -- Kirklees: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2441.07
  ("E08000035", 228373), -- Leeds: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2283.73
  ("E08000036", 229689), -- Wakefield: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2296.89
  ("E08000037", 271581), -- Gateshead: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2715.81
  ("E08000038", 232596), -- Barnsley: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2325.96
  ("E08000039", 251016), -- Sheffield: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2510.16
  ("E09000001", 132956), -- City of London: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 1329.56
  ("E09000002", 219851), -- Barking and Dagenham: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2198.51
  ("E09000003", 213260), -- Barnet: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2132.60
  ("E09000004", 236636), -- Bexley: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2366.36
  ("E09000005", 223527), -- Brent: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2235.27
  ("E09000006", 214004), -- Bromley: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2140.04
  ("E09000007", 220755), -- Camden: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2207.55
  ("E09000008", 259991), -- Croydon: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2599.91
  ("E09000009", 213853), -- Ealing: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2138.53
  ("E09000010", 226767), -- Enfield: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2267.67
  ("E09000011", 210786), -- Greenwich: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2107.86
  ("E09000012", 206030), -- Hackney: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2060.30
  ("E09000013", 151951), -- Hammersmith and Fulham: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 1519.51
  ("E09000014", 231378), -- Haringey: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2313.78
  ("E09000015", 251107), -- Harrow: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2511.07
  ("E09000016", 242466), -- Havering: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2424.66
  ("E09000017", 204546), -- Hillingdon: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2045.46
  ("E09000018", 218556), -- Hounslow: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2185.56
  ("E09000019", 210815), -- Islington: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2108.15
  ("E09000020", 166665), -- Kensington and Chelsea: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 1666.65
  ("E09000021", 260920), -- Kingston upon Thames: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2609.20
  ("E09000022", 204711), -- Lambeth: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2047.11
  ("E09000023", 223733), -- Lewisham: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2237.33
  ("E09000024", 214676), -- Merton: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2146.76
  ("E09000025", 194423), -- Newham: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 1944.23
  ("E09000026", 229458), -- Redbridge: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2294.58
  ("E09000027", 248610), -- Richmond upon Thames: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2486.10
  ("E09000028", 196726), -- Southwark: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 1967.26
  ("E09000029", 237864), -- Sutton: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2378.64
  ("E09000030", 183778), -- Tower Hamlets: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 1837.78
  ("E09000031", 238696), -- Waltham Forest: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 2386.96
  ("E09000032", 102821), -- Wandsworth: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 1028.21
  ("E09000033", 104955) -- Westminster: MHCLG 2026-27 CTR1 Line 17 area Band D GBP 1049.55
]



set_option maxRecDepth 100000 in
-- source: MHCLG, Council Tax levels set by local authorities in England 2026 to 2027, Table 10, CTR1 Line 17
-- provenance: statute (expected table parsed from the official source law/mhclg_ct_levels_2026-27_table10.ods, sha256 b5b8345743fb722e48699243d1654a3e35b96c89a14c6eb26888035c3e38feb0; parser the build tools)
/-- The 2026-27 area Band D amounts of all 296 English billing authorities are MHCLG's CTR1 Line 17 figures, to the
penny (LGFA 1992 s. 30: the amounts the authorities set). -/
theorem bandDByONS26_matches_source : bandDByONS26 = UkTableAnchors.expectedBandD26 := by decide +kernel
def bandD26 (region : String) (fallback : Int) : Int :=
  match bandDByONS26.find? (fun row => row.1 == region) with
  | some row => row.2
  | none => fallback

/-- Scottish Government, Council Tax by Band 2025-26, CTAS 2025. Each official A-H amount is stored in whole GBP, rounded down to match the model's Int currency output; workbook SHA256 6b21e7e41c63cd4dc77b32114635864a0471973aa968c30f271055efc912bc70. -/
def scotlandTaxByAuthority : List (String × List Int) := [
  ("Scotland:Aberdeen City", [1090, 1272, 1454, 1636, 2149, 2658, 3204, 4008]),
  ("Scotland:Aberdeenshire", [1021, 1192, 1362, 1532, 2013, 2490, 3001, 3755]),
  ("Scotland:Angus", [974, 1136, 1299, 1461, 1920, 2374, 2862, 3580]),
  ("Scotland:Argyll and Bute", [1083, 1264, 1445, 1625, 2135, 2641, 3183, 3982]),
  ("Scotland:Clackmannanshire", [1062, 1240, 1417, 1594, 2094, 2590, 3122, 3906]),
  ("Scotland:Dumfries and Galloway", [969, 1131, 1293, 1454, 1911, 2364, 2849, 3564]),
  ("Scotland:Dundee City", [1070, 1248, 1426, 1605, 2109, 2608, 3143, 3933]),
  ("Scotland:East Ayrshire", [1070, 1249, 1427, 1606, 2110, 2610, 3145, 3935]),
  ("Scotland:East Dunbartonshire", [1066, 1244, 1421, 1599, 2101, 2599, 3132, 3919]),
  ("Scotland:East Lothian", [1052, 1228, 1403, 1579, 2074, 2566, 3092, 3868]),
  ("Scotland:East Renfrewshire", [1018, 1188, 1358, 1528, 2008, 2483, 2993, 3744]),
  ("Scotland:City of Edinburgh", [1042, 1216, 1389, 1563, 2054, 2540, 3061, 3830]),
  ("Scotland:Falkirk", [1051, 1226, 1401, 1576, 2071, 2562, 3087, 3863]),
  ("Scotland:Fife", [999, 1165, 1332, 1498, 1969, 2435, 2935, 3671]),
  ("Scotland:Glasgow City", [1074, 1253, 1432, 1611, 2116, 2617, 3154, 3946]),
  ("Scotland:Highland", [1018, 1187, 1357, 1527, 2006, 2481, 2990, 3741]),
  ("Scotland:Inverclyde", [1034, 1206, 1378, 1551, 2038, 2520, 3037, 3800]),
  ("Scotland:Midlothian", [1110, 1295, 1481, 1666, 2189, 2707, 3262, 4082]),
  ("Scotland:Moray", [1049, 1224, 1398, 1573, 2067, 2557, 3081, 3855]),
  ("Scotland:Na h-Eileanan Siar", [925, 1079, 1233, 1387, 1823, 2254, 2717, 3399]),
  ("Scotland:North Ayrshire", [1035, 1208, 1381, 1553, 2041, 2524, 3042, 3806]),
  ("Scotland:North Lanarkshire", [968, 1130, 1291, 1452, 1908, 2360, 2845, 3559]),
  ("Scotland:Orkney Islands", [1049, 1224, 1399, 1574, 2068, 2558, 3083, 3857]),
  ("Scotland:Perth and Kinross", [1024, 1195, 1366, 1537, 2019, 2497, 3010, 3765]),
  ("Scotland:Renfrewshire", [1048, 1223, 1397, 1572, 2066, 2555, 3079, 3852]),
  ("Scotland:Scottish Borders", [994, 1160, 1325, 1491, 1959, 2424, 2921, 3654]),
  ("Scotland:Shetland Islands", [924, 1078, 1232, 1386, 1821, 2253, 2715, 3397]),
  ("Scotland:South Ayrshire", [1046, 1220, 1395, 1569, 2062, 2550, 3073, 3845]),
  ("Scotland:South Lanarkshire", [919, 1072, 1225, 1378, 1811, 2240, 2700, 3378]),
  ("Scotland:Stirling", [1074, 1253, 1432, 1611, 2117, 2619, 3156, 3948]),
  ("Scotland:West Dunbartonshire", [1039, 1213, 1386, 1559, 2049, 2534, 3054, 3821]),
  ("Scotland:West Lothian", [1010, 1178, 1347, 1515, 1991, 2462, 2967, 3712])
]
-- provenance: statute (expected table parsed from the official source law/gov_scot_ctas2025_council_tax_by_band_2025-26.xlsx, sha256 6b21e7e41c63cd4dc77b32114635864a0471973aa968c30f271055efc912bc70; parser the build tools)
/-- The 2025-26 Band A-H council tax of all 32 Scottish councils is the Scottish Government's CTAS 2025 table, floored
to whole pounds (same rows; the model's list is in its own order). -/
theorem scotlandTaxByAuthority_matches_source :
    scotlandTaxByAuthority.length = UkTableAnchors.expectedScotland25.length ∧
    UkTableAnchors.expectedScotland25.all (fun r => scotlandTaxByAuthority.contains r) = true ∧
    scotlandTaxByAuthority.all (fun r => UkTableAnchors.expectedScotland25.contains r) = true := by
  decide +kernel

def scotlandTaxByBand (region : String) (band : Nat) : Int :=
  match scotlandTaxByAuthority.find? (fun row => row.1 == region) with
  | some row => row.2.getD band 0
  | none => 0

/-- Generated by Y26D/tools/uk_plan.py from the official Scottish Government
CTAS2026 workbook, "COUNCIL TAX BY BAND 2026-27", source: local authorities'
Council Tax Assumptions2026. Excludes water and sewerage, discounts and exemptions.
LGFA1992 s.74(1)-(2): ratios240:280:320:360:473:585:705:882 and1991valuation bands.
Annual authority amounts below are floored to wholeGBP at the existing output boundary.
Workbook SHA256 fa3f5ed1b3261293bb4603d0a3f5dff5d76ca65c10583af754c7701f7443b1ad (fetched26November2026).
https://www.gov.scot/publications/council-tax-datasets/ -/
def scotlandTaxByAuthority26 : List (String × List Int) := [
  ("Scotland:Aberdeen City", [1165, 1359, 1553, 1747, 2296, 2839, 3422, 4281]),
  ("Scotland:Aberdeenshire", [1124, 1311, 1498, 1686, 2215, 2739, 3301, 4130]),
  ("Scotland:Angus", [1065, 1243, 1421, 1598, 2100, 2597, 3130, 3916]),
  ("Scotland:Argyll and Bute", [1188, 1387, 1585, 1783, 2343, 2897, 3492, 4369]),
  ("Scotland:City of Edinburgh", [1084, 1264, 1445, 1626, 2136, 2642, 3184, 3983]),
  ("Scotland:Clackmannanshire", [1122, 1309, 1496, 1683, 2212, 2735, 3297, 4124]),
  ("Scotland:Dumfries and Galloway", [1052, 1227, 1403, 1578, 2074, 2565, 3091, 3867]),
  ("Scotland:Dundee City", [1153, 1345, 1537, 1729, 2272, 2810, 3387, 4237]),
  ("Scotland:East Ayrshire", [1144, 1335, 1526, 1717, 2256, 2790, 3363, 4207]),
  ("Scotland:East Dunbartonshire", [1167, 1362, 1557, 1751, 2301, 2846, 3430, 4291]),
  ("Scotland:East Lothian", [1131, 1320, 1508, 1697, 2230, 2758, 3324, 4159]),
  ("Scotland:East Renfrewshire", [1080, 1260, 1440, 1620, 2128, 2632, 3172, 3969]),
  ("Scotland:Falkirk", [1143, 1333, 1524, 1715, 2253, 2787, 3358, 4201]),
  ("Scotland:Fife", [1049, 1223, 1398, 1573, 2067, 2557, 3081, 3855]),
  ("Scotland:Glasgow City", [1137, 1326, 1516, 1706, 2241, 2772, 3340, 4179]),
  ("Scotland:Highland", [1089, 1270, 1452, 1633, 2146, 2655, 3199, 4003]),
  ("Scotland:Inverclyde", [1115, 1301, 1487, 1673, 2199, 2720, 3277, 4100]),
  ("Scotland:Midlothian", [1210, 1412, 1614, 1816, 2386, 2951, 3556, 4449]),
  ("Scotland:Moray", [1154, 1346, 1538, 1731, 2274, 2813, 3390, 4241]),
  ("Scotland:Na h-Eileanan Siar", [1003, 1170, 1338, 1505, 1978, 2446, 2948, 3688]),
  ("Scotland:North Ayrshire", [1123, 1311, 1498, 1685, 2215, 2739, 3301, 4130]),
  ("Scotland:North Lanarkshire", [1036, 1209, 1381, 1554, 2042, 2526, 3044, 3808]),
  ("Scotland:Orkney Islands", [1112, 1298, 1483, 1669, 2192, 2712, 3268, 4089]),
  ("Scotland:Perth and Kinross", [1115, 1301, 1487, 1673, 2199, 2719, 3277, 4100]),
  ("Scotland:Renfrewshire", [1127, 1314, 1502, 1690, 2221, 2747, 3310, 4141]),
  ("Scotland:Scottish Borders", [1079, 1258, 1438, 1618, 2126, 2630, 3169, 3965]),
  ("Scotland:Shetland Islands", [991, 1157, 1322, 1487, 1954, 2417, 2913, 3645]),
  ("Scotland:South Ayrshire", [1129, 1318, 1506, 1694, 2226, 2754, 3319, 4152]),
  ("Scotland:South Lanarkshire", [978, 1142, 1305, 1468, 1929, 2386, 2875, 3597]),
  ("Scotland:Stirling", [1168, 1363, 1558, 1752, 2303, 2848, 3432, 4294]),
  ("Scotland:West Dunbartonshire", [1121, 1307, 1494, 1681, 2209, 2732, 3292, 4119]),
  ("Scotland:West Lothian", [1085, 1265, 1446, 1627, 2138, 2644, 3187, 3987])
]
-- provenance: statute (expected table parsed from the official source law/gov_scot_ctas2026_council_tax_by_band_2026-27.xlsx, sha256 fa3f5ed1b3261293bb4603d0a3f5dff5d76ca65c10583af754c7701f7443b1ad; parser the build tools)
/-- The 2026-27 Band A-H council tax of all 32 Scottish councils is the Scottish Government's CTAS 2026 table, floored
to whole pounds. -/
theorem scotlandTaxByAuthority26_matches_source :
    scotlandTaxByAuthority26 = UkTableAnchors.expectedScotland26 := by decide +kernel

def scotlandTaxByBand26 (region : String) (band : Nat) : Int :=
  match scotlandTaxByAuthority26.find? (fun row => row.1 == region) with
  | some row => row.2.getD band 0
  | none => 0

end UkGlobal.CouncilTaxRates
