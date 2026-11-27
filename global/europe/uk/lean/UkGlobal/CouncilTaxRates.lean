/- MHCLG 2025-26 full area Band D rates, including all major and local precepts (police, fire, GLA, combined authority).
  Table 9 "Area council tax for a dwelling occupied by two adults by band 2025 to 2026",
  source file ct_levels_2025-26_tables1-9.txt SHA-256 7d9f98b6c152d276d7fb672db0a7cec866df24e175bb28ebb55cbe845a8afbc3.
  Statutory authority: LGFA 1992 s.30(2) (demand includes all precept requirements). -/
namespace UkGlobal.CouncilTaxRates
def bandDByONS : List (String × Int) := [
  ("E06000001", 249853), -- Hartlepool: £2498.53
  ("E06000002", 248765), -- Middlesbrough: £2487.65
  ("E06000003", 242447), -- Redcar and Cleveland: £2424.47
  ("E06000004", 246874), -- Stockton-on-Tees: £2468.74
  ("E06000005", 237160), -- Darlington: £2371.60
  ("E06000006", 224934), -- Halton: £2249.34
  ("E06000007", 228140), -- Warrington: £2281.40
  ("E06000008", 233717), -- Blackburn with Darwen: £2337.17
  ("E06000009", 239221), -- Blackpool: £2392.21
  ("E06000010", 218252), -- Kingston upon Hull: £2182.52
  ("E06000011", 234355), -- East Riding of Yorkshire: £2343.55
  ("E06000012", 237101), -- North East Lincolnshire: £2371.01
  ("E06000013", 223809), -- North Lincolnshire: £2238.09
  ("E06000014", 217505), -- York: £2175.05
  ("E06000015", 219575), -- Derby: £2195.75
  ("E06000016", 240772), -- Leicester: £2407.72
  ("E06000017", 267101), -- Rutland: £2671.01
  ("E06000018", 265619), -- Nottingham: £2656.19
  ("E06000019", 244917), -- Herefordshire: £2449.17
  ("E06000020", 214619), -- Telford and Wrekin: £2146.19
  ("E06000021", 207834), -- Stoke-on-Trent: £2078.34
  ("E06000022", 226580), -- Bath and North East Somerset: £2265.80
  ("E06000023", 258389), -- Bristol: £2583.89
  ("E06000024", 229494), -- North Somerset: £2294.94
  ("E06000025", 242790), -- South Gloucestershire: £2427.90
  ("E06000026", 232542), -- Plymouth: £2325.42
  ("E06000027", 235064), -- Torbay: £2350.64
  ("E06000030", 231763), -- Swindon: £2317.63
  ("E06000031", 218572), -- Peterborough: £2185.72
  ("E06000032", 232043), -- Luton: £2320.43
  ("E06000033", 215465), -- Southend-on-Sea: £2154.65
  ("E06000034", 214506), -- Thurrock: £2145.06
  ("E06000035", 221538), -- Medway: £2215.38
  ("E06000036", 215521), -- Bracknell Forest: £2155.21
  ("E06000037", 238284), -- West Berkshire: £2382.84
  ("E06000038", 248711), -- Reading: £2487.11
  ("E06000039", 229855), -- Slough: £2298.55
  ("E06000040", 182350), -- Windsor and Maidenhead: £1823.50
  ("E06000041", 237611), -- Wokingham: £2376.11
  ("E06000042", 225798), -- Milton Keynes: £2257.98
  ("E06000043", 245678), -- Brighton and Hove: £2456.78
  ("E06000044", 218092), -- Portsmouth: £2180.92
  ("E06000045", 226644), -- Southampton: £2266.44
  ("E06000046", 249336), -- Isle of Wight: £2493.36
  ("E06000047", 255117), -- Durham: £2551.17
  ("E06000049", 233261), -- Cheshire East: £2332.61
  ("E06000050", 239203), -- Cheshire West and Chester: £2392.03
  ("E06000051", 231880), -- Shropshire: £2318.80
  ("E06000052", 245992), -- Cornwall: £2459.92
  ("E06000053", 195003), -- Isles of Scilly: £1950.03
  ("E06000054", 244340), -- Wiltshire: £2443.40
  ("E06000055", 235094), -- Bedford: £2350.94
  ("E06000056", 239414), -- Central Bedfordshire: £2394.14
  ("E06000057", 246463), -- Northumberland: £2464.63
  ("E06000058", 226478), -- Bournemouth, Christchurch and Poole: £2264.78
  ("E06000059", 263030), -- Dorset: £2630.30
  ("E06000060", 240153), -- Buckinghamshire: £2401.53
  ("E06000061", 230193), -- North Northamptonshire: £2301.93
  ("E06000062", 236251), -- West Northamptonshire: £2362.51
  ("E06000063", 239390), -- Cumberland: £2393.90
  ("E06000064", 238900), -- Westmorland and Furness: £2389.00
  ("E06000065", 241826), -- North Yorkshire: £2418.26
  ("E06000066", 243862), -- Somerset: £2438.62
  ("E07000008", 235541), -- Cambridge: £2355.41
  ("E07000009", 237413), -- East Cambridgeshire: £2374.13
  ("E07000010", 243281), -- Fenland: £2432.81
  ("E07000011", 243967), -- Huntingdonshire: £2439.67
  ("E07000012", 241452), -- South Cambridgeshire: £2414.52
  ("E07000032", 229798), -- Amber Valley: £2297.98
  ("E07000033", 244751), -- Bolsover: £2447.51
  ("E07000034", 223312), -- Chesterfield: £2233.12
  ("E07000035", 233242), -- Derbyshire Dales: £2332.42
  ("E07000036", 226006), -- Erewash: £2260.06
  ("E07000037", 227552), -- High Peak: £2275.52
  ("E07000038", 235493), -- North East Derbyshire: £2354.93
  ("E07000039", 223186), -- South Derbyshire: £2231.86
  ("E07000040", 246140), -- East Devon: £2461.40
  ("E07000041", 237990), -- Exeter: £2379.90
  ("E07000042", 252117), -- Mid Devon: £2521.17
  ("E07000043", 251466), -- North Devon: £2514.66
  ("E07000044", 249175), -- South Hams: £2491.75
  ("E07000045", 251283), -- Teignbridge: £2512.83
  ("E07000046", 247912), -- Torridge: £2479.12
  ("E07000047", 257429), -- West Devon: £2574.29
  ("E07000061", 253249), -- Eastbourne: £2532.49
  ("E07000062", 255414), -- Hastings: £2554.14
  ("E07000063", 262739), -- Lewes: £2627.39
  ("E07000064", 256129), -- Rother: £2561.29
  ("E07000065", 260844), -- Wealden: £2608.44
  ("E07000066", 224463), -- Basildon: £2244.63
  ("E07000067", 219467), -- Braintree: £2194.67
  ("E07000068", 216672), -- Brentwood: £2166.72
  ("E07000069", 222721), -- Castle Point: £2227.21
  ("E07000070", 220697), -- Chelmsford: £2206.97
  ("E07000071", 219208), -- Colchester: £2192.08
  ("E07000072", 218669), -- Epping Forest: £2186.69
  ("E07000073", 221643), -- Harlow: £2216.43
  ("E07000074", 223283), -- Maldon: £2232.83
  ("E07000075", 226800), -- Rochford: £2268.00
  ("E07000076", 217846), -- Tendring: £2178.46
  ("E07000077", 223745), -- Uttlesford: £2237.45
  ("E07000078", 225828), -- Cheltenham: £2258.28
  ("E07000079", 227670), -- Cotswold: £2276.70
  ("E07000080", 232688), -- Forest of Dean: £2326.88
  ("E07000081", 224616), -- Gloucester: £2246.16
  ("E07000082", 236937), -- Stroud: £2369.37
  ("E07000083", 222655), -- Tewkesbury: £2226.55
  ("E07000084", 214787), -- Basingstoke and Deane: £2147.87
  ("E07000085", 223164), -- East Hampshire: £2231.64
  ("E07000086", 222768), -- Eastleigh: £2227.68
  ("E07000087", 216455), -- Fareham: £2164.55
  ("E07000088", 223614), -- Gosport: £2236.14
  ("E07000089", 228515), -- Hart: £2285.15
  ("E07000090", 221289), -- Havant: £2212.89
  ("E07000091", 230337), -- New Forest: £2303.37
  ("E07000092", 221282), -- Rushmoor: £2212.82
  ("E07000093", 219653), -- Test Valley: £2196.53
  ("E07000094", 225122), -- Winchester: £2251.22
  ("E07000095", 219811), -- Broxbourne: £2198.11
  ("E07000096", 229423), -- Dacorum: £2294.23
  ("E07000098", 228922), -- Hertsmere: £2289.22
  ("E07000099", 233261), -- North Hertfordshire: £2332.61
  ("E07000102", 230647), -- Three Rivers: £2306.47
  ("E07000103", 234338), -- Watford: £2343.38
  ("E07000105", 231119), -- Ashford: £2311.19
  ("E07000106", 232173), -- Canterbury: £2321.73
  ("E07000107", 228055), -- Dartford: £2280.55
  ("E07000108", 236445), -- Dover: £2364.45
  ("E07000109", 231306), -- Gravesham: £2313.06
  ("E07000110", 240378), -- Maidstone: £2403.78
  ("E07000111", 241944), -- Sevenoaks: £2419.44
  ("E07000112", 243735), -- Folkestone and Hythe: £2437.35
  ("E07000113", 230572), -- Swale: £2305.72
  ("E07000114", 239123), -- Thanet: £2391.23
  ("E07000115", 237477), -- Tonbridge and Malling: £2374.77
  ("E07000116", 234720), -- Tunbridge Wells: £2347.20
  ("E07000117", 245583), -- Burnley: £2455.83
  ("E07000118", 234285), -- Chorley: £2342.85
  ("E07000119", 238778), -- Fylde: £2387.78
  ("E07000120", 238002), -- Hyndburn: £2380.02
  ("E07000121", 240750), -- Lancaster: £2407.50
  ("E07000122", 253519), -- Pendle: £2535.19
  ("E07000123", 247785), -- Preston: £2477.85
  ("E07000124", 229958), -- Ribble Valley: £2299.58
  ("E07000125", 242437), -- Rossendale: £2424.37
  ("E07000126", 235212), -- South Ribble: £2352.12
  ("E07000127", 236212), -- West Lancashire: £2362.12
  ("E07000128", 236573), -- Wyre: £2365.73
  ("E07000129", 240677), -- Blaby: £2406.77
  ("E07000130", 232750), -- Charnwood: £2327.50
  ("E07000131", 232496), -- Harborough: £2324.96
  ("E07000132", 230414), -- Hinckley and Bosworth: £2304.14
  ("E07000133", 235068), -- Melton: £2350.68
  ("E07000134", 233810), -- North West Leicestershire: £2338.10
  ("E07000135", 233002), -- Oadby and Wigston: £2330.02
  ("E07000136", 223662), -- Boston: £2236.62
  ("E07000137", 220157), -- East Lindsey: £2201.57
  ("E07000138", 226098), -- Lincoln: £2260.98
  ("E07000139", 226106), -- North Kesteven: £2261.06
  ("E07000140", 220531), -- South Holland: £2205.31
  ("E07000141", 218695), -- South Kesteven: £2186.95
  ("E07000142", 227977), -- West Lindsey: £2279.77
  ("E07000143", 232859), -- Breckland: £2328.59
  ("E07000144", 232799), -- Broadland: £2327.99
  ("E07000145", 230513), -- Great Yarmouth: £2305.13
  ("E07000146", 231863), -- Kings Lynn and West Norfolk: £2318.63
  ("E07000147", 234113), -- North Norfolk: £2341.13
  ("E07000148", 239159), -- Norwich: £2391.59
  ("E07000149", 236789), -- South Norfolk: £2367.89
  ("E07000170", 250663), -- Ashfield: £2506.63
  ("E07000171", 253953), -- Bassetlaw: £2539.53
  ("E07000172", 251620), -- Broxtowe: £2516.20
  ("E07000173", 250709), -- Gedling: £2507.09
  ("E07000174", 249840), -- Mansfield: £2498.40
  ("E07000175", 258222), -- Newark and Sherwood: £2582.22
  ("E07000176", 253150), -- Rushcliffe: £2531.50
  ("E07000177", 246387), -- Cherwell: £2463.87
  ("E07000178", 255713), -- Oxford: £2557.13
  ("E07000179", 247444), -- South Oxfordshire: £2474.44
  ("E07000180", 245682), -- Vale of White Horse: £2456.82
  ("E07000181", 244388), -- West Oxfordshire: £2443.88
  ("E07000192", 228230), -- Cannock Chase: £2282.30
  ("E07000193", 225748), -- East Staffordshire: £2257.48
  ("E07000194", 225921), -- Lichfield: £2259.21
  ("E07000195", 224485), -- Newcastle-under-Lyme: £2244.85
  ("E07000196", 221966), -- South Staffordshire: £2219.66
  ("E07000197", 221078), -- Stafford: £2210.78
  ("E07000198", 224043), -- Staffordshire Moorlands: £2240.43
  ("E07000199", 220981), -- Tamworth: £2209.81
  ("E07000200", 223316), -- Babergh: £2233.16
  ("E07000202", 235854), -- Ipswich: £2358.54
  ("E07000203", 220843), -- Mid Suffolk: £2208.43
  ("E07000207", 244292), -- Elmbridge: £2442.92
  ("E07000208", 241684), -- Epsom and Ewell: £2416.84
  ("E07000209", 242889), -- Guildford: £2428.89
  ("E07000210", 240575), -- Mole Valley: £2405.75
  ("E07000211", 245920), -- Reigate and Banstead: £2459.20
  ("E07000212", 238006), -- Runnymede: £2380.06
  ("E07000213", 241278), -- Spelthorne: £2412.78
  ("E07000214", 246786), -- Surrey Heath: £2467.86
  ("E07000215", 247162), -- Tandridge: £2471.62
  ("E07000216", 248385), -- Waverley: £2483.85
  ("E07000217", 248203), -- Woking: £2482.03
  ("E07000218", 243178), -- North Warwickshire: £2431.78
  ("E07000219", 239813), -- Nuneaton and Bedworth: £2398.13
  ("E07000220", 237804), -- Rugby: £2378.04
  ("E07000221", 237991), -- Stratford-on-Avon: £2379.91
  ("E07000222", 235653), -- Warwick: £2356.53
  ("E07000223", 243250), -- Adur: £2432.50
  ("E07000224", 237109), -- Arun: £2371.09
  ("E07000225", 234640), -- Chichester: £2346.40
  ("E07000226", 230649), -- Crawley: £2306.49
  ("E07000227", 232154), -- Horsham: £2321.54
  ("E07000228", 235649), -- Mid Sussex: £2356.49
  ("E07000229", 234312), -- Worthing: £2343.12
  ("E07000234", 230272), -- Bromsgrove: £2302.72
  ("E07000235", 228082), -- Malvern Hills: £2280.82
  ("E07000236", 228933), -- Redditch: £2289.33
  ("E07000237", 223393), -- Worcester: £2233.93
  ("E07000238", 220098), -- Wychavon: £2200.98
  ("E07000239", 232749), -- Wyre Forest: £2327.49
  ("E07000240", 230595), -- St Albans: £2305.95
  ("E07000241", 233346), -- Welwyn Hatfield: £2333.46
  ("E07000242", 233963), -- East Hertfordshire: £2339.63
  ("E07000243", 228128), -- Stevenage: £2281.28
  ("E07000244", 222236), -- East Suffolk: £2222.36
  ("E07000245", 224300), -- West Suffolk: £2243.00
  ("E08000001", 226653), -- Bolton: £2266.53
  ("E08000002", 241458), -- Bury: £2414.58
  ("E08000003", 218303), -- Manchester: £2183.03
  ("E08000004", 245940), -- Oldham: £2459.40
  ("E08000005", 245809), -- Rochdale: £2458.09
  ("E08000006", 245202), -- Salford: £2452.02
  ("E08000007", 247531), -- Stockport: £2475.31
  ("E08000008", 231180), -- Tameside: £2311.80
  ("E08000009", 212254), -- Trafford: £2122.54
  ("E08000010", 203128), -- Wigan: £2031.28
  ("E08000011", 237128), -- Knowsley: £2371.28
  ("E08000012", 254645), -- Liverpool: £2546.45
  ("E08000013", 228853), -- St Helens: £2288.53
  ("E08000014", 246092), -- Sefton: £2460.92
  ("E08000015", 238166), -- Wirral: £2381.66
  ("E08000017", 211050), -- Doncaster: £2110.50
  ("E08000018", 228326), -- Rotherham: £2283.26
  ("E08000021", 241315), -- Newcastle upon Tyne: £2413.15
  ("E08000022", 233645), -- North Tyneside: £2336.45
  ("E08000023", 231118), -- South Tyneside: £2311.18
  ("E08000024", 209279), -- Sunderland: £2092.79
  ("E08000025", 224541), -- Birmingham: £2245.41
  ("E08000026", 241368), -- Coventry: £2413.68
  ("E08000027", 203857), -- Dudley: £2038.57
  ("E08000028", 213345), -- Sandwell: £2133.45
  ("E08000029", 208781), -- Solihull: £2087.81
  ("E08000030", 249827), -- Walsall: £2498.27
  ("E08000031", 241398), -- Wolverhampton: £2413.98
  ("E08000032", 224615), -- Bradford: £2246.15
  ("E08000033", 230233), -- Calderdale: £2302.33
  ("E08000034", 232176), -- Kirklees: £2321.76
  ("E08000035", 217239), -- Leeds: £2172.39
  ("E08000036", 218593), -- Wakefield: £2185.93
  ("E08000037", 257846), -- Gateshead: £2578.46
  ("E08000038", 224135), -- Barnsley: £2241.35
  ("E08000039", 238876), -- Sheffield: £2388.76
  ("E09000001", 127407), -- City of London: £1274.07
  ("E09000002", 209814), -- Barking and Dagenham: £2098.14
  ("E09000003", 203552), -- Barnet: £2035.52
  ("E09000004", 225803), -- Bexley: £2258.03
  ("E09000005", 213315), -- Brent: £2133.15
  ("E09000006", 204246), -- Bromley: £2042.46
  ("E09000007", 210669), -- Camden: £2106.69
  ("E09000008", 248048), -- Croydon: £2480.48
  ("E09000009", 204102), -- Ealing: £2041.02
  ("E09000010", 216402), -- Enfield: £2164.02
  ("E09000011", 201181), -- Greenwich: £2011.81
  ("E09000012", 196651), -- Hackney: £1966.51
  ("E09000013", 145142), -- Hammersmith and Fulham: £1451.42
  ("E09000014", 220794), -- Haringey: £2207.94
  ("E09000015", 239586), -- Harrow: £2395.86
  ("E09000016", 231355), -- Havering: £2313.55
  ("E09000017", 195238), -- Hillingdon: £1952.38
  ("E09000018", 208582), -- Hounslow: £2085.82
  ("E09000019", 201210), -- Islington: £2012.10
  ("E09000020", 159159), -- Kensington and Chelsea: £1591.59
  ("E09000021", 248934), -- Kingston upon Thames: £2489.34
  ("E09000022", 195395), -- Lambeth: £1953.95
  ("E09000023", 213513), -- Lewisham: £2135.13
  ("E09000024", 209443), -- Merton: £2094.43
  ("E09000025", 185596), -- Newham: £1855.96
  ("E09000026", 218967), -- Redbridge: £2189.67
  ("E09000027", 237207), -- Richmond upon Thames: £2372.07
  ("E09000028", 187790), -- Southwark: £1877.90
  ("E09000029", 226972), -- Sutton: £2269.72
  ("E09000030", 175457), -- Tower Hamlets: £1754.57
  ("E09000031", 227765), -- Waltham Forest: £2277.65
  ("E09000032", 99775), -- Wandsworth: £997.75
  ("E09000033", 101900) -- Westminster: £1019.00

]
def bandD (region : String) (fallback : Int) : Int :=
  match bandDByONS.find? (fun row => row.1 == region) with
  | some row => row.2
  | none => fallback
/-- MHCLG2026-27 Tables8a/8c: authority own BandD excluding parish precepts.
Each figure below is independently read from the2026 official ODS, not the2025 array. -/
def bandDByONS26 : List (String × Int) := [
  ("E06000001", 212469), -- Hartlepool: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,124.69
  ("E06000002", 211586), -- Middlesbrough: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,115.86
  ("E06000003", 209403), -- Redcar and Cleveland: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,094.03
  ("E06000004", 213991), -- Stockton-on-Tees: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,139.91
  ("E06000005", 205687), -- Darlington: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,056.87
  ("E06000006", 193881), -- Halton: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,938.81
  ("E06000007", 200750), -- Warrington: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,007.50
  ("E06000008", 206296), -- Blackburn with Darwen: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,062.96
  ("E06000009", 212609), -- Blackpool: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,126.09
  ("E06000010", 187346), -- Kingston upon Hull: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,873.46
  ("E06000011", 196890), -- East Riding of Yorkshire: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,968.90
  ("E06000012", 203988), -- North East Lincolnshire: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,039.88
  ("E06000013", 188470), -- North Lincolnshire: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,884.70
  ("E06000014", 181743), -- York: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,817.43
  ("E06000015", 189899), -- Derby: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,898.99
  ("E06000016", 212187), -- Leicester: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,121.87
  ("E06000017", 226333), -- Rutland: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,263.33
  ("E06000018", 234208), -- Nottingham: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,342.08
  ("E06000019", 206764), -- Herefordshire: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,067.64
  ("E06000020", 169419), -- Telford and Wrekin: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,694.19
  ("E06000021", 178378), -- Stoke-on-Trent: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,783.78
  ("E06000022", 191403), -- Bath and North East Somerset: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,914.03
  ("E06000023", 231005), -- Bristol: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,310.05
  ("E06000024", 195501), -- North Somerset: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,955.01
  ("E06000025", 202771), -- South Gloucestershire: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,027.71
  ("E06000026", 202897), -- Plymouth: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,028.97
  ("E06000027", 204411), -- Torbay: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,044.11
  ("E06000030", 186650), -- Swindon: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,866.50
  ("E06000031", 183672), -- Peterborough: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,836.72
  ("E06000032", 201962), -- Luton: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,019.62
  ("E06000033", 188847), -- Southend-on-Sea: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,888.47
  ("E06000034", 188685), -- Thurrock: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,886.85
  ("E06000035", 193433), -- Medway: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,934.33
  ("E06000036", 178146), -- Bracknell Forest: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,781.46
  ("E06000037", 201732), -- West Berkshire: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,017.32
  ("E06000038", 222318), -- Reading: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,223.18
  ("E06000039", 201905), -- Slough: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,019.05
  ("E06000040", 152663), -- Windsor and Maidenhead: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,526.63
  ("E06000041", 202740), -- Wokingham: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,027.40
  ("E06000042", 184753), -- Milton Keynes: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,847.53
  ("E06000043", 218042), -- Brighton and Hove: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,180.42
  ("E06000044", 190841), -- Portsmouth: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,908.41
  ("E06000045", 199818), -- Southampton: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,998.18
  ("E06000046", 210377), -- Isle of Wight: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,103.77
  ("E06000047", 207111), -- Durham: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,071.11
  ("E06000049", 197595), -- Cheshire East: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,975.95
  ("E06000050", 207679), -- Cheshire West and Chester: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,076.79
  ("E06000051", 196909), -- Shropshire: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,969.09
  ("E06000052", 208636), -- Cornwall: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,086.36
  ("E06000053", 174476), -- Isles of Scilly: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,744.76
  ("E06000054", 198115), -- Wiltshire: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,981.15
  ("E06000055", 201128), -- Bedford: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,011.28
  ("E06000056", 193154), -- Central Bedfordshire: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,931.54
  ("E06000057", 227936), -- Northumberland: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,279.36
  ("E06000058", 198046), -- Bournemouth, Christchurch and Poole: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,980.46
  ("E06000059", 220590), -- Dorset: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,205.90
  ("E06000060", 203750), -- Buckinghamshire: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,037.50
  ("E06000061", 191823), -- North Northamptonshire: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,918.23
  ("E06000062", 195940), -- West Northamptonshire: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,959.40
  ("E06000063", 200264), -- Cumberland: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,002.64
  ("E06000064", 201473), -- Westmorland and Furness: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,014.73
  ("E06000065", 203632), -- North Yorkshire: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,036.32
  ("E06000066", 195089), -- Somerset: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,950.89
  ("E07000008", 23907), -- Cambridge: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP239.07
  ("E07000009", 14214), -- East Cambridgeshire: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP142.14
  ("E07000010", 25335), -- Fenland: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP253.35
  ("E07000011", 17085), -- Huntingdonshire: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP170.85
  ("E07000012", 18064), -- South Cambridgeshire: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP180.64
  ("E07000032", 20377), -- Amber Valley: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP203.77
  ("E07000033", 21520), -- Bolsover: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP215.20
  ("E07000034", 20239), -- Chesterfield: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP202.39
  ("E07000035", 25137), -- Derbyshire Dales: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP251.37
  ("E07000036", 22022), -- Erewash: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP220.22
  ("E07000037", 23089), -- High Peak: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP230.89
  ("E07000038", 22315), -- North East Derbyshire: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP223.15
  ("E07000039", 19078), -- South Derbyshire: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP190.78
  ("E07000040", 17692), -- East Devon: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP176.92
  ("E07000041", 19131), -- Exeter: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP191.31
  ("E07000042", 24629), -- Mid Devon: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP246.29
  ("E07000043", 22316), -- North Devon: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP223.16
  ("E07000044", 20254), -- South Hams: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP202.54
  ("E07000045", 20833), -- Teignbridge: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP208.33
  ("E07000046", 20101), -- Torridge: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP201.01
  ("E07000047", 27746), -- West Devon: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP277.46
  ("E07000061", 29459), -- Eastbourne: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP294.59
  ("E07000062", 31689), -- Hastings: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP316.89
  ("E07000063", 24202), -- Lewes: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP242.02
  ("E07000064", 23413), -- Rother: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP234.13
  ("E07000065", 22114), -- Wealden: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP221.14
  ("E07000066", 30456), -- Basildon: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP304.56
  ("E07000067", 20601), -- Braintree: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP206.01
  ("E07000068", 22349), -- Brentwood: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP223.49
  ("E07000069", 29880), -- Castle Point: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP298.80
  ("E07000070", 23485), -- Chelmsford: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP234.85
  ("E07000071", 23115), -- Colchester: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP231.15
  ("E07000072", 17712), -- Epping Forest: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP177.12
  ("E07000073", 28890), -- Harlow: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP288.90
  ("E07000074", 23895), -- Maldon: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP238.95
  ("E07000075", 27288), -- Rochford: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP272.88
  ("E07000076", 20548), -- Tendring: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP205.48
  ("E07000077", 18746), -- Uttlesford: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP187.46
  ("E07000078", 25211), -- Cheltenham: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP252.11
  ("E07000079", 16393), -- Cotswold: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP163.93
  ("E07000080", 21829), -- Forest of Dean: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP218.29
  ("E07000081", 24413), -- Gloucester: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP244.13
  ("E07000082", 25035), -- Stroud: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP250.35
  ("E07000083", 15436), -- Tewkesbury: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP154.36
  ("E07000084", 15142), -- Basingstoke and Deane: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP151.42
  ("E07000085", 15692), -- East Hampshire: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP156.92
  ("E07000086", 13171), -- Eastleigh: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP131.71
  ("E07000087", 19714), -- Fareham: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP197.14
  ("E07000088", 27088), -- Gosport: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP270.88
  ("E07000089", 21020), -- Hart: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP210.20
  ("E07000090", 24687), -- Havant: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP246.87
  ("E07000091", 21192), -- New Forest: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP211.92
  ("E07000092", 24687), -- Rushmoor: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP246.87
  ("E07000093", 18076), -- Test Valley: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP180.76
  ("E07000094", 19410), -- Winchester: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP194.10
  ("E07000095", 16824), -- Broxbourne: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP168.24
  ("E07000096", 24321), -- Dacorum: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP243.21
  ("E07000098", 21634), -- Hertsmere: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP216.34
  ("E07000099", 27579), -- North Hertfordshire: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP275.79
  ("E07000102", 21253), -- Three Rivers: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP212.53
  ("E07000103", 30851), -- Watford: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP308.51
  ("E07000105", 19937), -- Ashford: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP199.37
  ("E07000106", 25443), -- Canterbury: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP254.43
  ("E07000107", 18864), -- Dartford: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP188.64
  ("E07000108", 22734), -- Dover: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP227.34
  ("E07000109", 24507), -- Gravesham: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP245.07
  ("E07000110", 31068), -- Maidstone: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP310.68
  ("E07000111", 25848), -- Sevenoaks: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP258.48
  ("E07000112", 31392), -- Folkestone and Hythe: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP313.92
  ("E07000113", 21276), -- Swale: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP212.76
  ("E07000114", 27915), -- Thanet: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP279.15
  ("E07000115", 25265), -- Tonbridge and Malling: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP252.65
  ("E07000116", 21710), -- Tunbridge Wells: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP217.10
  ("E07000117", 35144), -- Burnley: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP351.44
  ("E07000118", 21599), -- Chorley: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP215.99
  ("E07000119", 23911), -- Fylde: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP239.11
  ("E07000120", 27646), -- Hyndburn: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP276.46
  ("E07000121", 27220), -- Lancaster: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP272.20
  ("E07000122", 31671), -- Pendle: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP316.71
  ("E07000123", 37534), -- Preston: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP375.34
  ("E07000124", 17069), -- Ribble Valley: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP170.69
  ("E07000125", 32716), -- Rossendale: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP327.16
  ("E07000126", 24128), -- South Ribble: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP241.28
  ("E07000127", 24571), -- West Lancashire: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP245.71
  ("E07000128", 24005), -- Wyre: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP240.05
  ("E07000129", 20062), -- Blaby: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP200.62
  ("E07000130", 17709), -- Charnwood: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP177.09
  ("E07000131", 17413), -- Harborough: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP174.13
  ("E07000132", 16402), -- Hinckley and Bosworth: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP164.02
  ("E07000133", 24488), -- Melton: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP244.88
  ("E07000134", 18901), -- North West Leicestershire: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP189.01
  ("E07000135", 26818), -- Oadby and Wigston: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP268.18
  ("E07000136", 26937), -- Boston: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP269.37
  ("E07000137", 17667), -- East Lindsey: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP176.67
  ("E07000138", 31698), -- Lincoln: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP316.98
  ("E07000139", 20567), -- North Kesteven: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP205.67
  ("E07000140", 22214), -- South Holland: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP222.14
  ("E07000141", 19503), -- South Kesteven: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP195.03
  ("E07000142", 25614), -- West Lindsey: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP256.14
  ("E07000143", 12545), -- Breckland: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP125.45
  ("E07000144", 13574), -- Broadland: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP135.74
  ("E07000145", 19825), -- Great Yarmouth: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP198.25
  ("E07000146", 17419), -- Kings Lynn and West Norfolk: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP174.19
  ("E07000147", 17865), -- North Norfolk: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP178.65
  ("E07000148", 31526), -- Norwich: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP315.26
  ("E07000149", 18014), -- South Norfolk: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP180.14
  ("E07000170", 21320), -- Ashfield: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP213.20
  ("E07000171", 21205), -- Bassetlaw: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP212.05
  ("E07000172", 19934), -- Broxtowe: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP199.34
  ("E07000173", 20032), -- Gedling: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP200.32
  ("E07000174", 21272), -- Mansfield: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP212.72
  ("E07000175", 19860), -- Newark and Sherwood: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP198.60
  ("E07000176", 18382), -- Rushcliffe: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP183.82
  ("E07000177", 16350), -- Cherwell: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP163.50
  ("E07000178", 36738), -- Oxford: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP367.38
  ("E07000179", 15624), -- South Oxfordshire: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP156.24
  ("E07000180", 16669), -- Vale of White Horse: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP166.69
  ("E07000181", 13438), -- West Oxfordshire: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP134.38
  ("E07000192", 25881), -- Cannock Chase: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP258.81
  ("E07000193", 22180), -- East Staffordshire: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP221.80
  ("E07000194", 20179), -- Lichfield: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP201.79
  ("E07000195", 22748), -- Newcastle-under-Lyme: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP227.48
  ("E07000196", 15034), -- South Staffordshire: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP150.34
  ("E07000197", 18409), -- Stafford: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP184.09
  ("E07000198", 19150), -- Staffordshire Moorlands: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP191.50
  ("E07000199", 21500), -- Tamworth: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP215.00
  ("E07000200", 19952), -- Babergh: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP199.52
  ("E07000202", 43209), -- Ipswich: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP432.09
  ("E07000203", 18026), -- Mid Suffolk: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP180.26
  ("E07000207", 26588), -- Elmbridge: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP265.88
  ("E07000208", 23985), -- Epsom and Ewell: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP239.85
  ("E07000209", 21019), -- Guildford: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP210.19
  ("E07000210", 21759), -- Mole Valley: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP217.59
  ("E07000211", 26487), -- Reigate and Banstead: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP264.87
  ("E07000212", 20200), -- Runnymede: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP202.00
  ("E07000213", 23550), -- Spelthorne: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP235.50
  ("E07000214", 26807), -- Surrey Heath: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP268.07
  ("E07000215", 25986), -- Tandridge: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP259.86
  ("E07000216", 22025), -- Waverley: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP220.25
  ("E07000217", 30705), -- Woking: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP307.05
  ("E07000218", 24275), -- North Warwickshire: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP242.75
  ("E07000219", 27959), -- Nuneaton and Bedworth: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP279.59
  ("E07000220", 23032), -- Rugby: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP230.32
  ("E07000221", 17418), -- Stratford-on-Avon: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP174.18
  ("E07000222", 19321), -- Warwick: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP193.21
  ("E07000223", 35399), -- Adur: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP353.99
  ("E07000224", 22104), -- Arun: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP221.04
  ("E07000225", 19780), -- Chichester: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP197.80
  ("E07000226", 24619), -- Crawley: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP246.19
  ("E07000227", 18771), -- Horsham: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP187.71
  ("E07000228", 20222), -- Mid Sussex: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP202.22
  ("E07000229", 28386), -- Worthing: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP283.86
  ("E07000234", 26518), -- Bromsgrove: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP265.18
  ("E07000235", 18260), -- Malvern Hills: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP182.60
  ("E07000236", 28594), -- Redditch: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP285.94
  ("E07000237", 22601), -- Worcester: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP226.01
  ("E07000238", 12821), -- Wychavon: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP128.21
  ("E07000239", 25808), -- Wyre Forest: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP258.08
  ("E07000240", 21422), -- St Albans: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP214.22
  ("E07000241", 25200), -- Welwyn Hatfield: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP252.00
  ("E07000242", 20703), -- East Hertfordshire: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP207.03
  ("E07000243", 25378), -- Stevenage: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP253.78
  ("E07000244", 19782), -- East Suffolk: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP197.82
  ("E07000245", 20970), -- West Suffolk: Table_8c2026-27 "BandD council tax excluding parish precepts" GBP209.70
  ("E08000001", 195308), -- Bolton: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,953.08
  ("E08000002", 211590), -- Bury: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,115.90
  ("E08000003", 187279), -- Manchester: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,872.79
  ("E08000004", 215622), -- Oldham: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,156.22
  ("E08000005", 216158), -- Rochdale: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,161.58
  ("E08000006", 215520), -- Salford: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,155.20
  ("E08000007", 217965), -- Stockport: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,179.65
  ("E08000008", 200738), -- Tameside: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,007.38
  ("E08000009", 185054), -- Trafford: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,850.54
  ("E08000010", 171229), -- Wigan: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,712.29
  ("E08000011", 202894), -- Knowsley: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,028.94
  ("E08000012", 225437), -- Liverpool: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,254.37
  ("E08000013", 197565), -- St Helens: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,975.65
  ("E08000014", 214551), -- Sefton: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,145.51
  ("E08000015", 208137), -- Wirral: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,081.37
  ("E08000017", 174986), -- Doncaster: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,749.86
  ("E08000018", 194452), -- Rotherham: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,944.52
  ("E08000021", 222121), -- Newcastle upon Tyne: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,221.21
  ("E08000022", 214232), -- North Tyneside: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,142.32
  ("E08000023", 211498), -- South Tyneside: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,114.98
  ("E08000024", 187680), -- Sunderland: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,876.80
  ("E08000025", 202348), -- Birmingham: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,023.48
  ("E08000026", 218640), -- Coventry: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,186.40
  ("E08000027", 181515), -- Dudley: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,815.15
  ("E08000028", 191477), -- Sandwell: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,914.77
  ("E08000029", 184327), -- Solihull: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,843.27
  ("E08000030", 229779), -- Walsall: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,297.79
  ("E08000031", 220930), -- Wolverhampton: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,209.30
  ("E08000032", 196528), -- Bradford: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,965.28
  ("E08000033", 203419), -- Calderdale: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,034.19
  ("E08000034", 206242), -- Kirklees: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,062.42
  ("E08000035", 190374), -- Leeds: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,903.74
  ("E08000036", 189163), -- Wakefield: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,891.63
  ("E08000037", 239607), -- Gateshead: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,396.07
  ("E08000038", 194229), -- Barnsley: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,942.29
  ("E08000039", 213023), -- Sheffield: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,130.23
  ("E09000001", 111238), -- City of London: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,112.38
  ("E09000002", 168800), -- Barking and Dagenham: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,688.00
  ("E09000003", 162209), -- Barnet: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,622.09
  ("E09000004", 185585), -- Bexley: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,855.85
  ("E09000005", 172476), -- Brent: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,724.76
  ("E09000006", 162953), -- Bromley: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,629.53
  ("E09000007", 169704), -- Camden: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,697.04
  ("E09000008", 208940), -- Croydon: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,089.40
  ("E09000009", 162802), -- Ealing: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,628.02
  ("E09000010", 175716), -- Enfield: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,757.16
  ("E09000011", 159735), -- Greenwich: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,597.35
  ("E09000012", 154979), -- Hackney: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,549.79
  ("E09000013", 100900), -- Hammersmith and Fulham: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,009.00
  ("E09000014", 180327), -- Haringey: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,803.27
  ("E09000015", 200056), -- Harrow: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,000.56
  ("E09000016", 191415), -- Havering: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,914.15
  ("E09000017", 153495), -- Hillingdon: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,534.95
  ("E09000018", 167505), -- Hounslow: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,675.05
  ("E09000019", 159764), -- Islington: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,597.64
  ("E09000020", 115614), -- Kensington and Chelsea: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,156.14
  ("E09000021", 209869), -- Kingston upon Thames: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP2,098.69
  ("E09000022", 153660), -- Lambeth: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,536.60
  ("E09000023", 172682), -- Lewisham: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,726.82
  ("E09000024", 163625), -- Merton: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,636.25
  ("E09000025", 143372), -- Newham: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,433.72
  ("E09000026", 178407), -- Redbridge: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,784.07
  ("E09000027", 197559), -- Richmond upon Thames: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,975.59
  ("E09000028", 145675), -- Southwark: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,456.75
  ("E09000029", 186813), -- Sutton: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,868.13
  ("E09000030", 132727), -- Tower Hamlets: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,327.27
  ("E09000031", 187645), -- Waltham Forest: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP1,876.45
  ("E09000032", 51770), -- Wandsworth: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP517.70
  ("E09000033", 53774) -- Westminster: Table_8a2026-27 "BandD council tax excluding parish precepts" GBP537.74
]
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
def scotlandTaxByBand (region : String) (band : Nat) : Int :=
  match scotlandTaxByAuthority.find? (fun row => row.1 == region) with
  | some row => row.2.getD band 0
  | none => 0

/-- Generated from the official Scottish Government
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
def scotlandTaxByBand26 (region : String) (band : Nat) : Int :=
  match scotlandTaxByAuthority26.find? (fun row => row.1 == region) with
  | some row => row.2.getD band 0
  | none => 0

end UkGlobal.CouncilTaxRates
