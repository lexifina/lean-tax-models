/- MHCLG 2025-26 authority average Band D rates, excluding parish precepts.
  Table 8a (London/metropolitan/unitary authorities) and Table 8c (shire districts),
  ODS SHA-256 7d9f98b6c152d276d7fb672db0a7cec866df24e175bb28ebb55cbe845a8afbc3. Statutory authority setting and band ratios: LGFA 1992 ss.
  5(1)-(2), 30(1)-(2), 31A, 36(1). -/
namespace UkGlobal.CouncilTaxRates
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
  ("E06000053", 166183),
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
  ("E09000001", 105946),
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
