/-! Scottish Government, CTAS, "COUNCIL TAX BY BAND 2025-26": 32 councils, Bands A-H floored to whole GBP,
parsed from `law/gov_scot_ctas2025_council_tax_by_band_2025-26.xlsx` (sha256 6b21e7e41c63cd4dc77b32114635864a0471973aa968c30f271055efc912bc70) by `the build tools`, which reads only
that workbook. Do not edit. -/

namespace UkTableAnchors

def expectedScotland25 : List (String × List Int) := [
  ("Scotland:Aberdeen City", [1090, 1272, 1454, 1636, 2149, 2658, 3204, 4008]),
  ("Scotland:Aberdeenshire", [1021, 1192, 1362, 1532, 2013, 2490, 3001, 3755]),
  ("Scotland:Angus", [974, 1136, 1299, 1461, 1920, 2374, 2862, 3580]),
  ("Scotland:Argyll and Bute", [1083, 1264, 1445, 1625, 2135, 2641, 3183, 3982]),
  ("Scotland:City of Edinburgh", [1042, 1216, 1389, 1563, 2054, 2540, 3061, 3830]),
  ("Scotland:Clackmannanshire", [1062, 1240, 1417, 1594, 2094, 2590, 3122, 3906]),
  ("Scotland:Dumfries and Galloway", [969, 1131, 1293, 1454, 1911, 2364, 2849, 3564]),
  ("Scotland:Dundee City", [1070, 1248, 1426, 1605, 2109, 2608, 3143, 3933]),
  ("Scotland:East Ayrshire", [1070, 1249, 1427, 1606, 2110, 2610, 3145, 3935]),
  ("Scotland:East Dunbartonshire", [1066, 1244, 1421, 1599, 2101, 2599, 3132, 3919]),
  ("Scotland:East Lothian", [1052, 1228, 1403, 1579, 2074, 2566, 3092, 3868]),
  ("Scotland:East Renfrewshire", [1018, 1188, 1358, 1528, 2008, 2483, 2993, 3744]),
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
  ("Scotland:West Lothian", [1010, 1178, 1347, 1515, 1991, 2462, 2967, 3712])]

end UkTableAnchors
