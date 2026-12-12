/-! Scottish Government, CTAS 2026, "COUNCIL TAX BY BAND 2026-27": 32 councils, Bands A-H floored to whole GBP,
parsed from `law/gov_scot_ctas2026_council_tax_by_band_2026-27.xlsx` (sha256 fa3f5ed1b3261293bb4603d0a3f5dff5d76ca65c10583af754c7701f7443b1ad) by `the build tools`, which reads only
that workbook. Do not edit. -/

namespace UkTableAnchors

def expectedScotland26 : List (String × List Int) := [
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
  ("Scotland:West Lothian", [1085, 1265, 1446, 1627, 2138, 2644, 3187, 3987])]

end UkTableAnchors
