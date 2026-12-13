import UsGlobal.Place
import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-
# Los Angeles County per-TRA ad valorem property tax rate lookup (2025 and 2026)

Sources:
* LA County Secured Tax Roll FY 2025-26 (official billing data, LA County Treasurer &
  Tax Collector, open data API, fetched 2026-11-26).
  Effective TRA rates derived from TYPE_2 billing amounts: total_tax / net_assessed
  for t1=0 parcels (318 parcels in 2026, 249 in 2025).
  Reflect the LA Auditor-Controller FY 2025-26 Tax Rate Book:
  Cal. Const. art. XIII A § 1 (b): "ad valorem taxes ... in excess of one percent ...
  sufficient to meet ... debt service on any indebtedness approved by the voters".
  The held FY 2025-26 Tax Rate Resolution (`us/law/la_fy25-26_tax_rate_resolution.ocr.txt`)
  confirms "Countywide General Tax Levy 1.000000" and lists district debt-service rates.
* LA County Secured Tax Roll FY 2026-27, same open data API,
  fetched 2026-11-26T10:29:25Z, HTTP 200, SHA256 documented in source.json,
  grids/us_ft_wo6_la_advalorem_2026_grid/raw/authority_output.jsonl.
  FY 2026-27 Tax Rate Book not separately held; rates from official billing amounts.

Conditions:
* Region "CA-LA", kind realEstate, usLaAnnualAdValorem true: use per-TRA rate lookup.
* TRA not in lookup: fall back to 1 % (Prop 13 general levy only).
* 44/425 FY 2026-27 parcels (TYPE_1 city/district charges): not modelled
  (additional inputs not in the case schema).
-/

namespace UsGlobal.LaAdValorem
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

/-! A15 (12 Dec 2026), law fix: the per-TRA rates below were effective rates derived from billing (total tax / net assessed
of sample parcels); 462 of the 635 differed from the rates the LA County Auditor-Controller publishes for the TRA (tax-rate
lookup, FY 2025-26 and 2026-27; saved in us/law/la_tra_rates_fy*/), by 1 to 2,591 parts in 10^8. Each now carries the
published total, less the published WATER DISTRICT rate for the land-only TRAs of `laHasLandOnlyDebt` (that rate is
`laTraLandRate`, on land value; its 2026 value 244030 -> 244032 as published). Proof: UsGlobal/LaTraProof.lean. -/
/-- LA County per-TRA effective rate (TYPE_2, t1=0 parcels) for FY 2025-26.
    Parts per 10^8; e.g. 1185824 = 1.185824 %. Default 1000000 = 1 %. -/
def laTraRate2025 (tra : String) : Nat :=
  match tra with
  | "00013" => 1187380
  | "00016" => 1187380
  | "00037" => 1187380
  | "00208" => 1187380
  | "00218" => 1186105
  | "00220" => 1186105
  | "00223" => 1186105
  | "00331" => 1188636
  | "00397" => 1186105
  | "00408" => 1187380
  | "00431" => 1186105
  | "00439" => 1186105
  | "00547" => 1188636
  | "00554" => 1188636
  | "00567" => 1188636
  | "00584" => 1188636
  | "00623" => 1188636
  | "00660" => 1344125
  | "00699" => 1182029
  | "00708" => 1182029
  | "00777" => 1182029
  | "00824" => 1182029
  | "00908" => 1182029
  | "00933" => 1186105
  | "00935" => 1186105
  | "00947" => 1182029
  | "01277" => 1182029
  | "01441" => 1233086
  | "01512" => 1175148
  | "01635" => 1186429
  | "01642" => 1175148
  | "01698" => 1168148
  | "02279" => 1203155
  | "02413" => 1188022
  | "02417" => 1188022
  | "02438" => 1188022
  | "02530" => 1107902
  | "02627" => 1115829
  | "02631" => 1186429
  | "02633" => 1115829
  | "02642" => 1186429
  | "02764" => 1182029
  | "03452" => 1174500
  | "03733" => 1203155
  | "03803" => 1188022
  | "03905" => 1203155
  | "03907" => 1203155
  | "04212" => 1137038
  | "04500" => 1137038
  | "04542" => 1137038
  | "04656" => 1137038
  | "04668" => 1137038
  | "04677" => 1071376
  | "04683" => 1137038
  | "04684" => 1137038
  | "04687" => 1137038
  | "04704" => 1137038
  | "04709" => 1137038
  | "04810" => 1203155
  | "04815" => 1203155
  | "04823" => 1203155
  | "04896" => 1203155
  | "04935" => 1134231
  | "04981" => 1134231
  | "05372" => 1203155
  | "05438" => 1203155
  | "05558" => 1203155
  | "05605" => 1203155
  | "05606" => 1203155
  | "05618" => 1203155
  | "05720" => 1203155
  | "05726" => 1203155
  | "05813" => 1203155
  | "05835" => 1203155
  | "05854" => 1203155
  | "05858" => 1203155
  | "05868" => 1174500
  | "05891" => 1203155
  | "05965" => 1134231
  | "05968" => 1134231
  | "05978" => 1134231
  | "06105" => 1203155
  | "06106" => 1203155
  | "06393" => 1188022
  | "06419" => 1186105
  | "06727" => 1188022
  | "06797" => 1182029
  | "06923" => 1233086
  | "06934" => 1233086
  | "07007" => 1233086
  | "07017" => 1233086
  | "07018" => 1233086
  | "07036" => 1233086
  | "07363" => 1233086
  | "07524" => 1233086
  | "07613" => 1188022
  | "07652" => 1186429
  | "08030" => 1134231
  | "08083" => 1188022
  | "08085" => 1188022
  | "08117" => 1134231
  | "08129" => 1182029
  | "08680" => 1233086
  | "08709" => 1182029
  | "08734" => 1182029
  | "08831" => 1187380
  | "08849" => 1187380
  | "08850" => 1187380
  | "08852" => 1187380
  | "08856" => 1187380
  | "08859" => 1187380
  | "08912" => 1186429
  | "08919" => 1078063
  | "08925" => 1148553
  | "08933" => 1078063
  | "08995" => 1186429
  | "09036" => 1134231
  | "09149" => 1188636
  | "09205" => 1188022
  | "09423" => 1182029
  | "09535" => 1188022
  | "09557" => 1188022
  | "09561" => 1188022
  | "09569" => 1188022
  | "09573" => 1182029
  | "09610" => 1188022
  | "09820" => 1162020
  | "09822" => 1162020
  | "09864" => 1182029
  | "09915" => 1188022
  | "09917" => 1188022
  | "09920" => 1188022
  | "09926" => 1188022
  | "09982" => 1186105
  | "09993" => 1188022
  | "10218" => 1203155
  | "10221" => 1203155
  | "10226" => 1203155
  | "10404" => 1188022
  | "10416" => 1233086
  | "10466" => 1233086
  | "10647" => 1188022
  | "10664" => 1203155
  | "10665" => 1203155
  | "10668" => 1188022
  | "10669" => 1188022
  | "10732" => 1188636
  | "10888" => 1134231
  | "10892" => 1134231
  | "10893" => 1134231
  | "10897" => 1134231
  | "10910" => 1134231
  | "10934" => 1134231
  | "11058" => 1233086
  | "11082" => 1188022
  | "11096" => 1203155
  | "11120" => 1188022
  | "11128" => 1233086
  | "11234" => 1188022
  | "11317" => 1188636
  | "11430" => 1203155
  | "11464" => 1134231
  | "11487" => 1203155
  | "11491" => 1203155
  | "11572" => 1134231
  | "11596" => 1134231
  | "11601" => 1134231
  | "11699" => 1134231
  | "11822" => 1203155
  | "11830" => 1186429
  | "11833" => 1186429
  | "11915" => 1182029
  | "12097" => 1186429
  | "12135" => 1186105
  | "12137" => 1182029
  | "12475" => 1182029
  | "12501" => 1186429
  | "12543" => 1186429
  | "12555" => 1188022
  | "12568" => 1203155
  | "12672" => 1188022
  | "12760" => 1203155
  | "12762" => 1174500
  | "12851" => 1186105
  | "12916" => 1134231
  | "12928" => 1186105
  | "13151" => 1186429
  | "13257" => 1187380
  | "13279" => 1188022
  | "13314" => 1134231
  | "13323" => 1134231
  | "13507" => 1188636
  | "13620" => 1188022
  | "13649" => 1186429
  | "13652" => 1186429
  | "13764" => 1146463
  | "13814" => 1188636
  | "13825" => 1188022
  | "13879" => 1186429
  | "13918" => 1188022
  | "13971" => 1186429
  | "13978" => 1186105
  | "14117" => 1188022
  | "14135" => 1188022
  | "14146" => 1174500
  | "14376" => 1188022
  | "14543" => 1203155
  | "14625" => 1188022
  | "14646" => 1203155
  | "14694" => 1233086
  | "14743" => 1188022
  | "14890" => 1188022
  | "14983" => 1134231
  | "15062" => 1188022
  | "15064" => 1188022
  | "15181" => 1134231
  | "15193" => 1186429
  | "15271" => 1188022
  | "15404" => 1186105
  | "15410" => 1186105
  | "15805" => 1188022
  | "15846" => 1188022
  | "15868" => 1188636
  | "15873" => 1188636
  | "15933" => 1182029
  | "15974" => 1182029
  | "15990" => 1182029
  | "16000" => 1182029
  | "16009" => 1182029
  | "16425" => 1174500
  | "16440" => 1134231
  | "16732" => 1188022
  | "16837" => 1188636
  | "17071" => 1233086
  | "17135" => 1233086
  | "17156" => 1186429
  | "17157" => 1186429
  | "17167" => 1182029
  | "17232" => 1182029
  | "17234" => 1182029
  | "17235" => 1182029
  | "17247" => 1182029
  | "17258" => 1182029
  | "17260" => 1182029
  | "17323" => 1188022
  | "17350" => 1182029
  | "17359" => 1161013
  | "17399" => 1188022
  | "17400" => 1161013
  -- Pure TYPE_2 (net assessed) rates for TRAs that also carry a TYPE_1 land-only bond rate (Cal. Const. art. XIII A § 1(a)-(b))
  | "04713" => 1066548
  | "05014" => 1162596
  | "06560" => 1162596
  | "06919" => 1162596
  | "06959" => 1162596
  | "06969" => 1162596
  | "06996" => 1162596
  | "07031" => 1162596
  | "07034" => 1162596
  | "07050" => 1162596
  | "07080" => 1162596
  | "07205" => 1162596
  | "07249" => 1162596
  | "07251" => 1162596
  | "07297" => 1162596
  | "07302" => 1162596
  | "07493" => 1162596
  | "08753" => 1162596
  | "08935" => 1078063
  | "09558" => 1117532
  | "10491" => 1162596
  | "11084" => 1162596
  | "11507" => 1162596
  | "11721" => 1162596
  | "14143" => 1162596
  | "14273" => 1162596
  | "14652" => 1162596
  | "14941" => 1162596
  | "15231" => 1162596
  | "15574" => 1162596
  | "15579" => 1162596
  | _ => 1000000

/-- LA County per-TRA effective rate for FY 2026-27 (from billing data, 2026-11-26). -/
def laTraRate2026 (tra : String) : Nat :=
  match tra with
  | "00013" => 1185825
  | "00016" => 1185825
  | "00037" => 1185825
  | "00042" => 1185825
  | "00064" => 1185825
  | "00068" => 1185825
  | "00208" => 1185825
  | "00212" => 1185825
  | "00219" => 1188904
  | "00223" => 1188904
  | "00304" => 1185825
  | "00342" => 1163126
  | "00379" => 1188904
  | "00397" => 1188904
  | "00408" => 1185825
  | "00431" => 1188904
  | "00450" => 1188904
  | "00547" => 1188957
  | "00548" => 1111912
  | "00554" => 1188957
  | "00567" => 1188957
  | "00574" => 1173222
  | "00576" => 1173222
  | "00580" => 1173222
  | "00584" => 1188957
  | "00652" => 1353693
  | "00660" => 1353693
  | "00699" => 1185920
  | "00708" => 1185920
  | "00777" => 1185920
  | "00801" => 1185920
  | "00824" => 1185920
  | "00908" => 1185920
  | "00933" => 1188904
  | "00965" => 1185920
  | "01299" => 1188904
  | "01327" => 1188491
  | "01372" => 1173222
  | "01446" => 1183505
  | "01512" => 1173222
  | "01513" => 1173222
  | "01635" => 1188491
  | "01699" => 1185825
  | "01714" => 1164722
  | "01724" => 1164722
  | "01725" => 1185825
  | "01860" => 1353693
  | "01948" => 1183505
  | "02036" => 1183505
  | "02417" => 1183505
  | "02418" => 1183505
  | "02428" => 1183505
  | "02530" => 1106555
  | "02631" => 1188491
  | "02764" => 1185920
  | "03153" => 1111912
  | "03170" => 1111912
  | "03192" => 1111912
  | "03435" => 1167246
  | "03445" => 1167246
  | "03449" => 1167246
  | "03457" => 1167246
  | "03710" => 1144919
  | "03733" => 1175643
  | "03823" => 1188904
  | "03907" => 1175643
  | "04030" => 1155199
  | "04259" => 1224114
  | "04260" => 1224114
  | "04261" => 1224114
  | "04264" => 1224114
  | "04265" => 1224114
  | "04295" => 1224114
  | "04340" => 1065787
  | "04499" => 1133250
  | "04500" => 1133250
  | "04538" => 1066280
  | "04542" => 1133250
  | "04564" => 1280868
  | "04568" => 1280868
  | "04569" => 1280868
  | "04571" => 1280868
  | "04572" => 1280868
  | "04575" => 1280868
  | "04591" => 1146513
  | "04596" => 1280868
  | "04623" => 1133910
  | "04625" => 1133910
  | "04648" => 1133910
  | "04651" => 1066280
  | "04668" => 1133250
  | "04669" => 1133250
  | "04670" => 1133250
  | "04681" => 1066280
  | "04683" => 1133250
  | "04684" => 1133250
  | "04687" => 1133250
  | "04697" => 1133250
  | "04704" => 1133250
  | "04709" => 1133250
  | "04810" => 1175643
  | "04852" => 1175643
  | "04853" => 1175643
  | "04857" => 1175643
  | "04986" => 1155199
  | "05148" => 1227132
  | "05178" => 1232834
  | "05225" => 1451550
  | "05237" => 1304592
  | "05292" => 1175643
  | "05372" => 1175643
  | "05439" => 1175643
  | "05452" => 1175643
  | "05553" => 1175643
  | "05720" => 1175643
  | "05726" => 1175643
  | "05733" => 1175643
  | "05742" => 1175643
  | "05813" => 1175643
  | "05815" => 1175643
  | "05835" => 1175643
  | "05844" => 1175643
  | "05854" => 1175643
  | "05856" => 1175643
  | "05858" => 1175643
  | "05870" => 1167246
  | "05871" => 1167246
  | "05963" => 1155199
  | "05965" => 1155199
  | "05968" => 1155199
  | "05978" => 1155199
  | "05987" => 1155199
  | "06174" => 1112987
  | "06243" => 1175643
  | "06257" => 1175643
  | "06393" => 1183505
  | "06419" => 1188904
  | "06461" => 1183505
  | "06532" => 1183505
  | "06563" => 1188957
  | "06587" => 1175643
  | "06612" => 1185825
  | "06727" => 1183505
  | "07006" => 1219421
  | "07007" => 1219421
  | "07017" => 1219421
  | "07237" => 1183505
  | "07383" => 1219421
  | "07414" => 1219421
  | "07439" => 1219421
  | "07651" => 1188491
  | "07652" => 1188491
  | "08030" => 1155199
  | "08055" => 1125565
  | "08060" => 1125565
  | "08066" => 1125565
  | "08117" => 1155199
  | "08129" => 1185920
  | "08563" => 1183505
  | "08682" => 1219421
  | "08831" => 1185825
  | "08849" => 1185825
  | "08850" => 1185825
  | "08852" => 1185825
  | "08856" => 1185825
  | "08859" => 1185825
  | "08912" => 1188491
  | "08916" => 1147466
  | "08922" => 1147466
  | "08925" => 1147466
  | "08926" => 1147466
  | "08968" => 1147466
  | "08986" => 1188491
  | "08995" => 1188491
  | "09034" => 1155199
  | "09144" => 1118357
  | "09147" => 1188957
  | "09149" => 1188957
  | "09150" => 1118357
  | "09340" => 1101432
  | "09406" => 1188957
  | "09423" => 1185920
  | "09542" => 1183505
  | "09552" => 1183505
  | "09557" => 1183505
  | "09559" => 1183505
  | "09576" => 1183505
  | "09582" => 1183505
  | "09590" => 1116535
  | "09610" => 1183505
  | "09718" => 1185920
  | "09813" => 1183505
  | "09819" => 1162573
  | "09820" => 1162573
  | "09821" => 1162573
  | "09836" => 1183505
  | "09860" => 1227132
  | "09864" => 1185920
  | "09872" => 1227132
  | "09878" => 1227132
  | "09891" => 1227132
  | "09915" => 1183505
  | "09920" => 1183505
  | "09926" => 1183505
  | "09982" => 1188904
  | "09997" => 1183505
  | "10218" => 1175643
  | "10221" => 1175643
  | "10226" => 1175643
  | "10228" => 1175643
  | "10464" => 1183505
  | "10550" => 1173222
  | "10588" => 1173222
  | "10647" => 1183505
  | "10664" => 1175643
  | "10669" => 1183505
  | "10670" => 1183505
  | "10690" => 1188491
  | "10721" => 1188904
  | "10738" => 1188957
  | "10742" => 1188957
  | "10754" => 1188957
  | "10897" => 1155199
  | "10904" => 1155199
  | "10934" => 1155199
  | "10939" => 1155199
  | "10975" => 1155199
  | "10976" => 1155199
  | "11064" => 1155199
  | "11096" => 1175643
  | "11128" => 1219421
  | "11246" => 1188491
  | "11317" => 1188957
  | "11416" => 1219421
  | "11430" => 1175643
  | "11487" => 1175643
  | "11489" => 1175643
  | "11583" => 1155199
  | "11640" => 1066280
  | "11655" => 1155199
  | "11658" => 1219421
  | "11906" => 1185920
  | "11915" => 1185920
  | "12025" => 1164722
  | "12137" => 1185920
  | "12501" => 1188491
  | "12539" => 1155199
  | "12659" => 1175643
  | "12660" => 1175643
  | "12662" => 1175643
  | "12711" => 1232834
  | "12762" => 1167246
  | "12916" => 1155199
  | "13270" => 1451550
  | "13323" => 1155199
  | "13449" => 1188904
  | "13472" => 1183505
  | "13507" => 1188957
  | "13513" => 1188957
  | "13541" => 1227132
  | "13764" => 1167802
  | "13767" => 1167802
  | "13798" => 1188957
  | "13814" => 1188957
  | "13840" => 1188904
  | "13895" => 1167246
  | "13932" => 1183505
  | "13935" => 1175643
  | "14045" => 1188491
  | "14117" => 1183505
  | "14127" => 1188904
  | "14134" => 1183505
  | "14138" => 1183505
  | "14154" => 1175643
  | "14448" => 1183505
  | "14544" => 1167246
  | "14573" => 1219421
  | "14625" => 1183505
  | "14646" => 1175643
  | "14694" => 1219421
  | "14887" => 1183505
  | "14890" => 1183505
  | "14931" => 1188904
  | "14953" => 1188904
  | "15064" => 1183505
  | "15068" => 1175643
  | "15181" => 1155199
  | "15197" => 1183505
  | "15361" => 1188957
  | "15390" => 1155199
  | "15514" => 1162573
  | "15535" => 1118304
  | "15868" => 1188957
  | "15873" => 1188957
  | "15933" => 1185920
  | "15969" => 1185920
  | "15974" => 1185920
  | "15990" => 1185920
  | "16168" => 1155199
  | "16193" => 1188957
  | "16369" => 1185920
  | "16424" => 1167246
  | "16531" => 1185920
  | "16550" => 1188904
  | "16730" => 1183505
  | "16784" => 1066280
  | "16837" => 1188957
  | "17135" => 1219421
  | "17175" => 1185920
  | "17188" => 1188957
  | "17258" => 1185920
  | "17262" => 1185920
  | "17336" => 1188491
  | "17343" => 1173222
  | "17356" => 1188957
  | "17359" => 1163126
  | "17362" => 1163126
  | "17570" => 1173222
  -- Pure TYPE_2 (net assessed) rates for TRAs that also carry a TYPE_1 land-only bond rate (Cal. Const. art. XIII A § 1(a)-(b))
  | "04657" => 1066280
  | "06560" => 1152451
  | "06747" => 1152451
  | "06919" => 1152451
  | "06952" => 1152451
  | "06959" => 1152451
  | "06961" => 1152451
  | "06969" => 1152451
  | "06996" => 1152451
  | "07050" => 1152451
  | "07051" => 1152451
  | "07054" => 1152451
  | "07205" => 1152451
  | "07251" => 1152451
  | "07297" => 1152451
  | "07302" => 1152451
  | "07424" => 1152451
  | "07493" => 1152451
  | "07510" => 1152451
  | "07512" => 1152451
  | "07926" => 1152451
  | "09558" => 1116535
  | "10411" => 1152451
  | "11084" => 1152451
  | "11507" => 1152451
  | "11627" => 1152451
  | "12798" => 1066280
  | "13930" => 1152451
  | "13937" => 1152451
  | "14415" => 1152451
  | "14652" => 1152451
  | "14655" => 1152451
  | "15574" => 1152451
  | "15579" => 1152451
  | "16785" => 1066280
  | "17085" => 1152451
  | "17109" => 1152451
  | _ => 1000000

/-- Per-TRA TYPE_2 (net assessed real-estate) rate for the given year key (parts per 10^8). -/
def laTraRate (year : Int) (tra : String) : Nat :=
  if year == 2025 then laTraRate2025 tra
  else if year == 2026 then laTraRate2026 tra
  else 1000000

/-- TRAs subject to LA County TYPE_1 land-only voter-approved special-district debt service
    (Cal. Const. art. XIII A § 1(b); Cal. Rev. & Tax. Code § 93; Antelope Valley-East Kern
    Water Agency land-only State Water Project debt levy on LAND_VALUE without exemption deduction,
    per LA County Secured Tax Roll FY 2025-26 rate 0.235971 % and FY 2026-27 rate 0.244030 %). -/
def laHasLandOnlyDebt (tra : String) : Bool :=
  match tra with
  | "04657" | "04713" | "05014" | "06560" | "06747" | "06919" | "06952" | "06957" | "06959" | "06961" | "06969" | "06996" | "07031" | "07034" | "07050" | "07051" | "07054" | "07080" | "07205" | "07249" | "07251" | "07297" | "07302" | "07424" | "07493" | "07510" | "07512" | "07926" | "08753" | "08935" | "09558" | "10411" | "10491" | "11084" | "11507" | "11627" | "11721" | "12798" | "13930" | "13937" | "14143" | "14273" | "14415" | "14652" | "14655" | "14941" | "15231" | "15574" | "15579" | "16785" | "17085" | "17106" | "17109" => true
  | _ => false

/-- Per-TRA TYPE_1 (land-only) voter-approved debt rate in parts per 10^8. -/
def laTraLandRate (year : Int) (tra : String) : Nat :=
  if !laHasLandOnlyDebt tra then 0
  else if year == 2025 then 235971
  else if year == 2026 then 244032  -- A15: official FY 2026-27 WATER DISTRICT rate 0.244032 (was 244030, billing-derived)
  else 0

/-!
## Statewide 58-county California ad valorem property tax (Cal. Const. art. XIII A § 1(a)-(b))

Source: California State Board of Equalization (BOE) Open Data Portal, Table 14/15
`Property_Tax_Allocations` (`https://www.boe.ca.gov/dataportal/api/odata/Property_Tax_Allocations`,
updated 2025-12-12, FY 2024-25 assessment roll — latest official statewide 58-county table,
SHA256 `235d7eca9f47a5d37b025b3d398fef375145a5b205761609f228dfbd4f4a1ff1`).
Cal. Const. art. XIII A § 1(a): "The maximum amount of any ad valorem tax on real property
shall not exceed One percent (1%) of the full cash value of such property."
Cal. Const. art. XIII A § 1(b): excludes "ad valorem taxes or special assessments to pay the
interest and redemption charges on ... any indebtedness approved by the voters".
Conditions:
* Tax years 2025 and 2026 (`g.year == 2025 || g.year == 2026`), `usState == "CA"`,
  positive `assessedValue`, and either `county` or explicit `caOverrideRateE8` in `g.household.raw`.
* County average total ad valorem rate (1.00% general levy + voter-approved bond/special-district
  overrides) from BOE FY 2024-25 is used for both 2025 and 2026 unless parcel-level
  `caOverrideRateE8` (voter-approved override rate in parts per 10^8 above 1%) is given.
* Existing Los Angeles County asset-level TRA rows (`assets` with `usLaAnnualAdValorem`) are untouched.
-/

private def caTrimStr (s : String) : String :=
  let cs := s.toList.dropWhile Char.isWhitespace
  String.ofList (cs.reverse.dropWhile Char.isWhitespace).reverse

private def caNormCounty (s : String) : String :=
  let t := (caTrimStr s).toLower
  if t.endsWith " county" then
    let cs := t.toList
    caTrimStr (String.ofList (cs.take (cs.length - 7)))
  else t

/-- California 58-county average ad valorem property tax rate (parts per 10^8; 1000000 = 1.00%).
    BOE Table 14/15 (`Property_Tax_Allocations`, FY 2024-25). Default 1000000 (1.00% Prop 13 base). -/
def caCountyRateE8 (county : String) : Nat :=
  match caNormCounty county with
  | "alameda" => 1220000
  | "alpine" => 1030000
  | "amador" => 1013000
  | "butte" => 1114000
  | "calaveras" => 1075000
  | "colusa" => 1096000
  | "contra costa" => 1151000
  | "del norte" => 1037000
  | "el dorado" => 1058000
  | "fresno" => 1213000
  | "glenn" => 1100000
  | "humboldt" => 1093000
  | "imperial" => 1171000
  | "inyo" => 1050000
  | "kern" => 1248000
  | "kings" => 1070000
  | "lake" => 1115000
  | "lassen" => 1018000
  | "los angeles" => 1181000
  | "madera" => 1122000
  | "marin" => 1133000
  | "mariposa" => 1031000
  | "mendocino" => 1152000
  | "merced" => 1074000
  | "modoc" => 1000000
  | "mono" => 1113000
  | "monterey" => 1099000
  | "napa" => 1104000
  | "nevada" => 1052000
  | "orange" => 1064000
  | "placer" => 1068000
  | "plumas" => 1095000
  | "riverside" => 1173000
  | "sacramento" => 1155000
  | "san benito" => 1204000
  | "san bernardino" => 1127000
  | "san diego" => 1171000
  | "san francisco" => 1174000
  | "san joaquin" => 1122000
  | "san luis obispo" => 1090000
  | "san mateo" => 1123000
  | "santa barbara" => 1068000
  | "santa clara" => 1193000
  | "santa cruz" => 1097000
  | "shasta" => 1104000
  | "sierra" => 1000000
  | "siskiyou" => 1045000
  | "solano" => 1179000
  | "sonoma" => 1139000
  | "stanislaus" => 1117000
  | "sutter" => 1089000
  | "tehama" => 1055000
  | "trinity" => 1040000
  | "tulare" => 1100000
  | "tuolumne" => 1074000
  | "ventura" => 1116000
  | "yolo" => 1114000
  | "yuba" => 1097000
  | _ => 1000000

/-- California Disabled Veterans' Property Tax Exemption (Cal. Const. art. XIII § 4(a);
    Cal. Rev. & Tax. Code § 205.5; BOE LTA 2024/015 for 2025 and LTA 2025/014 for 2026).
    Returns the indexed exemption amount subtracted from assessed value. -/
def caDisabledVeteranExemption (year : Int) (lowIncomeClaim : Bool) (householdIncome : Int) : Int :=
  if year == 2025 then
    if lowIncomeClaim && householdIncome <= 78718 then 262950 else 175298
  else if year == 2026 then
    if lowIncomeClaim && householdIncome <= 81131 then 271009 else 180671
  else 0

/-- California Williamson Act open-space land interest component (parts per 10^8) under
    Cal. Rev. & Tax. Code § 423(b)(1): 3.00% for 2025 (BOE LTA 2024/034, Sept. 19, 2024)
    and 3.75% for 2026 (BOE LTA 2025/035, Sept. 30, 2025). -/
def caWilliamsonInterestE8 (year : Int) : Int :=
  if year == 2025 then 3000000
  else if year == 2026 then 3750000
  else 0

/-- Statewide 58-county California ad valorem property tax charge and local non-ad valorem
    Mello-Roos / parcel special taxes from household-level inputs (`usState == "CA"`),
    years 2025 and 2026.
    Covers:
    - Cal. Const. art. XIII A § 1(a)-(b) ad valorem 1% general levy + county voter-approved debt overrides
    - Cal. Const. art. XIII § 4(a); Cal. Rev. & Tax. Code § 205.5 Disabled Veterans' Exemption
      (BOE LTA 2024/015: 2025 basic $175,298 / low-income $262,950 at <=$78,718;
       BOE LTA 2025/014: 2026 basic $180,671 / low-income $271,009 at <=$81,131)
    - Cal. Const. art. XIII § 4(b); Cal. Rev. & Tax. Code § 214 Welfare Exemption (100% nonprofit exemption)
    - Cal. Rev. & Tax. Code § 423 Williamson Act open-space income capitalization valuation
      (BOE LTA 2024/034: 2025 interest 3.00%; BOE LTA 2025/035: 2026 interest 3.75%)
    - Cal. Gov. Code §§ 53311, 53340; Cal. Const. art. XIII A § 4 Mello-Roos CFD & local parcel taxes. -/
def caCountyPropCharges (g : CanonGlobal) : List Charge :=
  if !(g.year == 2025 || g.year == 2026) then []
  else
  let h := g.household.raw
  if TaxKernel.K.«usState».str h "" != "CA" then []
  else
  let assessed := pos (TaxKernel.K.«assessedValue».int h 0)
  let county := TaxKernel.K.«county».str h ""
  let overrideE8 := pos (TaxKernel.K.«caOverrideRateE8».int h 0)
  let isDv := TaxKernel.K.«disabledVeteran100».bool h
  let dvLowClaim := TaxKernel.K.«disabledVeteranLowIncome».bool h
  let isWelfare := TaxKernel.K.«nonprofitWelfareProperty».bool h
  let isWilliamson := TaxKernel.K.«williamsonAct».bool h
  let wNetInc := pos (TaxKernel.K.«williamsonNetIncome».int h 0)
  let hasSpecialRule := isDv || isWelfare || isWilliamson
  let rateE8 : Int :=
    if overrideE8 > 0 then 1000000 + overrideE8
    else if county != "" then Int.ofNat (caCountyRateE8 county)
    else 1000000
  let adValoremCharges : List Charge :=
    if !hasSpecialRule then
      if assessed <= 0 || (county == "" && overrideE8 <= 0) then []
      else
      let due := divR .down (assessed * rateE8) 100000000
      let statute :=
        "Cal. Const. art. XIII A § 1(a) (1% general levy) and § 1(b) (voter-approved bond and "
        ++ "special-district ad valorem overrides; Cal. BOE Table 14/15 Property Tax Allocations FY 2024-25)"
      [charge .propertyRecurrent "Property tax (California county ad valorem)" assessed
        (fun _ => assessed) (fun _ => due) (level := .local) (statute := statute)]
    else if isWelfare then
      if assessed <= 0 then []
      else
      let statute :=
        "Cal. Const. art. XIII § 4(b); Cal. Rev. & Tax. Code § 214 (100% Welfare Exemption for "
        ++ "qualifying nonprofit religious, hospital, scientific, or charitable property; BOE Pub. 149)"
      [charge .propertyRecurrent "Property tax (California county ad valorem)" assessed
        (fun _ => 0) (fun _ => 0) (level := .local) (statute := statute)]
    else
      let baseVal : Int :=
        if isWilliamson && wNetInc > 0 then
          let interestE8 := caWilliamsonInterestE8 g.year
          let riskE8 := pos (TaxKernel.K.«williamsonRiskBps».int h 0) * 10000
          let customCapBps := pos (TaxKernel.K.«williamsonCapRateBps».int h 0)
          let capRateE8 :=
            if customCapBps > 0 then customCapBps * 10000
            else interestE8 + riskE8 + rateE8
          let capVal := if capRateE8 > 0 then divR .down (wNetInc * 100000000) capRateE8 else assessed
          if assessed > 0 then min assessed capVal else capVal
        else assessed
      if baseVal <= 0 && assessed <= 0 then []
      else
      let dvIncome : Int :=
        let explicit := TaxKernel.K.«dvHouseholdIncome».int h (-1)
        if explicit >= 0 then explicit else g.household.gross
      let dvExemption : Int :=
        if isDv then caDisabledVeteranExemption g.year dvLowClaim dvIncome else 0
      let taxableVal := max 0 (baseVal - dvExemption)
      let due := divR .down (taxableVal * rateE8) 100000000
      let statute :=
        if isDv then
          "Cal. Const. art. XIII § 4(a); Cal. Rev. & Tax. Code § 205.5 (Disabled Veterans' Exemption: "
          ++ "BOE LTA 2024/015 for 2025 & LTA 2025/014 for 2026); Cal. Const. art. XIII A § 1"
        else
          "Cal. Rev. & Tax. Code § 423 (Williamson Act open-space income capitalization valuation: "
          ++ "BOE LTA 2024/034 for 2025 3.00% & LTA 2025/035 for 2026 3.75%); Cal. Const. art. XIII A § 1"
      let reportedBase := if assessed > 0 then assessed else baseVal
      [charge .propertyRecurrent "Property tax (California county ad valorem)" reportedBase
        (fun _ => taxableVal) (fun _ => due) (level := .local) (statute := statute)]
  let parcelTax := pos (TaxKernel.K.«parcelTax».int h 0)
  let melloRoosTax := pos (TaxKernel.K.«melloRoosTax».int h 0)
  let specialTotal := parcelTax + melloRoosTax
  let specialCharges : List Charge :=
    if specialTotal <= 0 then []
    else
    let statute :=
      "Cal. Gov. Code §§ 53311, 53340 (Mello-Roos Community Facilities Act of 1982); "
      ++ "Cal. Const. art. XIII A § 4 (local non-ad valorem special and parcel taxes)"
    [charge .propertyRecurrent "Property tax (California Mello-Roos / local parcel special tax)"
      specialTotal (fun _ => specialTotal) (fun _ => specialTotal)
      (level := .local) (statute := statute)]
  adValoremCharges ++ specialCharges

/-- Whether an LA County real-estate asset uses per-TRA ad valorem rates.
    2025 and other years require explicit `usLaAnnualAdValorem = true`.
    In 2026, per-TRA rates also apply automatically when `usLaAnnualAdValorem` is omitted
    and a Tax Rate Area (`usLaTaxRateArea` or `tra`) is supplied
    (Cal. Const. art. XIII A § 1(b); Cal. Rev. & Tax. Code § 93(a); FY 2026-27 LA County Secured Tax Roll). -/
def useLaTra (year : Int) (j : Lean.Json) : Bool :=
  if TaxKernel.K.«usLaAnnualAdValorem».bool j then true
  else if year == 2026 then
    match j.getObjVal? TaxKernel.K.«usLaAnnualAdValorem».name with
    | .ok (.bool _) => false
    | _ => TaxKernel.K.«usLaTaxRateArea».str j "" != "" || TaxKernel.K.«tra».str j "" != ""
  else false

/-- LA County ad valorem charges for CA-LA real estate assets (and 2026 `laProperty` household key).
    Statute: Cal. Const. art. XIII A § 1 (a) (1 % general levy) and § 1 (b)
    (voter-approved bonds; Cal. Rev. & Tax. Code § 93; per-TRA TYPE_2 net-assessed and
    TYPE_1 land-only rates from LA County Secured Tax Roll FY 2025-26 and FY 2026-27). -/
def laCharges (g : CanonGlobal) : List Charge :=
  let assetCharges : List Charge :=
    let js := match g.raw.getObjValD TaxKernel.K.«assets».name with | .arr a => a.toList | _ => []
  (g.assets.zip js).zipIdx.filterMap fun ((a, j), i) =>
    if !(a.kind == .realEstate && (UsGlobal.UsPlace.ofText a.region == UsGlobal.UsPlace.unstated || UsGlobal.UsPlace.ofText a.region == UsGlobal.UsPlace.«CA-LA»)) then none
    else if !useLaTra g.year j then none
    else
    let tra := let t := TaxKernel.K.«usLaTaxRateArea».str j ""; if t != "" then t else TaxKernel.K.«tra».str j ""
    let rate : Int := laTraRate g.year tra
    let landRate : Int := laTraLandRate g.year tra
    let assessed := pos a.assessed
    let landVal := let v := pos (TaxKernel.K.«usLaLandValue».int j 0); if v > 0 then v else pos (TaxKernel.K.«landValue».int j 0)
    let base := if assessed > 0 then assessed else if landRate > 0 then landVal else 0
    let due := divR .down (assessed * rate + landVal * landRate) 100000000
    let statute :=
      "Cal. Const. art. XIII A § 1 (a) (1 % general levy) and § 1 (b) (voter-approved debt;"
      ++ " Cal. Rev. & Tax. Code § 93; TYPE_2 net-assessed and TYPE_1 land-only rates from"
      ++ " LA County Secured Tax Roll FY 2025-26 & FY 2026-27)"
    some (charge .propertyRecurrent "Property tax (Los Angeles County)" a.value
      (fun _ => base)
      (fun _ => due)
      (event := s!"asset {i + 1}") (level := .local) (statute := statute))
  let hhTraCharges : List Charge :=
    if g.year != 2026 then []
    else
    let h := g.household.raw
    let st := TaxKernel.K.«usState».str h ""
    if st != "" && st != "CA" then []
    else
    match h.getObjVal? TaxKernel.K.«laProperty».name with
    | .ok obj =>
      let tra := let t := TaxKernel.K.«tra».str obj ""; if t != "" then t else TaxKernel.K.«usLaTaxRateArea».str obj ""
      let assessed := let v := pos (TaxKernel.K.«assessed».int obj 0); if v > 0 then v else pos (TaxKernel.K.«assessedValue».int obj 0)
      let landVal := let v := pos (TaxKernel.K.«landValue».int obj 0); if v > 0 then v else pos (TaxKernel.K.«usLaLandValue».int obj 0)
      let rate : Int := laTraRate 2026 tra
      let landRate : Int := laTraLandRate 2026 tra
      if tra == "" || (assessed <= 0 && (landVal <= 0 || landRate <= 0)) then []
      else
      let base := if assessed > 0 then assessed else landVal
      let due := divR .down (assessed * rate + landVal * landRate) 100000000
      let statute :=
        "Cal. Const. art. XIII A § 1 (a) (1 % general levy) and § 1 (b) (voter-approved debt;"
        ++ " Cal. Rev. & Tax. Code § 93(a); TYPE_2 net-assessed and TYPE_1 land-only rates from"
        ++ " LA County Secured Tax Roll FY 2026-27)"
      [charge .propertyRecurrent "Property tax (Los Angeles County)" base
        (fun _ => base) (fun _ => due) (level := .local) (statute := statute)]
    | _ => []
  assetCharges ++ hhTraCharges ++ caCountyPropCharges g

-- Guards: TRA "00013" 2026 rate 1185824/10^8, assessed 814324 → 9656
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard laTraRate2026 "00013" == 1185825  -- A15: official FY 2026-27 total for TRA 13 (was 1185824, billing-derived)
#guard divR .down (814324 * 1185824) 100000000 == 9656
#guard divR .down (37114 * 1185824) 100000000 == 440
#guard laTraRate2026 "ZZZNOTFOUND" == 1000000
#guard laTraRate 2025 "00013" == laTraRate2025 "00013"
#guard laTraRate 2026 "00013" == laTraRate2026 "00013"
#guard laTraRate 2027 "00013" == 1000000

-- Guards: CA 58-county ad valorem rates (BOE Table 14/15 FY 2024-25)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard caCountyRateE8 "Alameda" == 1220000
#guard caCountyRateE8 "Alameda County" == 1220000
#guard caCountyRateE8 "Los Angeles" == 1181000
#guard caCountyRateE8 "San Francisco" == 1174000
#guard caCountyRateE8 "Modoc" == 1000000
#guard caCountyRateE8 "Kern" == 1248000
#guard divR .down (1000000 * 1220000) 100000000 == 12200

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard divR .down (1000000 * laTraRate 2026 "00013") 100000000 == 11858
#guard divR .down (600000 * laTraLandRate 2026 "04657") 100000000 == 1464


-- Guards: CA Disabled Veterans' Exemption (R&TC § 205.5; BOE LTA 2024/015 & 2025/014)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard caDisabledVeteranExemption 2025 false 0 == 175298
#guard caDisabledVeteranExemption 2025 true 78718 == 262950
#guard caDisabledVeteranExemption 2025 true 78719 == 175298
#guard caDisabledVeteranExemption 2026 false 0 == 180671
#guard caDisabledVeteranExemption 2026 true 81131 == 271009
#guard caDisabledVeteranExemption 2026 true 81132 == 180671
#guard divR .down ((500000 - caDisabledVeteranExemption 2025 false 0) * 1000000) 100000000 == 3247
#guard divR .down ((500000 - caDisabledVeteranExemption 2026 false 0) * 1000000) 100000000 == 3193

-- Guards: CA Williamson Act interest component (R&TC § 423(b)(1); BOE LTA 2024/034 & 2025/035)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard caWilliamsonInterestE8 2025 == 3000000
#guard caWilliamsonInterestE8 2026 == 3750000
#guard divR .down (47500 * 100000000) (caWilliamsonInterestE8 2026 + 1000000) == 1000000

end UsGlobal.LaAdValorem
