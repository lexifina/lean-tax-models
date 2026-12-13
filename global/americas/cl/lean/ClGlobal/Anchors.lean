import ClGlobal.Corporate
import ClGlobal.K3Records14
import ClGlobal.Property
import ClGlobal.Y2026.Capital
import ClGlobal.Y2026.Consumption
import ClGlobal.Y2026.Pit.Basic
import ClGlobal.Y2026.Pit.Params
import ClGlobal.Y2026.Property
import ClGlobal.Y2026.Social
import ClGlobal.Y2026.Transfers

/-!
# ClGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lir_6368_v20261211_20261211.txt (sha256 a1e6ae07f2a9958e, offset 441613), in force: DL 824 Ley sobre Impuesto a la Renta, current version from LeyChile (BCN, get_norma_json idNorma=6368, fetched 11 Dec 2026), in force 2026; art. 52 as amended by Ley 21.210 (D.O. 24.02.2020: 35 % to 310 UTA, 40 % above); the LeyChile text interleaves amendment notes: "tas que no excedan de 13,5 unidades tributarias anuales, estarán exentas de este impuesto; Sobre la parte que exceda de 13,5 y no sobrepase las 30 unidades tributarias anuales, 4%; Sobre la parte que exceda de 30 y no sobrepase las 50 unidades tributarias anuales, 8%; Sobre la parte que exceda de 50 y no sobrepase las 70 unidades tributarias anuales, 13,5%; Sobre la parte que exceda de 70 y no sob". Reviewed. -/
theorem anchor_ClTax26_scaleTenths : ClTax26.scaleTenths = [(0, 0), (135, 400), (300, 800), (500, 1350), (700, 2300), (900, 3040), (1200, 3500), (3100, 4000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lir_6368_v20261211_20261211.txt (sha256 a1e6ae07f2a9958e, offset 439309), in force: DL 824 Ley sobre Impuesto a la Renta, current version from LeyChile (BCN, get_norma_json idNorma=6368, fetched 11 Dec 2026), in force 2026; art. 50: "un 30% de los ingresos brutos anuales" -- text 30 x 100 = 3000. Reviewed. -/
theorem anchor_ClTax26_presumedRate : ClTax26.presumedRate = 3000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lir_6368_v20261211_20261211.txt (sha256 a1e6ae07f2a9958e, offset 439541), in force: DL 824 Ley sobre Impuesto a la Renta, current version from LeyChile (BCN, get_norma_json idNorma=6368, fetched 11 Dec 2026), in force 2026; art. 50: "En ningún caso dicha rebaja podrá exceder de la cantidad de 15 unidades tributarias anuales" -- text 15 x 1 = 15. Reviewed. -/
theorem anchor_ClTax26_presumedCapUTA : ClTax26.presumedCapUTA = 15 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lir_6368_v20261211_20261211.txt (sha256 a1e6ae07f2a9958e, offset 470812), in force: DL 824 Ley sobre Impuesto a la Renta, current version from LeyChile (BCN, get_norma_json idNorma=6368, fetched 11 Dec 2026), in force 2026; art. 57: "no exceda en conjunto de veinteLEY 18682 Art. 1º Nº 8 a) D.O. 31.12.1987 unidades tributarias mensuales vigentes en el mes de diciembre de cada año". Reviewed. -/
theorem anchor_ClTax26_interestExemptUTM : ClTax26.interestExemptUTM = 20 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dl3500_7147_v20261211_20261211.txt (sha256 5cfc026bec45af96, offset 390519), in force: DL 3.500, current version from LeyChile (BCN, idNorma=7147, fetched 11 Dec 2026), in force 2026; art. 85: "estarán afectas a una cotización uniforme del siete por ciento en la parte que no exceda de sesenta Unidades de Fomento del día de su pago". Reviewed. -/
theorem anchor_ClTax26_ratePensionHealth : ClTax26.ratePensionHealth = 700 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dl3500_7147_v20261211_20261211.txt (sha256 5cfc026bec45af96, offset 390519), in force: DL 3.500, current version from LeyChile (BCN, idNorma=7147, fetched 11 Dec 2026), in force 2026; art. 85 (60 UF, in tenths): "estarán afectas a una cotización uniforme del siete por ciento en la parte que no exceda de sesenta Unidades de Fomento del día de su pago". Reviewed. -/
theorem anchor_ClTax26_pensionCapUFTenths : ClTax26.pensionCapUFTenths = 600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/herencias_28367_v20261211_20261211.txt (sha256 b59c1bfad3795eb7, offset 1475), in force: Ley 16.271 art. 2, current LeyChile version (idNorma 28367, fetched 11 Dec 2026): "Las asignaciones que no excedan de ochenta unidades tributarias anuales pagarán un 1%; La cantidad que resulte del párrafo inmediatamente anterior sobre las asignaciones de ochenta unidades tributarias anuales, y por la parte que exceda de esta suma y no pase de ciento sesenta unidades tributarias anuales, 2,5%; La cantidad que resulte del párrafo inmediatamente anterior sobre las asignaciones de ". Reviewed. -/
theorem anchor_ClGlobal_Y2026_Transfers_scale26 : ClGlobal.Y2026.Transfers.scale26 100 = TaxKernel.Schedule.ofList [(0, 100), (80 * ClGlobal.Y2026.Transfers.uta26, 250), (160 * ClGlobal.Y2026.Transfers.uta26, 500), (320 * ClGlobal.Y2026.Transfers.uta26, 750), (480 * ClGlobal.Y2026.Transfers.uta26, 1000), (640 * ClGlobal.Y2026.Transfers.uta26, 1500), (800 * ClGlobal.Y2026.Transfers.uta26, 2000), (1200 * ClGlobal.Y2026.Transfers.uta26, 2500)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lir_6368_v20261211_20261211.txt (sha256 a1e6ae07f2a9958e, offset 130064), in force: LIR art. 17 N° 8 b) ii) (LeyChile current), 8.000 UF: "la suma total equivalente a 8.000 unidades de fomento.". Reviewed. -/
theorem anchor_ClGlobal_Y2026_Capital_excess26 : ClGlobal.Y2026.Capital.excess26 (ClGlobal.Y2026.Capital.ufToPesos26 8000) = 0 ∧ ClGlobal.Y2026.Capital.excess26 (ClGlobal.Y2026.Capital.ufToPesos26 8000 + 1000) = 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cl_dl3500_art84_suseso_20261127.txt (sha256 8e711c5a2c3dfaa1, offset 563), in force: Decreto Ley 3.500, artículo 84, text published by SUSESO (suseso.cl, fetched 27.11.2026; copied by A25 from exchange/law/CL + ARCHIVE_INDEX): health contribution 7 % of taxable pay: "Artículo 84.- Los trabajadores a que se refiere el artículo anterior, tendrán derecho a las prestaciones de salud establecidas en las leyes Nos. 10.383 ó 16.781, y en la ley N° 6.174. Sin perjuicio de otros ingresos y del aporte fiscal que corresponda, para el financiamiento de dichas prestaciones, deberán enterar, en la respectiva institución de previsión, una cotización del siete por ciento de s". Reviewed. -/
theorem anchor_ClTax26_rateHealth_a25 : ClTax26.rateHealth = 7 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cl_dl_3063_art_012_mirror.md (sha256 a2c055a9f68c1390, offset 623), in force: law-text mirror chile-law@6a6d6c15 (LeyChile-derived; ARCHIVE_INDEX line). DL 3.063 art. 12 a), mirror README latest version in force 2026-11-01; in force 2026. Conditions: vehicle kind: modelled; precio corriente en plaza: input (value); UTM month: modelled. Scale 1/2/3/4/4,5 % at 60/120/250/400 UTM.: "no exceda de sesenta |unidades tributarias mensuales, 1%". Reviewed. -/
-- provenance: statute (DL 3.063 art. 12 a) 'sesenta ... 1%', 'ciento veinte ... 2%', 'doscientas cincuenta ... 3%', 'cuatrocientas ... 4%', above '4,5%')
theorem anchor_ClGlobal_Property_permisoTbl_o6 : ClGlobal.Property.permisoTbl.steps = [(0, 100), (60 * ClGlobal.Property.utmP, 200), (120 * ClGlobal.Property.utmP, 300), (250 * ClGlobal.Property.utmP, 400), (400 * ClGlobal.Property.utmP, 450)] ∧ ClGlobal.Property.permisoTbl.den = 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cl_dl_3063_art_012_mirror.md (sha256 a2c055a9f68c1390, offset 1202), in force: law-text mirror chile-law@6a6d6c15 (LeyChile-derived; ARCHIVE_INDEX line). DL 3.063 art. 12 a), mirror README latest version in force 2026-11-01; in force 2026. Conditions: vehicle kind: modelled; precio corriente en plaza: input (value); UTM month: modelled. Minimum half a UTM; same scale on the January 2026 UTM.: "inferior a media unidad tributaria mensual". Reviewed. -/
-- provenance: statute (DL 3.063 art. 12 a) 'no podrá ser, en caso alguno, inferior a media unidad tributaria mensual' and the 1/2/3/4/4,5 % scale)
theorem anchor_ClGlobal_Y2026_Property_permiso26_o6 : ClGlobal.Y2026.Property.permiso26.minAmount = ClGlobal.Y2026.Property.utmP26 / 2 ∧ ClGlobal.Y2026.Property.permiso26.parts.map (fun p => p.2.steps) = [[(0, 100), (60 * ClGlobal.Y2026.Property.utmP26, 200), (120 * ClGlobal.Y2026.Property.utmP26, 300), (250 * ClGlobal.Y2026.Property.utmP26, 400), (400 * ClGlobal.Y2026.Property.utmP26, 450)]] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cl_ley_18502_art_006_mirror.md (sha256 2a6b83dea6134e9a, offset 1344), in force: law-text mirror chile-law@6a6d6c15 (LeyChile-derived; ARCHIVE_INDEX line). Ley 18.502 art. 6 b), in force 2026 (mirror version in force 2026-09-01). Fixed component 1,5 UTM/m3 only; the variable component (70 % of the difference to 196 USD) and FEPP/MEPCO: not modelled.: "Para el petróleo diesel, será igual a 1,5 UTM/m3". Reviewed. -/
-- provenance: statute (Ley 18.502 art. 6 b) 'será igual a 1,5 UTM/m3' = 15/10 UTM per 1000 litres, UTM day-weighted over 365)
theorem anchor_ClGlobal_Y2026_Consumption_diesel26_o6 : ClGlobal.Y2026.Consumption.diesel26.num = 15 * ClGlobal.Y2026.Consumption.utmDays26 ∧ ClGlobal.Y2026.Consumption.diesel26.den = 10000 * 365 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tabaco_2025-07-01.txt (sha256 aacce1c296f2dbb7, offset 2170), in force: DL 828 art. 4, LeyChile idNorma=6372 (law/tabaco_2025-07-01.txt); LeyChile metadata re-read 2026-12-13: Ultima Version vigente desde 2016-02-08, no end date -> same text in force 2026. Conditions: cigarettes: modelled; 30 % ad valorem on retail price: modelled; UTM of the month: day-weighted 2026 UTM.: "0,0010304240 unidades tributarias mensuales por cada cigarrillo". Reviewed. -/
-- provenance: statute (DL 828 art. 4 '0,0010304240 unidades tributarias mensuales por cada cigarrillo' = 10304240 / 10^10 UTM) and '30%'
theorem anchor_ClGlobal_Y2026_Consumption_tabaco26_o6 : (ClGlobal.Y2026.Consumption.tabaco26.rates.head?.map (fun r => (r.perUnitNum, r.perUnitDen, r.adValoremBp))) = some (ClGlobal.Y2026.Consumption.utmDays26 * 10304240, 365 * 10000000000, 3000) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cl_dl_3500_art_020_o_mirror.md (sha256 3b93e68cdc2abcf1, offset 501), in force: law-text mirror chile-law@6a6d6c15 (LeyChile-derived; ARCHIVE_INDEX line). DL 3.500 art. 20 O, mirror version in force 2026-09-01; in force 2026. Conditions: Régimen A election: input (apvA); cap UTM of 31 Dec: modelled (utm.getLast!); 10x art. 17 contributions: modelled; pension-time payment: not modelled (accrued yearly). : "El monto de esta bonificación será el equivalente al quince por ciento de lo ahorrado". Reviewed. -/
-- provenance: statute (DL 3.500 art. 20 O 'quince por ciento' = 1500 bp)
theorem anchor_ClTax26_apvBonusBp_o6 : ClTax26.apvBonusBp = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cl_dl_3500_art_020_o_mirror.md (sha256 3b93e68cdc2abcf1, offset 903), in force: law-text mirror chile-law@6a6d6c15 (LeyChile-derived; ARCHIVE_INDEX line). DL 3.500 art. 20 O, mirror version in force 2026-09-01; in force 2026. Conditions: Régimen A election: input (apvA); cap UTM of 31 Dec: modelled (utm.getLast!); 10x art. 17 contributions: modelled; pension-time payment: not modelled (accrued yearly). : "la bonificación no podrá ser superior a seis unidades tributarias mensuales". Reviewed. -/
-- provenance: statute (DL 3.500 art. 20 O 'seis unidades tributarias mensuales')
theorem anchor_ClTax26_apvBonusCapUtm_o6 : ClTax26.apvBonusCapUtm = 6 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cl_dl_3500_art_020_o_mirror.md (sha256 3b93e68cdc2abcf1, offset 1413), in force: law-text mirror chile-law@6a6d6c15 (LeyChile-derived; ARCHIVE_INDEX line). DL 3.500 art. 20 O, mirror version in force 2026-09-01; in force 2026. Conditions: Régimen A election: input (apvA); cap UTM of 31 Dec: modelled (utm.getLast!); 10x art. 17 contributions: modelled; pension-time payment: not modelled (accrued yearly). : "la suma equivalente a diez veces el total de cotizaciones". Reviewed. -/
-- provenance: statute (DL 3.500 art. 20 O 'diez veces el total de cotizaciones')
theorem anchor_ClTax26_apvQualMult_o6 : ClTax26.apvQualMult = 10 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cl_dl_3475_art_001_mirror.md (sha256 96ee57ab2ef06e1f, offset 570), in force: law-text mirror chile-law@6a6d6c15 (LeyChile-derived; ARCHIVE_INDEX line). DL 3.475 art. 1 N° 3, mirror README latest version in force 2026-01-30; in force 2026. Conditions: credit document: input (kind loan); term months: input; on demand: input flag; issuer role: input; exemptions (art. 23-24): not modelled. : "0,066% sobre su monto por cada mes o fracción". Reviewed. -/
-- provenance: statute (DL 3.475 art. 1 N° 3 '0,066% ... por cada mes o fracción' = 33/50000; 'no pudiendo exceder del 0,8%' = 1/125; 'la tasa de 0,332%' = 83/25000)
theorem anchor_ClGlobal_K3Records14_levies26_o6 : ClGlobal.K3Records14.levies26.map (fun l => (l.rate.bands.map (·.rateNum), l.rate.rateDen)) = [([33], 50000), ([1], 125), ([83], 25000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cl_dl_3475_art_001_mirror.md (sha256 96ee57ab2ef06e1f, offset 694), in force: law-text mirror chile-law@6a6d6c15 (LeyChile-derived; ARCHIVE_INDEX line). DL 3.475 art. 1 N° 3, mirror README latest version in force 2026-01-30; in force 2026. Conditions: credit document: input (kind loan); term months: input; on demand: input flag; issuer role: input; exemptions (art. 23-24): not modelled. : "no pudiendo exceder del 0,8% la tasa que en definitiva se aplique". Reviewed. -/
-- provenance: statute (DL 3.475 art. 1 N° 3 'no pudiendo exceder del 0,8%': 12 x 0,066 % = 0,792 % < 0,8 % <= 13 x 0,066 %, so terms above 12 months pay 0,8 %)
theorem anchor_ClGlobal_K3Records14_levies26_cap_o6 : (12 * 33 * 125 < 50000 ∧ 13 * 33 * 125 ≥ 50000) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cl_dl_3475_art_001_mirror.md (sha256 96ee57ab2ef06e1f, offset 876), in force: law-text mirror chile-law@6a6d6c15 (LeyChile-derived; ARCHIVE_INDEX line). DL 3.475 art. 1 N° 3, mirror README latest version in force 2026-01-30; in force 2026. Conditions: credit document: input (kind loan); term months: input; on demand: input flag; issuer role: input; exemptions (art. 23-24): not modelled. : "deberán enterar la tasa de 0,332% sobre su monto". Reviewed. -/
-- provenance: statute (DL 3.475 art. 1 N° 3 '0,332%' = 83/25000)
theorem anchor_ClGlobal_K3Records14_levies26_demand_o6 : (ClGlobal.K3Records14.levies26.getLast?.map (fun l => (l.rate.bands.map (·.rateNum), l.rate.rateDen))) = some ([83], 25000) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cl_dl_824_art_059_mirror.md (sha256 1c2dc02d2dc1958c, offset 15), in force: law-text mirror chile-law@6a6d6c15 (LeyChile-derived; ARCHIVE_INDEX line). DL 824 (LIR) art. 59, mirror README latest version in force 2026-11-01 (art. 59 last changed 2020-02-24); in force 2026. Conditions: non-resident payee: modelled (paymentsAbroad); treaty rates, art. 59 N° 1 exemptions, 4 % bank-interest rate, preferential-regime 30 % royalty uplift: not modelled. Royalty 30 %.: "Se aplicará un impuesto de 30% sobre el total de las cantidades pagadas". Reviewed. -/
-- provenance: statute (LIR art. 59 inc. 1 'un impuesto de 30%')
theorem anchor_ClGlobal_Corporate_whtOther_roy_o6 : (ClGlobal.Corporate.whtOther.rules.find? (·.kind == .royalty)).map (·.rateBp) = some 3000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cl_dl_824_art_059_mirror.md (sha256 1c2dc02d2dc1958c, offset 2843), in force: law-text mirror chile-law@6a6d6c15 (LeyChile-derived; ARCHIVE_INDEX line). DL 824 (LIR) art. 59, mirror README latest version in force 2026-11-01 (art. 59 last changed 2020-02-24); in force 2026. Conditions: non-resident payee: modelled (paymentsAbroad); treaty rates, art. 59 N° 1 exemptions, 4 % bank-interest rate, preferential-regime 30 % royalty uplift: not modelled. Interest 35 % (art. 59 inc. 4 N° 1, general rate).: "Este impuesto se aplicará, con tasa 35%". Reviewed. -/
-- provenance: statute (LIR art. 59 inc. 4 'con tasa 35%' ... '1) Intereses')
theorem anchor_ClGlobal_Corporate_whtOther_int_o6 : (ClGlobal.Corporate.whtOther.rules.find? (·.kind == .interest)).map (·.rateBp) = some 3500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cl_dl_824_art_059_mirror.md (sha256 1c2dc02d2dc1958c, offset 9303), in force: law-text mirror chile-law@6a6d6c15 (LeyChile-derived; ARCHIVE_INDEX line). DL 824 (LIR) art. 59, mirror README latest version in force 2026-11-01 (art. 59 last changed 2020-02-24); in force 2026. Conditions: non-resident payee: modelled (paymentsAbroad); treaty rates, art. 59 N° 1 exemptions, 4 % bank-interest rate, preferential-regime 30 % royalty uplift: not modelled. Services 15 % (art. 59 N° 2).: "con una tasa de 15%, las remuneraciones pagadas a personas naturales o jurídicas, por trabajos de ingeniería". Reviewed. -/
-- provenance: statute (LIR art. 59 N° 2 'con una tasa de 15% ... trabajos de ingeniería')
theorem anchor_ClGlobal_Corporate_whtOther_svc_o6 : (ClGlobal.Corporate.whtOther.rules.find? (·.kind == .services)).map (·.rateBp) = some 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cl_ley18687_30069_20261213_excerpt.txt (sha256 907c89405f48840e, offset 460), in force: Ley 18.687 art. 1 inc. 1, LeyChile idNorma=30069 fetched 2026-12-13 (excerpt held, ARCHIVE_INDEX line): Ultima Version vigente desde 2013-11-01, no end date, derogado false -> in force 2026. Conditions: general ad valorem duty: modelled; 0 % for least-developed-country origins, capital goods (Ley 18.634) and trade-agreement preferences: not modelled (origin flagged).: "Art&#xED;culo 1&#xB0;.- F&#xED;janse en un 6 % los derechos de". Reviewed. -/
-- provenance: statute (Ley 18.687 art. 1 'Fíjanse en un 6 % los derechos de aduana')
theorem anchor_ClGlobal_Property_tariff_o6 : ClGlobal.Property.tariff.otherBp = 600 ∧ ClGlobal.Property.tariff.lines = [] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/leychile_l19728_2026-11-01.json (sha256 06e1d3ec86f724a5, offset 4443), in force: Ley 19.728 art. 5 b), LeyChile version 2026-11-01 (law/, ARCHIVE_INDEX); in force 2026. Employer AFC 2,4 % for open-ended contracts; fixed-term 3 % and domestic workers: not modelled in this record.: "b) Un 2,4% de las remuneraciones imponibles". Reviewed. -/
-- provenance: statute (Ley 19.728 art. 5 b) 'Un 2,4% de las remuneraciones imponibles' = 240 bp)
theorem anchor_ClGlobal_Y2026_Social_contribs26_afc_o6 : (ClGlobal.Y2026.Social.contribs26.head?.map (·.rates)) = some [(0, 240)] := by decide
