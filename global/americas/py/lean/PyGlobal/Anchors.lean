import PyGlobal.Capital
import PyGlobal.Consumption
import PyGlobal.Corporate
import PyGlobal.RealProperty
import PyGlobal.Social

/-!
# PyGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dnit_decreto_8878-2023_isc_tabaco.pdf.txt (sha256 5466f930066fe7d1, offset 11186), in force: Decreto 8878/2023 art 8 (ISC tobacco 22%, in force 2026); beer 8%/9% and wine/spirits 11% from Decreto 3109/2019 Annex art 9 (law/dnit_decreto_3109-2019_isc.ocr.txt, "Cervezas y sidras sin alcohol ... 8%", "Cervezas y sidras con alcohol ... 9%", "... superior al 30% Vol. ... 11%"): "1. Cigarrillos perfumados o elaborados con tabaco rubio egipcio o turco, virginia y similares. 22% 2. Cigarrillos en general no comprendidos en el numeral anterior. 22% 3. Cigarros de cualquier clase. 22% 4. Tabaco negro o rubio, picado o en otra forma, excepto el tabaco en hojas. 22%". Reviewed.B. -/
theorem anchor_O5B_PyGlobal_Consumption_iscRules : PyGlobal.Consumption.iscRules.map (·.adValoremBp) = [22*100,22*100,8*100,9*100,11*100,11*100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dnit_decreto_3109-2019_isc.ocr.txt (sha256 82e2f983874810ff, offset 10679), in force: Decreto 3109/2019 Annex art 9 item 5 (5%, OCR text), in force 2026 (no later decree on beverages in DNIT decree list 2026-11-22): "5. Agua t6nica; jugos y néctares de fruta reducidos en caloria y los libres de azicar; gaseosas cero; gaseosas bajas en aztcar; bebidas energéticas sin azticar". Reviewed.B. -/
theorem anchor_O5B_PyGlobal_Consumption_energyDrink : PyGlobal.Consumption.energyDrink.rateBp = 5*100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dnit_decreto_3109-2019_isc.ocr.txt (sha256 82e2f983874810ff, offset 10679), in force: Decreto 3109/2019 Annex art 9 item 5: tonic water, zero/low-sugar sodas, sugar-free juices: 5%, in force 2026: "5. Agua t6nica; jugos y néctares de fruta reducidos en caloria y los libres de azicar; gaseosas cero; gaseosas bajas en aztcar; bebidas energéticas sin azticar; jugos y néctares de Jruta con 5%". Reviewed.B. -/
theorem anchor_O5B_PyGlobal_Consumption_namedBeverages : PyGlobal.Consumption.namedBeverages.map (·.rateBp) = [5*100,5*100,5*100,5*100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/csj_gaceta307_2026_decreto7229.pdf.txt (sha256 d29037d12a342fc9, offset 3607), in force: Decreto 7229/2026 art 1, in force from 14.11.2026: Type III diesel base Gs 1.888,89/l = 188889 cents; before that Decreto 3349/2020 Gs 3.777,78 (dieselBase3349Cents, anchored separately); 14.11/13.11 boundary pinned by #guards in Consumption.lean O5BPins: "Gas Oíl/Diésel Tipo IIl, será de Guaraníes mil ochocientos ochenta y ocho con ochenta y nueve céntimo ~ 1.888,89) por litro.". Reviewed.B. -/
theorem anchor_O5B_PyGlobal_Consumption_dieselBase7229Cents : PyGlobal.Consumption.dieselBase7229Cents = 188889 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/csj_gaceta34_2020_decreto3349.pdf.txt (sha256 5e2819373d38d540, offset 7779), in force: Decreto 3349/2020 art 2: marine diesel base tres mil setecientos setenta y siete con setenta y ocho (Gs 3.777,78) = 377778 cents, not changed by Decreto 7229/2026 (Type III only); rate Gasoil 18% from Decreto 3109/2019 fuels table (OCR "Gasoil. 18%"): "para la importacion del Diesel Tipo C /Tipo lll comprendida en Ia partida Arancelaria 2710.19.21.200 y del Diesel Marino sera de tres mil setecientos setenta y siete con setenta y ocho centimos de guaranies ((I; 3. 777, 78) por litro.". Reviewed.B. -/
theorem anchor_O5B_PyGlobal_Consumption_dieselBase3349Cents : PyGlobal.Consumption.dieselBase3349Cents = 377778 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dnit_decreto_3109-2019_isc.ocr.txt (sha256 82e2f983874810ff, offset 12389), in force: Decreto 3109/2019 Annex fuels table Gasoil 18%, in force 2026; bases from Decreto 3349/2020 and 7229/2026 (anchored on dieselBase3349Cents / dieselBase7229Cents): "Turbo fuel. (queroseno de aviacién) 0% Gasoil. 18%". Reviewed.B. -/
theorem anchor_O5B_PyGlobal_Consumption_gasoilRatePct : PyGlobal.Consumption.gasoilRatePct = 18 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dnit_ley125-1991_p20.ocr.txt (sha256 b0ca3f5b861e2518, offset 1417), in force: Ley 125/1991 art 61 (not amended by Ley 5513/2015), in force 2026: 1%; rural < 5 ha sole agricultural property 0.50%; the 49999/50000 m2 line pinned by #guards in RealProperty.lean: "La tasa impositiva del impuesto sera del 1% (uno por ciento). Para los inmuebles rurales, menores de 5 hectdreas la tasa impositiva sera del 0.50% (cero punto cincuenta por ciento), siempre que sea Unica propiedad destinada a la actividad agropecuaria.". Reviewed.B. -/
theorem anchor_O5B_PyGlobal_RealProperty_one : PyGlobal.RealProperty.one.rateDen = 100 ∧ PyGlobal.RealProperty.one.bands.map (·.rateNum) = [1] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/py_ley98_1992_mirror.md (sha256 06874e33cd4b42b1, offset 9648), in force: Ley 98/1992 art 17 b) employer 14% plus Ley 7446/2024 art 17 bis employer additional 2,5% (law/py_ley7446_2024_csj.txt, "El aporte adicional del empleador del 2,5% (dos coma cinco por ciento)"), in force 2026: 16.5% = 1650 bp: "b) La cuota mensual de los empleadores, será del 14% (catorce por ciento) calculado sobre los salarios de sus trabajadores.". Reviewed.B. -/
theorem anchor_O5B_PyGlobal_Social_ips : PyGlobal.Social.ips.sched = TaxKernel.Schedule.flat (14*100+25*10) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/py_ley6380_2019_dnit_portal_20261126.txt (sha256 c232bb8472c9d0c7, offset 62252), in force: Ley Nº 6380/2019 de modernización y simplificación del sistema tributario nacional, text on the DNIT portal (dnit.gov.py, fetched 26.11.2026; copied by A25 from exchange/law/PY + ARCHIVE_INDEX) art. 43 num. 2: IDU 15 % on dividends to non-residents (the dividend rule; other rules not compared): "Artículo 43. Tasas. La tasa IDU será del: 1. 8% (ocho por ciento) cuando el perceptor de los dividendos, utilidades o rendimientos sea una persona física, jurídica o entidad residente en el país. 2. 15% (quince por ciento) cuando el perceptor de los dividendos, utilidades o rendimientos sea una persona física, jurídica o entidad no residente en el país, incluidos los obtenidos por la casa matriz d". Reviewed. -/
theorem anchor_PyGlobal_Corporate_wht_a25 : (PyGlobal.Corporate.wht.rules.head?.map (·.rateBp)) = some (15 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/py_ley6380_2019_dnit_portal_20261126.txt (sha256 c232bb8472c9d0c7, offset 120761), in force: Ley Nº 6380/2019 de modernización y simplificación del sistema tributario nacional, text on the DNIT portal (dnit.gov.py, fetched 26.11.2026; copied by A25 from exchange/law/PY + ARCHIVE_INDEX) art. 90: IVA 5 % in a)-f), 10 % in all other cases: "Artículo 90. Tasas. La tasa del impuesto será: 5% (cinco por ciento) para el arrendamiento de inmuebles destinados a la vivienda de manera exclusiva, incluido el uso y el usufructo de tales bienes. b) 5% (cinco por ciento) para la enajenación de bienes inmuebles. c) 5% (cinco por ciento) para la enajenación e importación de los siguientes productos de la canasta familiar: arroz, fideos, aceite veg". Reviewed. -/
theorem anchor_PyGlobal_Consumption_vat_a25 : PyGlobal.Consumption.vat.standard = 10 * 100 ∧ PyGlobal.Consumption.vat.reduced = 5 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/py_ley6380_2019_dnit_portal_20261126.txt (sha256 c232bb8472c9d0c7, offset 78369), in force: Ley Nº 6380/2019 de modernización y simplificación del sistema tributario nacional, text on the DNIT portal (dnit.gov.py, fetched 26.11.2026; copied by A25 from exchange/law/PY + ARCHIVE_INDEX) art. 59 num. 1 (net gain the lesser of 30 % of the price and price less cost and selling costs) and art. 60 (8 %): a sale at 100 000 000 bought at 90 000 000 is taxed on 10 000 000; at cost 10 000 000 on 30 000 000: "Artículo 59. Determinación de la Renta Neta en las Rentas y Ganancias del Capital. Para la determinación de la Renta Neta en las rentas y ganancias del capital, se considerará lo siguiente: 1. En las ventas o enajenaciones de bienes inmuebles, muebles, de acciones o de cuotas de capital, cesión de derechos y similares, se presume de pleno derecho que la Renta Neta constituirá la que resulte menor ". Reviewed. -/
theorem anchor_PyGlobal_Capital_taxOf_a25 : PyGlobal.Capital.taxOf { kind := .realEstate, proceeds := 100000000, cost := 90000000, costs := 0 } = 10000000 * 8 / 100 ∧ PyGlobal.Capital.taxOf { kind := .realEstate, proceeds := 100000000, cost := 10000000, costs := 0 } = 30000000 * 8 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/py_ley6380_2019_dnit_portal_20261126.txt (sha256 c232bb8472c9d0c7, offset 71057), in force: 2026: "La renta y ganancia del capital derivadas de las ventas o enajenaciones de bienes muebles, siempre que la suma de éstas en el año no supere G. 20.000.000 (veinte millones de guaraníes).". Reviewed. -/
-- provenance: statute (Ley 6380/2019 art. 56 num. 3: exempt "ventas o enajenaciones de bienes muebles, siempre que la suma de éstas en el año no supere G. 20.000.000"; taxable charges movables only when the yearly total is > movableExemptLimit)
theorem anchor_PyGlobal_Capital_taxable_o5 : PyGlobal.Capital.movableExemptLimit = 20000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/py_ley6380_2019_dnit_portal_20261126.txt (sha256 c232bb8472c9d0c7, offset 78690), in force: 2026: "se presume de pleno derecho que la Renta Neta constituirá la que resulte menor entre: El 30% (treinta por ciento) del valor de venta; o b) La diferencia entre el precio de venta y el precio de compra del bien más los gastos de venta". Reviewed. -/
-- provenance: statute (Ley 6380/2019 art. 59 num. 1: net income is the lesser of "El 30% (treinta por ciento) del valor de venta" and price less purchase price and selling costs; gainOf uses presumedGainBp of 10000)
theorem anchor_PyGlobal_Capital_gainOf_o5 : PyGlobal.Capital.presumedGainBp = 3000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/py_ley6380_2019_dnit_portal_20261126.txt (sha256 c232bb8472c9d0c7, offset 80440), in force: 2026: "Artículo 60. Tasa. La tasa aplicable para las rentas y ganancias del capital será del 8% (ocho por ciento).". Reviewed. -/
-- provenance: statute (Ley 6380/2019 art. 57 num. 9 ("La incorporación gratuita al patrimonio") taxed at art. 60 "será del 8% (ocho por ciento)"; cashGiftCharges uses irpCapitalRateBp of 10000)
theorem anchor_PyGlobal_Capital_cashGiftCharges_o5 : PyGlobal.Capital.irpCapitalRateBp = 800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/py_ley6380_2019_dnit_portal_20261126.txt (sha256 c232bb8472c9d0c7, offset 80440), in force: 2026: "Artículo 60. Tasa. La tasa aplicable para las rentas y ganancias del capital será del 8% (ocho por ciento).". Reviewed. -/
-- provenance: statute (Ley 6380/2019 art. 59 num. 3 (gross royalties) taxed at art. 60 "será del 8% (ocho por ciento)"; royaltyF uses irpCapitalRateBp of 10000)
theorem anchor_PyGlobal_Capital_royaltyF_o5 : PyGlobal.Capital.irpCapitalRateBp = 800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/py_ley6380_2019_dnit_portal_20261126.txt (sha256 c232bb8472c9d0c7, offset 101245), in force: 2026: "Artículo 76. Tasa. La tasa del INR será del 15% (quince por ciento).". Reviewed. -/
-- provenance: statute (Ley 6380/2019 art. 76 "La tasa del INR será del 15% (quince por ciento)", on art. 75 num. 6 "El 100% (cien por ciento) sobre el monto de los importes brutos ... pagados a ... entidades vinculadas"; relatedWht sets rateBp to inrRelatedRateBp)
theorem anchor_PyGlobal_Corporate_relatedWht_o5 : PyGlobal.Corporate.inrRelatedRateBp = 1500 := by decide
