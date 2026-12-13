import LtGlobal.CxeConcepts
import LtGlobal.Social
import LtGlobal.Wealth
import LtGlobal.Y2026.Capital
import LtGlobal.Y2026.Consumption
import LtGlobal.Y2026.Corporate
import LtGlobal.Y2026.Model

/-!
# LtGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pmi_eseimas_2026_20261211.txt (sha256 8f377ab2e50b2f81, offset 44443), in force: 2026 (Pelno mokesčio įstatymas IX-675, e-seimas consolidated edition 19.5.2026-31.12.2026): "4 dalies 3 ir 5 punktuose, apmokestinamos be atskaitymų taikant 10 procentų mokesčio tarifą". Reviewed. -/
-- provenance: statute (PMĮ 5 str. 1 d. 2)-3): "pajamos iš paskirstytojo pelno apmokestinamos taikant 17 procentų"; 4 d. 3 and 5 items "taikant 10 procentų mokesčio tarifą"; in force 2026)
theorem anchor_LtGlobal_Y2026_Corporate_p6wht26_o5 : LtGlobal.Y2026.Corporate.p6wht26.rules.map (·.rateBp) = [1700, 1000, 1000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pmi_eseimas_2026_20261211.txt (sha256 8f377ab2e50b2f81, offset 141236), in force: 2026 (Pelno mokesčio įstatymas IX-675, e-seimas consolidated edition 19.5.2026-31.12.2026): "ne trumpiau kaip 12 mėnesių be pertraukų, įskaitant dividendų paskirstymo momentą, valdo ne mažiau kaip 10 procentų balsus suteikiančių akcijų (dalių, pajų), pelno mokesčiu neapmokestinami". Reviewed. -/
-- provenance: statute (PMĮ 33 str. 2 d. "ne trumpiau kaip 12 mėnesių ... ne mažiau kaip 10 procentų ... neapmokestinami"; 12 str. 15 p. "ne trumpiau kaip 2 metus ... daugiau kaip 10 procentų"; 17¹ str. 1 d. "tris kartus atskaitomos"; 28 str. 2 d. "du kartus ... ne didesnes kaip 40 procentų"; in force 2026)
theorem anchor_LtGlobal_CxeConcepts_params26_o5 : (LtGlobal.CxeConcepts.params26.div).map (·.tiers) = some [(1000, -1, 365, 10000)] ∧ (LtGlobal.CxeConcepts.params26.gain).map (·.tiers) = some [(1001, -1, 730, 10000)] ∧ (LtGlobal.CxeConcepts.params26.rd).map (·.extra) = some [(-1, 20000)] ∧ (LtGlobal.CxeConcepts.params26.don).map (·.capProfitBp) = some 4000 ∧ (LtGlobal.CxeConcepts.params26.don).map (·.extraBp) = some 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gpmi_eseimas_20260611_20261211.txt (sha256 ecd5f92830ac56e8, offset 28544), in force: GPMĮ (IX-1007) art. 6 (1)-(2), e-seimas consolidated edition 2026-06-11 to 2026-12-31 (as amended by XV-343 from 1.1.2026): 15 % to 12 VDU, then 20 / 25 / 32 % at 36 / 60 VDU; the 2026 VDU (2 312,15 EUR, Government resolution) is the model's and is not anchored here: "6 straipsnis. Pajamų mokesčio tarifai 1. Jeigu šiame straipsnyje nenustatyta kitaip, gyventojo pajamos apmokestinamos taip: 1) metinė pajamų dalis, neviršijanti 36 vidutinių šalies darbo užmokesčių (toliau – VDU) dydžio sumos, taikomos apdraustųjų asmenų einamųjų metų valstybinio socialinio draudimo įmokų bazei skaičiuoti, apmokestinama taikant 20 procentų pajamų mokesčio tarifą; 2) metinė pajamų ". Reviewed. -/
theorem anchor_LtGlobal_Y2026_Capital_sched26 : LtGlobal.Y2026.Capital.sched26 = TaxKernel.Schedule.ofList [(0, 1500), (12 * 231215, 2000), (36 * 231215, 2500), (60 * 231215, 3200)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pmi_eseimas_2026_20261211.txt (sha256 8f377ab2e50b2f81, offset 44049), in force: Pelno mokesčio įstatymas (IX-675), e-seimas consolidated edition 19.5.2026-31.12.2026 art. 5 (1) 1): 17 %: "5 straipsnis. Mokesčio tarifai 1. Taikomi šie pelno mokesčio tarifai: 1) Lietuvos vieneto, nuolatinių buveinių apmokestinamasis pelnas apmokestinamas taikant 17 procentų mokesčio tarifą, jeigu šis Įstatymas nenustato ko kita;". Reviewed. -/
theorem anchor_LtGlobal_Y2026_Corporate_cit : LtGlobal.Y2026.Corporate.cit.sched = TaxKernel.Schedule.flat 1700 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pmi_eseimas_2026_20261211.txt (sha256 8f377ab2e50b2f81, offset 46040), in force: Pelno mokesčio įstatymas (IX-675), e-seimas consolidated edition 19.5.2026-31.12.2026 art. 5 (2): 7 % for units with revenue up to 300 000 EUR (0 % in the first two periods for natural-person-owned units, not modelled): "2. Vienetų, kuriuose mokestinio laikotarpio pajamos neviršija 300 000 eurų, pirmojo ir antrojo mokestinių laikotarpių apmokestinamasis pelnas apmokestinamas taikant 0 procentų mokesčio tarifą, kitų mokestinių laikotarpių apmokestinamasis pelnas – taikant 7 procentų mokesčio tarifą". Reviewed. -/
theorem anchor_LtGlobal_Y2026_Corporate_smallCit : LtGlobal.Y2026.Corporate.smallCit.sched = TaxKernel.Schedule.flat 700 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_pvm_art019_2026.md (sha256 4e25db2968bb002f, offset 409), in force: PVMĮ IX-751, edition in force 2026-01-01..2026-06-30, law mirror lithuania-law commit 76231ae0 (TAR consolidated texts), art. 19(3): 12 % accommodation and regular-route passenger transport; art. 19(4): 5 % medicines, newspapers, printed and electronic books; art. 2(32): standard 21 %; art. 71(2)(1): registration threshold 45 000 eurų. Conditions: good class: modelled via classOf; regular-route condition: input sub (evCharging/rideSharing -> standard), otherwise assumed; taxable person registration: input facts.: "Lengvatinis 12 procentų PVM tarifas taikomas: 1) turizmo veiklą reglamentuojančių teisės aktų nustatyta tvarka teikiamoms apgyvendinimo paslaugoms; 2)". Reviewed.B. -/
-- provenance: statute (PVMĮ 2 str. 32 d. « 21 procento », 19 str. 3 d. « Lengvatinis 12 procentų », 4 d. « Lengvatinis 5 procentų », 71 str. 2 d. « 45 000 eurų »; 2026 edition)
theorem anchor_LtGlobal_Y2026_Consumption_vat_o5b : LtGlobal.Y2026.Consumption.vat.standard = 2100 ∧ LtGlobal.Y2026.Consumption.vat.reduced = 1200 ∧ LtGlobal.Y2026.Consumption.vat.superReduced = 500 ∧ LtGlobal.Y2026.Consumption.vat.threshold = 45000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_akc_art030_2026.md (sha256 371bd3d10099300c, offset 379), in force: Akcizų įstatymas IX-569, edition in force 2026-01-01..2026-12-31, law mirror lithuania-law commit 76231ae0 (TAR consolidated texts), art. 30: cigarettes 100,5 euro per 1 000 + 25 procentai, minimum 162,4 euro; art. 23 beer 12,74 euro per hl and % vol; art. 24 still wine 296 eurai per hl; art. 26 ethyl alcohol 3 130 eurų per hl pure alcohol; art. 35 petrol 466 + annex 3 CO2 96 = 562 per 1 000 l; art. 37(1) gas oil 500 + 53,6 = 553,6; art. 37(2) marked heating gas oil 60 + 53,6 = 113,6 (all saved in law/mirror_akc_*). Conditions: product class: modelled; reliefs and exempt uses: not modelled.: "specifinis elementas – 100,5 euro; 2) vertybinis elementas – 25 procentai. 3. Šio straipsnio 1 dalyje cigaretėms nustatytas kombinuotasis akcizų tarif". Reviewed.B. -/
-- provenance: statute (Akcizų įstatymas 2026: 30 str. « 100,5 euro », « 25 procentai », « 162,4 euro »; 23 str. « 12,74 euro »; 24 str. « 296 eurai »; 26 str. « 3 130 eurų »; 35 str. « 466 eurų » + 3 priedas benzinas 96 = 562; 37 str. « 500 eurų » + 53,6 = 553,6; 37 str. 2 d. « 60 eurų » + 53,6 = 113,6; per unit: 100.5/1000 = 201/2000, 162.4/1000 = 203/1250, 296/100 = 74/25, 3130/100 = 313/10, 553.6/1000 = 692/1250, 113.6/1000 = 71/625)
theorem anchor_LtGlobal_Y2026_Consumption_excise_o5b : LtGlobal.Y2026.Consumption.excise.rates.map (fun r => (r.perUnitNum, r.perUnitDen, r.adValoremBp, r.minNum, r.minDen)) = [(201, 2000, 2500, 203, 1250), (1274, 100, 0, 0, 1), (74, 25, 0, 0, 1), (313, 10, 0, 0, 1), (562, 1000, 0, 0, 1), (692, 1250, 0, 0, 1), (71, 625, 0, 0, 1)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_ntm_art006_2026.md (sha256 a27793a8257deb5e, offset 3469), in force: Nekilnojamojo turto mokesčio įstatymas X-233, edition in force 2026-01-01..2026-04-30 (XV-344; the 2026-05-01 edition XV-345 keeps art. 6(6)), law mirror lithuania-law commit 76231ae0 (TAR consolidated texts), art. 6(6): natural persons' other dwellings, garden houses, garages on total taxable value: 0 % to 50 000, 0,2 % to 200 000, 0,4 % to 400 000, 0,6 % to 600 000, 0,8 % to 1 000 000, 1 % above. Conditions: property kind: modelled (realEstate assets of the line); art. 7 reliefs and municipal reductions: not modelled.: "neviršijančiai 50 000 eurų, taikomas 0 procentų mokesčio tarifas; 2) viršijančiai 50 000 eurų, tačiau neviršijančiai 200 000 eurų, taikomas 0,2 procento mokesčio tarifas; 3) viršijančiai 200 000 eurų,". Reviewed.B. -/
-- provenance: statute (NTMĮ 6 str. 6 d.: 300 000 -> 0.2 % x 150 000 = 300 + 0.4 % x 100 000 = 400, total 700; 1 234 567 -> 300 + 800 + 1 200 + 3 200 + 1 % x 234 567 = 2 345.67 -> 7 845 (down))
theorem anchor_LtGlobal_Y2026_ltNtmOther_o5b : LtGlobal.Y2026.ltNtmOther 300000 = 700 ∧ LtGlobal.Y2026.ltNtmOther 1234567 = 7845 ∧ LtGlobal.Y2026.ltNtmOther 50000 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/vmi_pakeitimai_2026.txt (sha256 389555f1bdd47c28, offset 20071), in force: VMI 'Mokesčių įstatymo pakeitimai nuo 2026-01-01' (official tax-authority PDF, an archived copy held in global/y2026/research/src/lt, sha256 849b4f9f...), slide 22: MMA in force 1 January 2026 = 1 153 eurai, x 12 = 13 836 eurai. The MMA itself is set by Government resolution (not held). Condition: year 2026: modelled.: "1 153 eurai x 12 = 13 836 eurai); 2) kai". Reviewed.B. -/
-- provenance: official-example (VMI 2026 changes slide 22 « 1 153 eurai x 12 = 13 836 eurai »)
theorem anchor_LtGlobal_Social_mma2026_o5b : LtGlobal.Social.mma2026 = 13836 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mirror_ptm_art006.md (sha256 33742666fbee4432, offset 184), in force: Paveldimo turto mokesčio įstatymas IX-1239 (latest edition 2015-01-01, XII-1132; no later amendment in the mirror README), in force 2026, law mirror lithuania-law commit 76231ae0 (TAR consolidated texts), art. 6: 5 % where the taxable value is not more than 150 000 eurų, 10 % where it exceeds (whole value); art. 7(1)(1)-(3): spouse, children, parents, guardians, grandparents, grandchildren, siblings exempt; value not exceeding 3 000 eurų exempt. Conditions: relation: modelled (guardians/wards not distinguishable: not modelled); municipal deferral/reduction art. 7(2)-(3): not modelled.: "ne didesnė kaip 150 000 eurų – 5 procentai; 2) jeigu paveldimo turto apmokestinamoji vertė viršija 150 000 eurų – 10 pro". Reviewed.B. -/
-- provenance: statute (PTMĮ 6 str. « ne didesnė kaip 150 000 eurų – 5 procentai », « viršija 150 000 eurų – 10 procentų »; 7 str. 1 d. 3 p. « neviršijanti 3 000 eurų »)
theorem anchor_LtGlobal_Wealth_p6pav_o5b : LtGlobal.Wealth.p6pav.classes.map (·.slab) = [[(3000, 0), (150000, 500)]] ∧ LtGlobal.Wealth.p6pav.classes.map (·.slabTop) = [1000] := by decide
