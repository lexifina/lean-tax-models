import LtGlobal.Y2026.Capital
import LtGlobal.Y2026.Corporate

/-!
# LtGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/gpmi_eseimas_20260611_20261211.txt (sha256 ecd5f92830ac56e8, offset 28544), in force: GPMĮ (IX-1007) art. 6 (1)-(2), e-seimas consolidated edition 2026-06-11 to 2026-12-31 (as amended by XV-343 from 1.1.2026): 15 % to 12 VDU, then 20 / 25 / 32 % at 36 / 60 VDU; the 2026 VDU (2 312,15 EUR, Government resolution) is the model's and is not anchored here: "6 straipsnis. Pajamų mokesčio tarifai 1. Jeigu šiame straipsnyje nenustatyta kitaip, gyventojo pajamos apmokestinamos taip: 1) metinė pajamų dalis, neviršijanti 36 vidutinių šalies darbo užmokesčių (toliau – VDU) dydžio sumos, taikomos apdraustųjų asmenų einamųjų metų valstybinio socialinio draudimo įmokų bazei skaičiuoti, apmokestinama taikant 20 procentų pajamų mokesčio tarifą; 2) metinė pajamų ". Reviewed. -/
theorem anchor_LtGlobal_Y2026_Capital_sched26 : LtGlobal.Y2026.Capital.sched26 = TaxKernel.Schedule.ofList [(0, 1500), (12 * 231215, 2000), (36 * 231215, 2500), (60 * 231215, 3200)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pmi_eseimas_2026_20261211.txt (sha256 8f377ab2e50b2f81, offset 44049), in force: Pelno mokesčio įstatymas (IX-675), e-seimas consolidated edition 19.5.2026-31.12.2026 art. 5 (1) 1): 17 %: "5 straipsnis. Mokesčio tarifai 1. Taikomi šie pelno mokesčio tarifai: 1) Lietuvos vieneto, nuolatinių buveinių apmokestinamasis pelnas apmokestinamas taikant 17 procentų mokesčio tarifą, jeigu šis Įstatymas nenustato ko kita;". Reviewed. -/
theorem anchor_LtGlobal_Y2026_Corporate_cit : LtGlobal.Y2026.Corporate.cit.sched = TaxKernel.Schedule.flat 1700 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/pmi_eseimas_2026_20261211.txt (sha256 8f377ab2e50b2f81, offset 46040), in force: Pelno mokesčio įstatymas (IX-675), e-seimas consolidated edition 19.5.2026-31.12.2026 art. 5 (2): 7 % for units with revenue up to 300 000 EUR (0 % in the first two periods for natural-person-owned units, not modelled): "2. Vienetų, kuriuose mokestinio laikotarpio pajamos neviršija 300 000 eurų, pirmojo ir antrojo mokestinių laikotarpių apmokestinamasis pelnas apmokestinamas taikant 0 procentų mokesčio tarifą, kitų mokestinių laikotarpių apmokestinamasis pelnas – taikant 7 procentų mokesčio tarifą". Reviewed. -/
theorem anchor_LtGlobal_Y2026_Corporate_smallCit : LtGlobal.Y2026.Corporate.smallCit.sched = TaxKernel.Schedule.flat 700 := by decide
