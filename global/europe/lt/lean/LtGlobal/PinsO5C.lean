import LtGlobal.Model
import LtGlobal.Y2026.Model
import LtTax
/-! Exact-value pins (O5C, 13 Dec 2026) for literal sites in the 2026 computation path.
Expected values are worked out by hand from the cited texts (saved under `../law/`). -/
open TaxKernel TaxKernel.Global

-- provenance: statute (NTMĮ 6 str. 6 d., law/mirror_ntm_art006_2026.md l.17-22: bands 50 000/200 000/400 000/600 000/1 000 000 euros at 0 / 0,2 / 0,4 / 0,6 / 0,8 / 1 procentų, in force 2026)
-- 1234567 €: 0.2%*150000=300 + 0.4%*200000=800 + 0.6%*200000=1200 + 0.8%*400000=3200 + 1%*234567=2345.67 -> 7845
#guard LtGlobal.Y2026.ltNtmOther 1234567 == 7845
-- 456789 €: 300 + 800 + 0.6%*56789 (340.734) = 1440.73 -> 1440
#guard LtGlobal.Y2026.ltNtmOther 456789 == 1440
-- 777777 €: 300 + 800 + 1200 + 0.8%*177777 (1422.216) = 3722.22 -> 3722
#guard LtGlobal.Y2026.ltNtmOther 777777 == 3722
-- 123457 €: 0.2%*73457 = 146.914 -> 146
#guard LtGlobal.Y2026.ltNtmOther 123457 == 146

-- provenance: statute (NTMĮ 6 str. 4 d., law/mirror_ntm_art006_2026.md l.12: main home taxed above "ne mažesnį ... negu 450 000 eurų", 0,1 %, in force 2026)
-- home 1234567 €: 0.1%*(1234567-450000) = 784.567 -> 784
#guard (LtGlobal.Y2026.nekilnojamojoTurtoMokestis26.run [] { id := "h1", household := { id := "h1" }, assets := [{ kind := .home, value := 1234567, assessed := 1234567 }] } []).map (·.due) == [784]

-- provenance: statute (GPMĮ 18² str. 1 d., law/gpmi_eseimas_20260611_20261211.txt l.633: "neviršija 42 500 eurų per metus"; credit 0,15 up to 20 000 €, then 0,15 - 2/300000 x (s - 20000); in force 2026; cents)
-- s=12345.67 €: 15% = 1851.8505 € -> 185185 cents
#guard LtTax.iaCredit26 1234567 == 185185
-- s=30000 €: 3000000*(4250000-3000000)/15000000 = 250000 cents (= 30000*(0.15 - 2/300000*10000) = 2500 €)
#guard LtTax.iaCredit26 3000000 == 250000
-- s=20000 €: 15% = 3000 € (both branches agree: 2000000*2250000/15000000 = 300000)
#guard LtTax.iaCredit26 2000000 == 300000
-- above 42 500 €: no credit
#guard LtTax.iaCredit26 4250001 == 0
-- s=42 499 €: 4249900*100/15000000 = 28.33 -> 28 cents
#guard LtTax.iaCredit26 4249900 == 28

-- provenance: statute (GPMĮ 17 str. 1 d. 20 p., law/gpmi_eseimas_20260611_20261211.txt l.414: interest "suma, neviršijanti 500 eurų per mokestinį laikotarpį", in force 2026)
example : LtTax.interestExempt = 50000 := rfl
-- provenance: statute (GPMĮ 17 str. 1 d. 30 p., law/gpmi_eseimas_20260611_20261211.txt l.446: "skirtumas, neviršijantis 500 eurų per mokestinį laikotarpį", in force 2026)
example : LtTax.gainExempt = 50000 := rfl
-- provenance: statute (GPMĮ 21 str. 3 d., law/gpmi_eseimas_20260611_20261211.txt l.764: "negali viršyti 25 procentų apmokestinamųjų pajamų"; "negali viršyti 1 500 eurų", in force 2026)
example : LtTax.dedPct = 25 := rfl
example : LtTax.dedCap = 150000 := rfl
