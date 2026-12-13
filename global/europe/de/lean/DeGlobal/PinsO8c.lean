import DeGlobal.Y2026.Pit.Years

/-! O8C pins (13 Dec 2026): 2026 parameters of `DeTax26.y2026` not yet anchored in `DeGlobal/Anchors.lean`.
Expected values come from the saved texts in `../law` (file, sha256 prefix, quote); units: money in euro (x1),
`mindestBemessungJahrC` in cents, rates in basis points (1 % = 100). -/

namespace DeTax26.PinsO8c

-- provenance: statute (estg_20_gl_20261213.md 6b01da58, EStG § 20 (9) «ein Betrag von 1 000 Euro abzuziehen (Sparer-Pauschbetrag)»: 1000)
theorem sparer_2026 : DeTax26.y2026.sparerPausch = 1000 := by decide

-- provenance: statute (estg___10_20261211.txt c0f40078, EStG § 10 (4) S. 2 «Der Höchstbetrag beträgt 1 900 Euro»: 1900)
theorem hb10_4Employee_2026 : DeTax26.y2026.hb10_4Employee = 1900 := by decide

-- provenance: statute (estg_10b_gl_20261213.md 370f333b, EStG § 10b (1) Nr. 1 «20 Prozent des Gesamtbetrags der Einkünfte»: 20 x 100 = 2000 bp)
theorem spendenQuote_2026 : DeTax26.y2026.spendenQuoteBp = 20 * 100 := by decide

-- provenance: statute (sgb_11___55_20261211.txt 1deae858, SGB XI § 55 (3) «Beitragszuschlag in Höhe von 0,6 Beitragssatzpunkten»: 0,6 x 100 = 60 bp)
theorem pvKinderlos_2026 : DeTax26.y2026.pvKinderlosBp = 60 := by decide

-- provenance: statute (sgb_4___20_20261211.txt 6e211f61, SGB IV § 20 (2) «die regelmäßig 2 000 Euro im Monat nicht übersteigen»: 2000)
theorem uebergangOG_2026 : DeTax26.y2026.uebergangOG = 2000 := by decide

-- provenance: statute (sgb_5_240_gl_20261213.md 26c687e9, SGB V § 240 (4) «für den Kalendertag mindestens der neunzigste Teil der monatlichen Bezugsgröße»;
--   svbezgrv_2026_20261211.txt f0067410 § 2 «Umgerechnet auf den Monat ergeben sich 3 955 E[uro]»: 3955 x 360 / 90 = 15 820 euro = 1 582 000 cents)
theorem mindestBemessung_2026 : DeTax26.y2026.mindestBemessungJahrC = 3955 * 360 / 90 * 100 := by decide

-- provenance: statute (sgb_5_10_gl_20261213.md fb74dbb8, SGB V § 10 (1) Nr. 5 «ein Siebtel der monatlichen Bezugsgröße nach § 18 des Vierten Buches»;
--   svbezgrv_2026 f0067410 «3 955»: 3955 / 7 = 565 exactly)
theorem familienversicherung_2026 : DeTax26.y2026.familienversicherungMonat = 3955 / 7 ∧ 3955 % 7 = 0 := by decide

-- provenance: statute (sgb_4___20_20261211.txt 6e211f61, SGB IV § 20 (2a) F = 28 % / Gesamtsozialversicherungsbeitragssatz; arithmetic with
--   KV 14,6 + PV 3,6 + RV 18,6 + AV 2,6 + average Zusatzbeitrag 2,9 = 42,3: 28 / 42,3 = 0,661938 -> 6619 (4 places, half-up).
--   The 2,9 % (BMG notice, BAnz AT 10.11.2025 B7) is not held: kvZusatzBp stays unread, this pins the arithmetic only.)
theorem faktorF_2026_value : DeTax26.y2026.faktorF = 6619 := by decide

end DeTax26.PinsO8c
