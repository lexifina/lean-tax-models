import PlGlobal.Y2026.Pit.Withholding
import PlGlobal.Y2026.Pit.Scale

/- O7C pins for the 2026 PIT path (ustawa o PIT, t.j. Dz.U. 2026 poz. 592, law/pit_tj2026_592.txt sha 7879751...).
Expected values by hand from the statute; not the model's output. -/

/- provenance: statute (art. 32 ust. 2 pkt 2, law/pit_tj2026_592.txt l.8274-8276: "12 % od tej części dochodu ...,
która nie przekroczyła tej kwoty, i 32 % od nadwyżki ponad kwotę 120 000 zł"; art. 32 ust. 3 PIT-2 300 zł; art. 22
ust. 2 pkt 1 250 zł; ZUS 9,76 / 1,5 / 2,45 %; Ordynacja art. 63 § 1).
Month pay 12 345,67 zł, 115 003 zł income already this year. ZUS: 1 234 567 x 9,76 % = 120 493,74 -> 120 494 gr;
x 1,5 % = 18 518,505 -> 18 519 gr; x 2,45 % = 30 246,89 -> 30 247 gr; total 169 260 gr. Income 1 234 567 - 25 000 -
169 260 = 1 040 307 gr -> 10 403 zł; after = 125 406. 12 % on 120 000 - 115 003 = 4 997 zł = 59 964 gr; 32 % on 5 406 zł
= 172 992 gr; 232 956 - 30 000 = 202 956 gr -> 2 030 zł. (A +1 change of 30000 is equivalent: the tax in grosze is a
multiple of 4, so it never ends in 50 gr.) -/
#guard (PlTax26.whMonth false true false { cumIncome := 115003 } 1234567).advances == 2030

/- provenance: statute (art. 27 ust. 1, law/pit_tj2026_592.txt l.6804: "10 800 zł + 32 % nadwyżki ponad 120 000 zł").
Base 132 345,30 zł: 12 345,30 zł x 32 % = 3 950,496 zł = 395 049,6 gr -> 395 050 gr; 1 080 000 + 395 050 = 1 475 050 gr. -/
#guard PlTax26.scaleStatute 13234530 == 1475050
