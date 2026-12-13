import AtGlobal.Y2026.Model
import AtGlobal.Y2026.Pit.Params

/-! # AT pins (O9C): exact-value tests of 2026 literal sites in `Y2026/Pit/Params.lean` that the +1 probe left
unbroken (base-record constants that `yp2026` inherits through `{ yp2025 with ... }` or that the 2026 tax code reads
directly). Expected values typed from the 2026 in-force texts, not from the model:
at/law/estg_2026-07-01.txt (RIS EStG 1988, Fassung 01.07.2026, sha256 a58fc9bf0a24...),
at/law/flag_2026-07-01.txt (RIS FLAG 1967, Fassung 01.07.2026, sha256 842fe9205874...).
Amounts in cents, rates in basis points (1/100 %). -/

namespace AtGlobal.PinsO9c
open AtTax26

-- provenance: statute (EStG § 16 Abs. 3, Fassung 2026-07-01: «Pauschbetrag von 132 Euro jährlich»; 132 x 100 = 13 200 cents)
#guard wkPauschale == 13200

-- provenance: statute (EStG § 67 Abs. 2, Fassung 2026-07-01: «mehr als 83 333 Euro betragen, sind diese übersteigenden»; 83 333 x 100 = 8 333 300 cents)
#guard szFixedMax == 8333300

-- provenance: statute (FLAG § 9, Fassung 2026-07-01: «Ab 1. Jänner 2026 beträgt der Mehrkindzuschlag 24,4 € monatlich»; 24,4 x 100 = 2 440 cents)
#guard mkzMonth == 2440 && yp2026.mkzMonth == 2440

-- provenance: statute (FLAG § 9a Abs. 1, Fassung 2026-07-01: «55 000 € nicht übersteigt»; 55 000 x 100 = 5 500 000 cents)
#guard mkzLimit == 5500000

-- provenance: statute (FLAG § 8 Abs. 8, Fassung 2026-07-01: «erhöht sich die Familienbeihilfe für den August dieses Kalenderjahres um 121,4 €»; 12 140 cents)
#guard schulstart == 12140 && yp2026.schulstart == 12140

-- provenance: statute (EStG § 33 Abs. 8 Z 2, Fassung 2026-07-01: «sind 55% der Werbungskosten ... höchstens aber 496 Euro jährlich rückzuerstatten»; 55 % = 5 500 bp, 49 600 cents)
#guard yp2026.svrRate == 5500 && yp2026.svrMax == 49600

-- provenance: statute (EStG § 33 Abs. 8 Z 3, Fassung 2026-07-01: «sind 80% der Werbungskosten im Sinne des § 16 Abs. 1 Z 4, höchstens aber 723 Euro jährlich»; 8 000 bp, 72 300 cents)
#guard yp2026.svrPenRate == 8000 && yp2026.svrPenMax == 72300

-- provenance: statute (FLAG § 8 Abs. 2 Fassung 2026-07-01 «ab 1. Jänner 2026 ... 138,4 € ... 148 € ... 171,8 € ... 200,4 €»; Abs. 3 «für drei Kinder gewährt wird, um 21,1 €»; § 8 Abs. 8 «um 121,4 €»; § 9 «24,4 € monatlich»; EStG § 33 Abs. 3 Z 1 «Kinderabsetzbetrag von monatlich 67,80 Euro (Anm. 1: für 2025: 70,9 €)», valorisation § 33 Abs. 3 Z 2 «für die Kalenderjahre 2026 und 2027 nicht anzuwenden» so 2026 = 70,90 €. Children aged 1, 5, 12; family income 50 000 € (≤ 55 000 €): FB 12 x (138,4 + 148 + 171,8) = 5 498,40; Geschwister 12 x 3 x 21,1 = 759,60; Schulstart 1 x 121,4 (only age 12 is 6-15); MKZ 12 x 24,4 x (3 - 2) = 292,80; KAB 12 x 70,9 x 3 = 2 552,40; total 9 224,60 € = 922 460 cents)
#guard familyBenefits [1, 5, 12] false 5000000 yp2026 == 922460

-- provenance: statute (same texts; FLAG § 9a Abs. 1 «55 000 € nicht übersteigt»: family income 55 000,01 € removes the MKZ: 9 224,60 - 292,80 = 8 931,80 € = 893 180 cents)
#guard familyBenefits [1, 5, 12] false 5500001 yp2026 == 893180

-- provenance: statute (GSVG § 27 Abs. 1a Z 1 «6,8 % der Beitragsgrundlage», Abs. 2 Z 1 «18,5 % der Beitragsgrundlage», at/law/gsvg_par27_2026-07-01_20261213.txt; ASVG § 74 Abs. 1 Z 1 with BGBl. II 263/2025: UV 12,95 € a month. Einkünfte 40 000 € (above 12 x 551,10, below 12 x 8 085): KV 2 720 + PV 7 400 + UV 12 x 12,95 = 155,40 -> 10 275,40 € = 1 027 540 cents)
#guard gsvg 4000000 yp2026 == 1027540
#guard gsvgKv == 680 && gsvgPv == 1850

end AtGlobal.PinsO9c
