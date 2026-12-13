import RoTax.Basic
import RoTax.Params
import RoTax.TableAnchors2025
import RoTax.Wage

/-!
# RoTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 554293), in force: Legea 227/2015 Codul fiscal, forma consolidată legislatie.just.ro DetaliiDocument/171282 (fetched 2026-12-11), art. 64 (1): "Articolul 64 Cotele de impozitare (1) Cota de impozit este de 10% și se aplică asupra venitului impozabil corespunzător". Reviewed. -/
theorem anchor_RoTax_taxRate : RoTax.taxRate = 10 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 949266), in force: Legea 227/2015 Codul fiscal, forma consolidată legislatie.just.ro DetaliiDocument/171282 (fetched 2026-12-11), art. 138 a): "Articolul 138 Cotele de contribuții de asigurări sociale Cotele de contribuții de asigurări sociale sunt următoarele: a) 25% datorată de către persoanele fizice care au calitatea de angajați". Reviewed. -/
theorem anchor_RoTax_casRate : RoTax.casRate = 25 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 1092285), in force: Legea 227/2015 Codul fiscal, forma consolidată legislatie.just.ro DetaliiDocument/171282 (fetched 2026-12-11), art. 156: "Cota de contribuție de asigurări sociale de sănătate este de 10%". Reviewed. -/
theorem anchor_RoTax_cassRate : RoTax.cassRate = 10 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 103373), in force: Legea 227/2015 Codul fiscal, forma consolidată legislatie.just.ro DetaliiDocument/171282 (fetched 2026-12-11), art. 17: "Cota de impozit pe profit care se aplică asupra profitului impozabil este de 16%". Reviewed. -/
theorem anchor_RoTax_citRate : RoTax.citRate = 16 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 478517), in force: Legea 227/2015 Codul fiscal art. 47 (1) c) (la 25-02-2026), legislatie.just.ro DetaliiDocument/171282 fetched 2026-12-11: "c) a realizat venituri care nu au depășit echivalentul în lei a 100.000 euro". Reviewed. -/
theorem anchor_RoTax_microCeilingEur2026 : RoTax.microCeilingEur2026 = 100000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 763307), in force: Codul fiscal art. 97 alin. (7), legislatie.just.ro consolidated text as of 2026-12-11 (16 % from 1.1.2026, Legea 141/2025): "(7) Veniturile sub formă de dividende, inclusiv câștigul obținut ca urmare a deținerii de titluri de participare definite de legislația în materie la organisme de plasament colectiv, se impozitează cu o cotă de 16% din suma acestora, impozitul fiind final.". Reviewed. -/
theorem anchor_RoTax_dividendRate2026 : RoTax.dividendRate2026 = 16 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 772698), in force: Codul fiscal art. 100 alin. (1), consolidated text as of 2026-12-11: "Articolul 100 Stabilirea venitului impozabil lunar din pensii (1) Venitul impozabil lunar din pensii se stabilește prin deducerea din venitul din pensie a sumei neimpozabile lunare de 3.000 lei". Reviewed. -/
theorem anchor_RoTax_pensionAllow : RoTax.pensionAllow = 3000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 677252), in force: Codul fiscal art. 77 alin. (10) lit. a), consolidated text as of 2026-12-11: "(10) Deducerea personală suplimentară se acordă astfel: a) 15% din salariul de bază minim brut pe țară garantat în plată pentru persoanele fizice cu vârsta de până la 26 de ani". Reviewed. -/
theorem anchor_RoTax_young : RoTax.youngPct = 15 * 100 ∧ RoTax.youngAge = 26 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/hg1506_2024_20261212.txt (sha256 ad4be8183feb3a07, offset 1463), in force: HG nr. 1.506/2024 art. 1 (MO nr. 1185 din 28.11.2024), in force 1.1.2025-30.6.2026 (repealed by HG nr. 146/2026 from 1.7.2026), legislatie.just.ro DetaliiDocument/291450: "Începând cu data de 1 ianuarie 2025, salariul de bază minim brut pe țară garantat în plată se stabilește în bani, fără a include sporuri și alte adaosuri, la suma de 4.050 lei lunar". Reviewed. -/
theorem anchor_RoTax_minWage2025 : RoTax.minWage2025 = 4050 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_wb20250502.txt (sha256 731c50b215ab839e, offset 715969), in force: Codul fiscal (Legea 227/2015), legislatie.just.ro consolidated text as of 2 May 2025 (an archived copy 20250502141131), in force in 2025, the RoTax model year: art. 97 alin. (7) (10 % for dividends distributed in 2025; 16 % from 1.1.2026 by Legea 141/2025): "(7) Veniturile sub formă de dividende, inclusiv câștigul obținut ca urmare a deținerii de titluri de participare definite de legislația în materie la organisme de plasament colectiv, se impozitează cu o cotă de 10% din suma acestora, impozitul fiind final.". Reviewed. -/
theorem anchor_RoTax_dividendRate2025 : RoTax.dividendRate2025 = 10 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_wb20250502.txt (sha256 731c50b215ab839e, offset 711336), in force: Codul fiscal (Legea 227/2015), legislatie.just.ro consolidated text as of 2 May 2025 (an archived copy 20250502141131), in force in 2025, the RoTax model year: art. 97 alin. (1): "(1) Veniturile sub formă de dobânzi pentru depozitele la vedere/conturi curente, precum și cele la depozitele clienților, constituite în baza legislației privind economisirea și creditarea în sistem colectiv pentru domeniul locativ, se impun cu o cotă de 10% din suma acestora". Reviewed. -/
theorem anchor_RoTax_interestRate_2025 : RoTax.interestRate = 10 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_wb20250502.txt (sha256 731c50b215ab839e, offset 1132960), in force: Codul fiscal (Legea 227/2015), legislatie.just.ro consolidated text as of 2 May 2025 (an archived copy 20250502141131), in force in 2025, the RoTax model year: art. 170 alin. (3) lit. a)-c) (bases of 6, 12 and 24 minimum wages; boundary points checked with a minimum wage of 1): "(3) Baza anuală de calcul al contribuției de asigurări sociale de sănătate în cazul persoanelor care realizează venituri din cele prevăzute la art. 155 alin. (1) lit. c)-h) o reprezintă: a) nivelul a 6 salarii minime brute pe țară, în cazul veniturilor realizate cuprinse între 6 salarii minime brute pe țară inclusiv și 12 salarii minime brute pe țară; ... b) nivelul de 12 salarii minime brute pe ț". Reviewed. -/
theorem anchor_RoTax_invCassBase_2025 : RoTax.invCassBase 1 5 = 0 ∧ RoTax.invCassBase 1 6 = 6 ∧ RoTax.invCassBase 1 11 = 6 ∧ RoTax.invCassBase 1 12 = 12 ∧ RoTax.invCassBase 1 23 = 12 ∧ RoTax.invCassBase 1 24 = 24 ∧ RoTax.invCassBase 1 1000 = 24 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_wb20250502.txt (sha256 731c50b215ab839e, offset 1007276), in force: Codul fiscal (Legea 227/2015), legislatie.just.ro consolidated text as of 2 May 2025 (an archived copy 20250502141131), in force in 2025, the RoTax model year: art. 148 alin. (2) lit. a)-b): "(2) Baza anuală de calcul al contribuției de asigurări sociale, în cazul persoanelor care realizează veniturile prevăzute la art. 137 alin. (1) lit. b) și b^1) , o reprezintă venitul ales de contribuabil, care nu poate fi mai mic decât: a) nivelul de 12 salarii minime brute pe țară, în cazul veniturilor realizate cuprinse între 12 salarii minime brute pe țară inclusiv și 24 de salarii minime brute". Reviewed. -/
theorem anchor_RoTax_casPfaBands_2025 : RoTax.casPfaLow = 12 ∧ RoTax.casPfaHigh = 24 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_wb20250502.txt (sha256 731c50b215ab839e, offset 1007276), in force: Codul fiscal (Legea 227/2015), legislatie.just.ro consolidated text as of 2 May 2025 (an archived copy 20250502141131), in force in 2025, the RoTax model year: art. 148 alin. (2) lit. a)-b): "(2) Baza anuală de calcul al contribuției de asigurări sociale, în cazul persoanelor care realizează veniturile prevăzute la art. 137 alin. (1) lit. b) și b^1) , o reprezintă venitul ales de contribuabil, care nu poate fi mai mic decât: a) nivelul de 12 salarii minime brute pe țară, în cazul veniturilor realizate cuprinse între 12 salarii minime brute pe țară inclusiv și 24 de salarii minime brute". Reviewed. -/
theorem anchor_RoTax_casPfaHigh_2025 : RoTax.casPfaHigh = 24 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_wb20250502.txt (sha256 731c50b215ab839e, offset 1132201), in force: Codul fiscal (Legea 227/2015), legislatie.just.ro consolidated text as of 2 May 2025 (an archived copy 20250502141131), in force in 2025, the RoTax model year: art. 170 alin. (1): "care nu poate fi mai mare decât cea corespunzătoare unei baze anuale de calcul egale cu nivelul de 60 de salarii minime brute pe țară. La determinarea bazei anuale". Reviewed. -/
theorem anchor_RoTax_cassPfaCap_2025 : RoTax.cassPfaCap = 60 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_wb20250502.txt (sha256 731c50b215ab839e, offset 1139654), in force: Codul fiscal (Legea 227/2015), legislatie.just.ro consolidated text as of 2 May 2025 (an archived copy 20250502141131), in force in 2025, the RoTax model year: art. 174 alin. (6): "(6) În situația în care baza de calcul prevăzută la art. 170 alin. (1) , cumulată din una sau mai multe surse de venit din cele prevăzute la art. 155 alin. (1) lit. b) , corespunzătoare veniturilor realizate sau pentru care s-a aplicat reținerea la sursă în cursul anului, după caz, este mai mică decât cea corespunzătoare unei baze de calcul egale cu nivelul de 6 salarii minime brute pe țară". Reviewed. -/
theorem anchor_RoTax_cassPfaFloor_2025 : RoTax.cassPfaFloor = 6 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_wb20251125.txt (sha256 ae09bd920b3c396f, offset 730471), in force: Codul fiscal (Legea 227/2015), legislatie.just.ro consolidated text as of 25 Nov 2025 (an archived copy), in force in 2025: Legea nr. 141/2025 art. VII alin. (1) lit. e) as quoted in the consolidation (art. II pct. 25 = art. 157^6 applies from the August 2025 income: month 8): "(1) Prevederile art. II-VI intră în vigoare la data de 1 august 2025 și se aplică după cum urmează: e) prevederile art. II pct. 7, 10, 12, 13, 21, 22, 24, 25-28, 30-32 se aplică începând cu veniturile aferente lunii august 2025;". Reviewed. -/
theorem anchor_RoTax_pensionCassFirstMonth_2025 : RoTax.pensionCassFirstMonth = 8 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_wb20251125.txt (sha256 ae09bd920b3c396f, offset 1088677), in force: Codul fiscal (Legea 227/2015), legislatie.just.ro consolidated text as of 25 Nov 2025 (an archived copy), in force in 2025: art. 157^6 (CASS base of a pension: pension minus 3.000 lei; added by Legea nr. 141/2025 from 1.8.2025): "+ Articolul 157^6 Baza lunară de calcul al contribuției de asigurări sociale de sănătate datorate pentru persoanele fizice care realizează venituri din pensii prevăzute la art. 155 alin. (1) lit. a^2) Baza lunară de calcul al contribuției de asigurări sociale de sănătate, în cazul persoanelor fizice care realizează venituri din pensii, se stabilește prin deducerea din venitul din pensie a sumei lu". Reviewed. -/
theorem anchor_RoTax_pensionCassBase_2025 : RoTax.pensionAllow = 3000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_art97_v20230101_romania-law.md (sha256 67322921536a2846, offset 3724), in force: Codul fiscal art. 97 alin. (7) as in force 1.1.2023-31.12.2024 (OG nr. 16/2022 wording; Global law repository lexifina/romania-law at bcb628d6c3d9, legislatie.just.ro text): the 2024 rate F7 compares: "(7) Veniturile sub formă de dividende, inclusiv câștigul obținut ca urmare a deținerii de titluri de participare definite de legislația în materie la organisme de plasament colectiv se impozitează cu o cotă de 8% din suma acestora, impozitul fiind final.". Reviewed. -/
theorem anchor_RoTax_dividendRate2024 : RoTax.dividendRate2024 = 8 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/oug156_2024_art066_romania-law_e8febe1953b0.md (sha256 dee63c1148da0c44, offset 403), in force: OUG nr. 156/2024 art. LXVI alin. (1) (from 1.1.2025; alin. (6): January-December 2025), Global law repository lexifina/romania-law at e8febe1953b0: "nu se datorează impozit pe venit și nu se cuprinde în baza lunară de calcul al contribuțiilor sociale obligatorii suma de 300 lei/lună, reprezentând venituri din salarii și asimilate salariilor, dacă sunt îndeplinite cumulativ următoarele condiții: a) nivelul salariului de bază brut lunar stabilit potrivit contractului individual de muncă, fără a include sporuri și alte adaosuri, este egal cu nive". Reviewed. -/
theorem anchor_RoTax_untaxed_2025 : RoTax.untaxed2025 = 300 ∧ RoTax.untaxedCeiling2025 = 4300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_wb20250502.txt (sha256 731c50b215ab839e, offset 618176), in force: Codul fiscal (Legea 227/2015), legislatie.just.ro consolidated text as of 2 May 2025 (an archived copy), in force in 2025: art. 77 alin. (3): "(3) Deducerea personală de bază se acordă pentru persoanele fizice care au un venit lunar brut de până la 2.000 de lei peste nivelul salariului de bază minim brut pe țară garantat în plată aprobat prin hotărâre a Guvernului" -- text 2000 x 1 = 2000. Reviewed. -/
theorem anchor_RoTax_dedBand : RoTax.dedBand = 2000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_wb20250502.txt (sha256 731c50b215ab839e, offset 622717), in force: Codul fiscal (Legea 227/2015), legislatie.just.ro consolidated text as of 2 May 2025 (an archived copy), in force in 2025: art. 77 alin. (5): "(5) Persoana în întreținere poate fi soția/soțul, copiii sau alți membri de familie, rudele contribuabilului sau ale soțului/soției acestuia până la gradul al doilea inclusiv, ale cărei venituri, impozabile și neimpozabile, nu depășesc lunar 20% din salariul de bază minim brut pe țară garantat în plată" -- text 20 x 100 = 2000. Reviewed. -/
theorem anchor_RoTax_dependantPct : RoTax.dependantPct = 2000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_wb20250502.txt (sha256 731c50b215ab839e, offset 623709), in force: Codul fiscal (Legea 227/2015), legislatie.just.ro consolidated text as of 2 May 2025 (an archived copy), in force in 2025: art. 77 alin. (7): "(7) Copiii minori, în vârstă de până la 18 ani împliniți, ai contribuabilului sunt considerați întreținuți.". Reviewed. -/
theorem anchor_RoTax_minorAge : RoTax.minorAge = 18 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_wb20250502.txt (sha256 731c50b215ab839e, offset 456489), in force: Codul fiscal (Legea 227/2015), legislatie.just.ro consolidated text as of 2 May 2025 (an archived copy), in force in 2025: art. 51 alin. (1) (1 % up to 60 000 EUR, 3 % above): "Articolul 51 Cotele de impozitare (1) Cotele de impozitare pe veniturile microîntreprinderilor sunt: a) 1%, pentru microîntreprinderile care realizează venituri care nu depășesc 60.000 euro inclusiv și care nu desfășoară activitățile prevăzute la lit. b) pct. 2 ; ... b) 3%, pentru microîntreprinderile care: 1. realizează venituri peste 60.000 euro;". Reviewed. -/
theorem anchor_RoTax_micro_2025 : RoTax.microLow = 1 * 100 ∧ RoTax.microHigh = 3 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_wb20250502.txt (sha256 731c50b215ab839e, offset 618757), in force: Codul fiscal (Legea 227/2015), legislatie.just.ro consolidated text as of 2 May 2025 (an archived copy), in force in 2025: art. 77 alin. (4) table (OG nr. 16/2022 wording, in force from 1.1.2023): all 41 rows parsed from this text by a parser into RoTax/TableAnchors2025.lean; identical to the 2026 table of TableAnchors.lean: "deducerile personale de bază se stabilesc potrivit următorului tabel: Persoane aflate în întreținere fără 1 pers. 2 pers. 3 pers. 4 și peste Venit brut lunar Procent din salariul minim Procent din salariul minim Procent din salariul minim Procent din salariul minim Procent din salariul minim de la.... la... 1 salariul minim 20,00% 25,00% 30,00% 35,00% 45,00% salariul minim + 1 leu salariul minim +". Reviewed. -/
theorem anchor_RoTax_deductionTable_2025 : RoTax.firstRow = RoTableAnchors2025.expectedFirstRow ∧ RoTax.stepRows = RoTableAnchors2025.expectedStepRows := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_wb20250502.txt (sha256 731c50b215ab839e, offset 1192222), in force: Codul fiscal art. 220^3 alin. (1), legislatie.just.ro consolidation of 2.5.2025 (in force throughout 2025): 2,25 %: "Articolul 220^3 Cota contribuției asiguratorii pentru muncă (1) Cota contribuției asiguratorii pentru muncă este de 2,25%.". Reviewed. -/
theorem anchor_RoTax_camRate2025 : RoTax.camRate2025 = 225 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bnr_nbrfxrates2024_20261212.xml (sha256 c4397e7f9c31390e, offset 348166), in force: BNR official rate on 31.12.2024 (the close of the financial year before 2025), EUR 4,9741 lei, applied by Codul fiscal art. 52 alin. (5) ("cel valabil la închiderea exercițiului financiar precedent", law/cf_wb20250502.txt) to the 60.000 euro of art. 51 alin. (1) b) pct. 1 (anchored for microHigh): 60 000 x 4,9741 = 298 446 lei: "<Cube date="2024-12-31"> <Rate currency="AED">1.3006</Rate> <Rate currency="AUD">2.9678</Rate> <Rate currency="BGN">2.5432</Rate> <Rate currency="BRL">0.7732</Rate> <Rate currency="CAD">3.3230</Rate> <Rate currency="CHF">5.2806</Rate> <Rate currency="CNY">0.6544</Rate> <Rate currency="CZK">0.1977</Rate> <Rate currency="DKK">0.6670</Rate> <Rate currency="EGP">0.0940</Rate> <Rate currency="EUR">4.97". Reviewed. -/
theorem anchor_RoTax_microThresholdLei2025 : RoTax.microThresholdLei2025 = 60000 * 49741 / 10000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cf_20261211.txt (sha256 856551c395343394, offset 677252), in force: Codul fiscal art. 77 (10) a), consolidated text saved 11.12.2026; in force 2026: "(10) Deducerea personală suplimentară se acordă astfel: a) 15% din salariul de bază minim brut pe țară garantat în plată pentru persoanele fizice cu vârsta de până la 26 de ani" -- text 26 x 1 = 26. Reviewed. -/
theorem anchor_RoTax_youngAge : RoTax.youngAge = 26 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/oug89_2025_anaf.txt (sha256 904be485fb95ff3e, offset 69241), in force: OUG nr. 89/2025 art. III alin. (1) (200 lei/lună and 4.600 lei for 1.7-31.12.2026) and HG nr. 146/2026 art. 1 (4.325 lei from 1.7.2026, law/hg146_2026_anaf.txt); in force 1.7.2026-31.12.2026: "respectiv pentru suma de 200 lei/lună, din veniturile din salarii şi asimilate salariilor aferente perioadei 1 iulie - 31 decembrie 2026, nu se datorează impozit pe venit şi contribuţii sociale obligatorii dacă sunt îndeplinite cumulativ următoarele condiţii: a) nivelul salariului de bază brut lunar stabilit potrivit contractului individual de muncă, fără a include sporuri şi alte adaosuri, este e". Reviewed. -/
theorem anchor_RoTax_lawJul2026 : RoTax.lawJul2026.mw = 4325 ∧ RoTax.lawJul2026.untaxed = 200 ∧ RoTax.lawJul2026.untaxedCeiling = 4600 := by decide
