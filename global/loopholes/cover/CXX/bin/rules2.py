import os, re
X = os.path.expanduser("global/loopholes/cover/CXX/rules")
EU = '["AT", "BE", "BG", "HR", "CY", "CZ", "DK", "EE", "FI", "FR", "DE", "GR", "HU", "IE", "IT", "LV", "LT", "LU", "MT", "NL", "PL", "PT", "RO", "SK", "SI", "SE", "IS", "NO", "LI"]'
SH = "[.listedShares, .unlistedShares]"
NEW = {}
NEW["jp"] = ('''**Japan.** 所得税法 164条2項2号, 169条, 170条 and 212条1項, 213条1項1号: a non-resident's domestic-source employment
income (161条1項12号イ) is taxed separately at 20 % without deductions; 復興特別所得税法 13条, 28条: 2.1 % of it (20.42 %);
no resident tax. 60条の2 (国外転出時課税): a resident for at least five of the ten years before departure who holds
securities worth ¥100 million or more is taxed as if they were sold at market value on departure; the gain is taxed
separately at 15 % (租税特別措置法 37条の10, 37条の11) plus 2.1 % (15.315 %).''',
 '''def nr (_yr : String) : NonResident :=
  { name := "非居住者の給与所得 (所得税法 212条, 213条)",
    statute := "所得税法 161条1項12号イ, 164条2項2号, 169条, 170条, 212条1項, 213条1項1号 (20 %, no deductions); 復興特別所得税法 13条, 28条 (2.1 %): 20.42 %",
    kind := .flat 2042 }
def ex (_yr : String) : Exit :=
  { name := "国外転出時課税 (所得税法 60条の2)",
    statute := "所得税法 60条の2 (resident five of the ten years before; securities of ¥100 million or more; deemed sale at market value); 租税特別措置法 37条の10, 37条の11 (15 %); 復興特別所得税 2.1 %",
    kinds := [.listedShares, .unlistedShares, .bonds], minYears := 5, minTotalValue := 99999999, kind := .flat 1532 }''',
 "nonResident := some (nr _yr), exit := some (ex _yr)")
NEW["sg"] = ('''**Singapore.** Income Tax Act 1947 s. 40B: the employment income of a non-resident individual is taxed at 15 % or at
the resident rates, whichever gives the higher tax.''',
 '''def nr (_yr : String) : NonResident :=
  { name := "Non-resident employment income (ITA s. 40B)", statute := "Income Tax Act 1947 s. 40B: 15 % of the gross employment income or the resident rates, whichever is higher",
    kind := .atLeast 1500 }''', "nonResident := some (nr _yr)")
NEW["my"] = ('''**Malaysia.** Income Tax Act 1967 Schedule 1 Part I paragraph 1A: a non-resident individual is taxed at 30 % on
chargeable income (year of assessment 2020 onwards).''',
 '''def nr (_yr : String) : NonResident :=
  { name := "Non-resident individual (ITA 1967 Sch. 1 Pt. I para. 1A)", statute := "Income Tax Act 1967 Schedule 1 Part I paragraph 1A: 30 %",
    kind := .flat 3000 }''', "nonResident := some (nr _yr)")
NEW["es"] = ('''**Spain.** TRLIRNR (RDLeg. 5/2004) art. 24.1 and 25.1 a): a non-resident without a permanent establishment is
taxed on the gross employment income at 24 %, 19 % for residents of another EU or EEA state. LIRPF art. 95 bis: a
taxpayer resident for at least ten of the fifteen years before ceasing to be resident, holding shares worth more than
EUR 4,000,000 in total, or more than EUR 1,000,000 in an entity of which more than 25 % is held, includes the gain on
them at market value in the savings base of the last year of residence (art. 66, 76: 19 % to EUR 6,000, 21 % to
EUR 50,000, 23 % to EUR 200,000, 27 % to EUR 300,000, 30 % above).''',
 '''def nr (_yr : String) : NonResident :=
  { name := "IRNR: rendimientos del trabajo (TRLIRNR art. 24, 25)", statute := "TRLIRNR art. 24.1 (gross income), art. 25.1 a) (24 %; 19 % for residents of the EU or EEA)",
    kind := .flat 2400, altBp := 1900, altStates := EU }
def ex (_yr : String) : Exit :=
  { name := "Ganancias por cambio de residencia (LIRPF art. 95 bis)",
    statute := "LIRPF art. 95 bis (resident ten of the fifteen previous years; shares worth more than EUR 4,000,000, or more than EUR 1,000,000 with a stake above 25 %); savings scale art. 66, 76 (19-30 %)",
    kinds := SHARES, minYears := 10, minTotalValue := 4000000, orStakeBp := 2501, orValue := 1000000,
    kind := .bands [(0, 1900), (6000, 2100), (50000, 2300), (200000, 2700), (300000, 3000)] }'''.replace("SHARES", SH).replace("EU }", EU + " }"),
 "nonResident := some (nr _yr), exit := some (ex _yr)")
NEW["pt"] = ('''CIRS art. 71.º, n.º 4, a): employment income of non-residents is taxed at the final rate of 25 %.''',
 '''def nr (_yr : String) : NonResident :=
  { name := "Não residentes: rendimentos do trabalho (CIRS art. 71.º, n.º 4)", statute := "CIRS art. 71.º, n.º 4, a): 25 % final withholding on employment income of non-residents",
    kind := .flat 2500 }''', "nonResident := some (nr _yr)")
NEW["au"] = ('''**Australia.** Income Tax Rates Act 1986 Sch. 7 Part II: foreign residents are taxed at 30 % to $135,000, 37 % to
$190,000 and 45 % above, without the tax-free threshold and without the Medicare levy (2024-25 and 2025-26). ITAA 1997
s. 104-160 (CGT event I1): an individual who stops being a resident is taken to dispose of each CGT asset that is not
taxable Australian property at market value; the gain is discounted by 50 % (s. 115-25, held 12 months) and taxed at
the scale (the s. 104-165 choice to defer is not modelled).''',
 '''def nr (_yr : String) : NonResident :=
  { name := "Foreign resident rates (ITRA 1986 Sch. 7 Pt. II)", statute := "Income Tax Rates Act 1986 Schedule 7 Part II: 30 % to $135,000, 37 % to $190,000, 45 % above (no tax-free threshold, no Medicare levy)",
    kind := .bands [(0, 3000), (135000, 3700), (190000, 4500)] }
def ex (_yr : String) : Exit :=
  { name := "CGT event I1 (ITAA 1997 s. 104-160)", statute := "ITAA 1997 s. 104-160 (deemed disposal at market value of assets that are not taxable Australian property on ceasing to be resident), s. 115-25 (50 % discount)",
    kinds := [.listedShares, .unlistedShares, .bonds], kind := .ordinary 5000 }''', "nonResident := some (nr _yr), exit := some (ex _yr)")
NEW["de"] = ('''**Germany.** AStG § 6 Abs. 1, 3 (as from 2022): a person unlimitedly liable for at least seven of the twelve years
before who ends the unlimited liability is taxed as if the shares within EStG § 17 (a holding of at least 1 %) were sold
at their fair value; Teileinkünfteverfahren: 60 % of the gain at the scale (EStG § 3 Nr. 40 S. 1 c, § 3c Abs. 2);
payment in seven instalments (§ 6 Abs. 4) not modelled.''',
 '''def ex (_yr : String) : Exit :=
  { name := "Wegzugsbesteuerung (AStG § 6)", statute := "AStG § 6 Abs. 1, 3 (unlimited liability seven of the twelve previous years; shares within EStG § 17, at least 1 %); EStG § 17, § 3 Nr. 40 S. 1 c (60 % taxable)",
    kinds := [.listedShares, .unlistedShares], minYears := 7, minStakeBp := 100, kind := .ordinary 6000 }''', "exit := some (ex _yr)")
NEW["fr"] = ('''CGI art. 167 bis: a person resident for at least six of the ten years before transferring residence abroad, holding
at least 50 % of the profits of a company or shares worth more than EUR 800,000 in total, is taxed on the unrealised
gain at the flat 12.8 % (art. 200 A) and 17.2 % social levies (30 %); the deferral for moves within the EU and to
assisting states (sursis automatique) is not modelled.''',
 '''def ex (_yr : String) : Exit :=
  { name := "Exit tax (CGI art. 167 bis)", statute := "CGI art. 167 bis (resident six of the ten previous years; 50 % of a company's profits or more than EUR 800,000); art. 200 A (12.8 %) and social levies 17.2 %",
    kinds := [.listedShares, .unlistedShares], minYears := 6, minTotalValue := 800000, orStakeBp := 5000, orValue := 0, kind := .flat 3000 }''', "exit := some (ex _yr)")
NEW["at"] = ('''EStG 1988 § 27 Abs. 6 Z 1 lit. a: when Austria's right to tax a capital asset is restricted (moving abroad), the asset
is taken as sold at its fair value; special rate 27.5 % (§ 27a Abs. 1 Z 2); instalments for EU/EEA moves (§ 6 Z 6) not
modelled.''',
 '''def ex (_yr : String) : Exit :=
  { name := "Wegzugsbesteuerung (EStG § 27 Abs. 6 Z 1)", statute := "EStG 1988 § 27 Abs. 6 Z 1 lit. a (deemed sale at fair value), § 27a Abs. 1 Z 2 (27.5 %)",
    kinds := [.listedShares, .unlistedShares, .bonds], kind := .flat 2750 }''', "exit := some (ex _yr)")
NEW["ca"] = ('''**Canada.** ITA s. 128.1 (4) (b): an individual who ceases to be resident is deemed to have disposed of each property
(other than Canadian real property and certain other property) at fair market value; one half of the gain is a
taxable capital gain (s. 38 (a)) taxed at the federal and Ontario rates.''',
 '''def ex (_yr : String) : Exit :=
  { name := "Deemed disposition on emigration (ITA s. 128.1 (4))", statute := "ITA s. 128.1 (4) (b) (deemed disposition at fair market value), s. 38 (a) (one half taxable)",
    kinds := [.listedShares, .unlistedShares, .bonds], kind := .ordinary 5000 }''', "exit := some (ex _yr)")
NEW["za"] = ('''**South Africa.** Income Tax Act s. 9H (2): a person who ceases to be resident is treated as having disposed of each
asset (other than immovable property in the Republic) at market value on the day before; 40 % of the net gain is
included in taxable income (Eighth Schedule para. 10).''',
 '''def ex (_yr : String) : Exit :=
  { name := "Exit charge (ITA s. 9H)", statute := "Income Tax Act s. 9H (2) (deemed disposal at market value on ceasing to be resident); Eighth Schedule para. 10 (40 % inclusion)",
    kinds := [.listedShares, .unlistedShares, .bonds, .business], kind := .ordinary 4000 }''', "exit := some (ex _yr)")
NEW["pl"] = ('''Ustawa o PIT art. 30da: on a change of residence the unrealised gain on assets is taxed at 19 % when their total market
value exceeds PLN 4,000,000.''',
 '''def ex (_yr : String) : Exit :=
  { name := "Podatek od dochodów z niezrealizowanych zysków (art. 30da PIT)", statute := "Ustawa o PIT art. 30da (19 %; assets worth more than PLN 4,000,000)",
    kinds := [.listedShares, .unlistedShares, .bonds, .business], minTotalValue := 4000000, kind := .flat 1900 }''', "exit := some (ex _yr)")
for cc, (doc, defs, fields) in NEW.items():
    p = os.path.join(X, cc + ".lean")
    if os.path.exists(p):
        t = open(p).read()
        d, r = t.split("-- RULES\n", 1)
        d = d.rstrip() + "\n" + doc + "\n"
        r = r.replace("def rules (yr : String) : Rules :=", "def rules (_yr : String) : Rules :=").replace("(yr)", "(_yr)")
        # append the fields to the Rules literal (its last two characters are " }")
        r = r.rstrip()
        assert r.endswith("}"), cc
        r = r[:-1].rstrip() + ",\n    " + fields + " }\n"
        j = r.index("def rules")
        r = r[:j] + defs + "\n" + r[j:]
        open(p, "w").write(d + "-- RULES\n" + r)
    else:
        open(p, "w").write("-- DOC\n" + doc + "\n-- RULES\n" + defs + "\ndef rules (_yr : String) : Rules :=\n  { " + fields + " }\n")
    print(cc)
