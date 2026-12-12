# CXX concepts: cross-border and time (inventory, survey, wiring)

Records: residence, source, treaty and withholding (`data/wht.json`, `relief.json`), entity residence
(`residence.json`), dated-law switches, years and dates, scenario-level keys. Every concept is optional and absent by
default; a line without it computes byte for byte as before (evidence: `compat/<cc>.txt`). `subsumes` maps each old
key to the concept value it equals (true = same amount/flag/date; a string = that value of the concept).

## 1. Inventory

| # | concept key | record | type | class | substitutes_for | subsumes | statutory idea |
|---|---|---|---|---|---|---|---|
| 1 | `lawAsOf` | scenario | date | regime-election | null | `{"lawDate": true, "couponRuleBefore2022": "2022-04-06", "dfaRuleBefore2013": "2013-03-20", "dividendRulesBefore2019": "2019-04-30", "fundSwitchRuleBefore2017": "2016-12-31", "goodwillRuleBefore2015": "2014-12-31", "ingRulesBefore2023": "2022-12-31", "kataRulesBefore2022": "2022-08-31", "pre2012CumExRule": "2011-12-31", "pre2013SubSaleRule": "2013-07-16", "pre2014StamrechtRule": "2014-03-31", "pre2015CancellationRule": "2015-03-03", "pre2016CumCumRule": "2015-12-31", "pre2017IntangibleCap": "2017-10-10", "pre2021LowValueConsignmentRule": "2020-12-31", "pre2022InformalCapitalRule": "2021-12-31", "pre2024MultipleDwellingsRule": "2024-05-31", "sbdRulesBefore2016": "2016-03-21", "skaRulesBefore2014": "2013-12-31", "straddleRuleBefore2017": "2017-03-21", "tenEightRuleBefore2014": "2013-12-31"}` | a rule applies from its commencement; for an earlier date the rule then in force applies |
| 2 | `acquisitionDate` | disposals[] | date | disposal-attribute | null | `{"acquired": true, "acquiredDate": true}` | rules keyed to the day an asset was acquired: grandfathering, rebasing and valuation days, the regime in force at acquisition, holding periods counted from it |
| 3 | `yearsResident` | adult | count | person-attribute | null | `{"yearsSinceArrival": true}` | tax years since the adult became resident (0 = year of arrival) |
| 4 | `yearsNonResidentBefore` | adult | count | person-attribute | null | `{}` | consecutive tax years of non-residence before that arrival |
| 5 | `inboundRegimeElected` | adult | flag | regime-election | null | `{"impatriateRegime": true}` | the adult applied for a newcomer regime that needs an election or a ruling |
| 6 | `daysOutsideCountry` | adult | count | person-attribute | null | `{"daysAbroad": true}` | days spent outside the country of residence in the statute's 12-month period |
| 7 | `wagesForWorkAbroad` | adult | amount | labour-income | wages | `{"foreignEmploymentIncome": true}` | remuneration for employment exercised outside the country, not in `wages` |
| 8 | `taxResident` | adult | flag | person-attribute | null | `{"resident": true}` | the adult is resident for income tax (false: taxed as a non-resident on domestic-source income) |
| 9 | `departureDate` | adult | date | person-attribute | null | `{}` | the adult ceases to be resident on this date: deemed disposal of holdings at market value on departure |
| 10 | `nonDomiciled` (not wired, section 5) | adult | flag | person-attribute | null | `{}` | the adult is resident but not domiciled (remittance basis, scope of transfer taxes) |
| 11 | `remittedAmount` (not wired, section 5) | incomes[] | amount | capital-income | null | `{}` | part of a foreign-source item brought into the country in the year |
| 12 | `incomeEarnedYear` (not wired, section 5) | incomes[] | count | capital-income | null | `{}` | tax year in which a foreign-source item remitted this year was earned |
| 13 | `purchaserStatus` | purchases[] | enum: citizen, permanentResident, resident, nonResident | person-attribute | null | `{"nonResident": "nonResident"}` | surcharges on acquisitions of property by non-residents or foreign persons |
| 14 | `donorYearsNonResident` | transfers[] | count | person-attribute | null | `{"donorYearsAbroad": true}` | years since the donor or deceased was last resident/domiciled (scope of gift and inheritance tax) |
| 15 | `heirYearsNonResident` | transfers[] | count | person-attribute | null | `{"recipientYearsAbroad": true}` | the same for the recipient |
| 16 | `dividendHoldingDays` | incomes[] (and company: DE `holdingDaysAroundDividend`) | count | asset-attribute | null | `{"heldDays": true}` | days the shares were held at risk around the dividend date (credits, imputation, reduced rates) |
| D1 | treaty caps (data) | `data/wht.json` | - | - | - | - | source-state limits on dividends, interest and royalties under each double tax treaty |
| D2 | residence tests (data) | `data/residence.json` | - | - | - | - | company residence by incorporation or effective management; individual day and home tests |

Not subsumed (different off-by-one or per-value meaning, still read): `lawBefore` (composer: the day before),
`law` ("pre-YYYY" = `lawAsOf` YYYY-1-12-31), `acquiredYear`, `heldMonths`, entity `remitted`, flow `earnedYear`,
company `holdingDaysAroundDividend` (company record).

## 2. Survey (countries whose statute has the rule, with the provision wired)

### `lawAsOf` (scenario): 19 countries

subsumes: `{"lawDate": true, "couponRuleBefore2022": "2022-04-06", "dfaRuleBefore2013": "2013-03-20", "dividendRulesBefore2019": "2019-04-30", "fundSwitchRuleBefore2017": "2016-12-31", "goodwillRuleBefore2015": "2014-12-31", "ingRulesBefore2023": "2022-12-31", "kataRulesBefore2022": "2022-08-31", "pre2012CumExRule": "2011-12-31", "pre2013SubSaleRule": "2013-07-16", "pre2014StamrechtRule": "2014-03-31", "pre2015CancellationRule": "2015-03-03", "pre2016CumCumRule": "2015-12-31", "pre2017IntangibleCap": "2017-10-10", "pre2021LowValueConsignmentRule": "2020-12-31", "pre2022InformalCapitalRule": "2021-12-31", "pre2024MultipleDwellingsRule": "2024-05-31", "sbdRulesBefore2016": "2016-03-21", "skaRulesBefore2014": "2013-12-31", "straddleRuleBefore2017": "2017-03-21", "tenEightRuleBefore2014": "2013-12-31"}`

* AU: ITAA 1997 s. 26-31 and s. 40-27 (from 1 July 2017), s. 26-102 (1 July 2019), s. 207-157 (1 July 2013)
* BR: Lei 12.973/2014 arts. 20, 22, 25 (from 1 January 2015; Lei 9.532/1997 arts. 7-8 before)
* CA: ITA s. 20 (2.01) (years ending after 2013), s. 12 (1) (z.7) (21 March 2013), s. 131 (4.1) (2017), s. 18 (17)-(23) (22 March 2017), s. 125 (7) (22 March 2016), s. 112 (2.3) (May 2019), s. 112 (2.01) (2024), s. 212 (3.94) (7 April 2022)
* DE: EStG § 44 (1) S. 3 (1 January 2012), § 36a (1 January 2016)
* GH: Income Tax Act 2015 (Act 896), from 1 January 2016
* HU: 2022. évi XIII. törvény (Katv.), from 1 September 2022
* ID: PP 55/2022 arts. 22-24, PMK 66/2023 (from 1 January 2023)
* IE: TCA 1997 s. 291A (80 % cap: Finance Act 2017, from 11 October 2017)
* IN: Income-tax Act s. 10 (34), s. 115-O (to 31 March 2020; Finance Act 2020); s. 50AA (1 April 2023)
* JP: 所得税基本通達 36-37 (1 July 2021); 法人税法 61条の2 17項 (1 October 2010)
* KR: 종합부동산세법 7조 (2021); 상속세 및 증여세법 45조의3 (2012), 45조의5 (2019)
* NL: Wet LB 1964 art. 11 lid 1 g (to 1 April 2014); Wet Vpb 1969 art. 8bb (1 January 2022)
* NZ: Income Tax Act 2007 s. CE 7B (12 May 2017); Sch 1 Part A cl. 4 (39 % from 1 April 2024)
* PL: ustawa o podatku dochodowym od osób prawnych art. 1 ust. 3 (SKA a CIT payer from 1 January 2014)
* SG: Stamp Duties Act 1929 First Schedule Art. 3 (bf) (trustees from 9 May 2022); ITA 1947 s. 37I (YA 2011-2018)
* UK: FA 2003 s. 45 and FA 2013 Sch. 39 (17 July 2013); FA 2003 Sch. 6B (omitted from 1 June 2024); Companies Act 2006 s. 641 (2A) (4 March 2015); VATA 1994 s. 2 (rate at the tax point); low value consignment relief (to 31 December 2020)
* US: rules changed in a later year applied as before (the model's dated rules); R&TC § 17082 (from 2023)
* ZA: Income Tax Act s. 10 (1) (o) (ii) cap (1 March 2020), s. 7C (1 March 2017), s. 12J (to 30 June 2021)
* ZM: Mines and Minerals Development Act 2008 (norm value from 1 April 2008)

### `yearsResident` (adult): 14 countries

subsumes: `{"yearsSinceArrival": true}`

* AT: EStG 1988 § 103 Abs. 1a, 2 (30 % tax-free amount; five years; more than five years since leaving)
* CY: Income Tax Law 118(I)/2002 art. 8 (23A), (23), (21A), (21)
* DK: Kildeskatteloven § 48 E-F (27 % after 8 % AM-bidrag; 10 years before; 84 months; pay threshold)
* ES: LIRPF art. 93 (Ley 28/2022: 5 periods before; year of arrival and the five following; 24 % to EUR 600,000)
* FR: CGI art. 155 B, I-1 (30 % premium; 5 years before; to the 8th year after)
* GR: ν. 4172/2013 (ΚΦΕ) άρθρο 5Γ (50 %; 7 years; 5 of 6 years before)
* IE: TCA 1997 s. 825C (SARP: 30 % between EUR 100,000 and EUR 1,000,000; 5 years)
* IT: D.Lgs. 209/2023 art. 5 (50 %, EUR 600,000; 3 years before; 5 periods); D.Lgs. 147/2015 art. 16 (70 %, transfers 2020-2023)
* KR: 조세특례제한법 제18조의2 (19 % flat on wages, 20 years, election, foreign workers)
* LU: L.I.R. art. 115, n° 13b (50 % of remuneration up to EUR 400,000; EUR 75,000 minimum; 5 years before; to the 8th year after)
* NL: Wet LB 1964 art. 31a lid 2 sub e; Uitvoeringsbesluit LB 1965 art. 10e-10ec (30 %, 60 months, salary norm, WNT cap)
* PL: Ustawa o PIT art. 21 ust. 1 pkt 152, ust. 39 (PLN 85,528; 3 years before; 4 years)
* PT: EBF art. 58.º-A (IFICI 20 %); CIRS art. 16.º (8)-(12), 72.º (10) (NHR 20 %)
* SE: Inkomstskattelagen 11 kap. 22-23 §§ (25 % not taxed; 5 years before; 7 years; 1.5 x prisbasbelopp a month or Forskarskattenämnden)

### `yearsNonResidentBefore` (adult): 14 countries

subsumes: `{}`

* AT: EStG 1988 § 103 Abs. 1a, 2 (30 % tax-free amount; five years; more than five years since leaving)
* CY: Income Tax Law 118(I)/2002 art. 8 (23A), (23), (21A), (21)
* DK: Kildeskatteloven § 48 E-F (27 % after 8 % AM-bidrag; 10 years before; 84 months; pay threshold)
* ES: LIRPF art. 93 (Ley 28/2022: 5 periods before; year of arrival and the five following; 24 % to EUR 600,000)
* FR: CGI art. 155 B, I-1 (30 % premium; 5 years before; to the 8th year after)
* GR: ν. 4172/2013 (ΚΦΕ) άρθρο 5Γ (50 %; 7 years; 5 of 6 years before)
* IE: TCA 1997 s. 825C (SARP: 30 % between EUR 100,000 and EUR 1,000,000; 5 years)
* IT: D.Lgs. 209/2023 art. 5 (50 %, EUR 600,000; 3 years before; 5 periods); D.Lgs. 147/2015 art. 16 (70 %, transfers 2020-2023)
* KR: 조세특례제한법 제18조의2 (19 % flat on wages, 20 years, election, foreign workers)
* LU: L.I.R. art. 115, n° 13b (50 % of remuneration up to EUR 400,000; EUR 75,000 minimum; 5 years before; to the 8th year after)
* NL: Wet LB 1964 art. 31a lid 2 sub e; Uitvoeringsbesluit LB 1965 art. 10e-10ec (30 %, 60 months, salary norm, WNT cap)
* PL: Ustawa o PIT art. 21 ust. 1 pkt 152, ust. 39 (PLN 85,528; 3 years before; 4 years)
* PT: EBF art. 58.º-A (IFICI 20 %); CIRS art. 16.º (8)-(12), 72.º (10) (NHR 20 %)
* SE: Inkomstskattelagen 11 kap. 22-23 §§ (25 % not taxed; 5 years before; 7 years; 1.5 x prisbasbelopp a month or Forskarskattenämnden)

### `inboundRegimeElected` (adult): 14 countries

subsumes: `{"impatriateRegime": true}`

* AT: EStG 1988 § 103 Abs. 1a, 2 (30 % tax-free amount; five years; more than five years since leaving)
* CY: Income Tax Law 118(I)/2002 art. 8 (23A), (23), (21A), (21)
* DK: Kildeskatteloven § 48 E-F (27 % after 8 % AM-bidrag; 10 years before; 84 months; pay threshold)
* ES: LIRPF art. 93 (Ley 28/2022: 5 periods before; year of arrival and the five following; 24 % to EUR 600,000)
* FR: CGI art. 155 B, I-1 (30 % premium; 5 years before; to the 8th year after)
* GR: ν. 4172/2013 (ΚΦΕ) άρθρο 5Γ (50 %; 7 years; 5 of 6 years before)
* IE: TCA 1997 s. 825C (SARP: 30 % between EUR 100,000 and EUR 1,000,000; 5 years)
* IT: D.Lgs. 209/2023 art. 5 (50 %, EUR 600,000; 3 years before; 5 periods); D.Lgs. 147/2015 art. 16 (70 %, transfers 2020-2023)
* KR: 조세특례제한법 제18조의2 (19 % flat on wages, 20 years, election, foreign workers)
* LU: L.I.R. art. 115, n° 13b (50 % of remuneration up to EUR 400,000; EUR 75,000 minimum; 5 years before; to the 8th year after)
* NL: Wet LB 1964 art. 31a lid 2 sub e; Uitvoeringsbesluit LB 1965 art. 10e-10ec (30 %, 60 months, salary norm, WNT cap)
* PL: Ustawa o PIT art. 21 ust. 1 pkt 152, ust. 39 (PLN 85,528; 3 years before; 4 years)
* PT: EBF art. 58.º-A (IFICI 20 %); CIRS art. 16.º (8)-(12), 72.º (10) (NHR 20 %)
* SE: Inkomstskattelagen 11 kap. 22-23 §§ (25 % not taxed; 5 years before; 7 years; 1.5 x prisbasbelopp a month or Forskarskattenämnden)

### `daysOutsideCountry` (adult): 4 countries

subsumes: `{"daysAbroad": true}`

* DK: Ligningsloven § 33 A (six months abroad)
* FI: Tuloverolaki 77 § (six months abroad)
* SE: Inkomstskattelagen 3 kap. 9 § (six-month rule)
* ZA: Income Tax Act s. 10 (1) (o) (ii) (183 days abroad; R1.25 million cap from 1 March 2020)

### `wagesForWorkAbroad` (adult): 4 countries

subsumes: `{"foreignEmploymentIncome": true}`

* DK: Ligningsloven § 33 A (six months abroad)
* FI: Tuloverolaki 77 § (six months abroad)
* SE: Inkomstskattelagen 3 kap. 9 § (six-month rule)
* ZA: Income Tax Act s. 10 (1) (o) (ii) (183 days abroad; R1.25 million cap from 1 March 2020)

### `taxResident` (adult): 14 countries

subsumes: `{"resident": true}`

* AU: Income Tax Rates Act 1986 Sch. 7 Pt. II (30/37/45 %, no tax-free threshold, no Medicare levy)
* BR: Lei 9.779/1999 art. 7 (25 %)
* ES: TRLIRNR art. 24.1, 25.1 a) (24 %; 19 % EU/EEA residents)
* FI: Lähdeverolaki 627/1978 7 § (35 %, EUR 510 a month deducted)
* ID: UU PPh art. 26 ayat (1) (20 %)
* JP: 所得税法 212条, 213条 (20 %) + 復興特別所得税 2.1 %: 20.42 % flat
* MT: ITA Cap. 123 art. 56 (1) (c) (non-resident rates)
* MX: LISR art. 154 (0 / 15 / 30 %)
* MY: Income Tax Act 1967 Sch. 1 Pt. I para. 1A (30 %)
* PE: LIR art. 54 e), art. 76 (30 %)
* PT: CIRS art. 71.º n.º 4 a) (25 % final)
* SG: Income Tax Act 1947 s. 40B (15 % or resident rates, whichever higher)
* TW: Income Tax Act art. 73, 88; Standards for Withholding Rates art. 3 (18 %)
* VN: Law on Personal Income Tax 04/2007/QH12 Article 25 (20 %)

### `departureDate` (adult): 10 countries

subsumes: `{}`

* AT: EStG 1988 § 27 Abs. 6 Z 1 lit. a, § 27a (27.5 %)
* AU: ITAA 1997 s. 104-160 (CGT event I1), s. 115-25 (50 % discount)
* CA: ITA s. 128.1 (4) (b), s. 38 (a) (one half at the scale)
* DE: AStG § 6 (7 of 12 years; EStG § 17 holdings of 1 %; 60 % at the scale)
* ES: LIRPF art. 95 bis (10 of 15 years; EUR 4 million or EUR 1 million with > 25 %; savings scale)
* FR: CGI art. 167 bis (6 of 10 years; 50 % or EUR 800,000; 30 %)
* IL: Income Tax Ordinance s. 100A, s. 91 (b) (1) (25 %)
* JP: 所得税法 60条の2 (5 of 10 years; ¥100 million; 15.315 %)
* PL: Ustawa o PIT art. 30da (19 %; above PLN 4,000,000)
* ZA: Income Tax Act s. 9H (2); Eighth Schedule para. 10 (40 % inclusion)

### `acquisitionDate` (disposals[]): 29 countries

subsumes: `{"acquired": true, "acquiredDate": true}`

* AR: the model's holding-period rules for gains, counted from acquisitionDate to the date of sale
* AT: the model's holding-period rules for gains, counted from acquisitionDate to the date of sale; EStG 1988 § 124b Z 185 (shares before 2011), § 30 Abs. 4 (land before 1 April 2002)
* AU: the model's holding-period rules for gains, counted from acquisitionDate to the date of sale; ITAA 1997 s. 104-10 (5) (a) (pre-CGT, before 20 September 1985); s. 115-25 (12 months)
* CO: the model's holding-period rules for gains, counted from acquisitionDate to the date of sale
* CZ: the model's holding-period rules for gains, counted from acquisitionDate to the date of sale
* DE: the model's holding-period rules for gains, counted from acquisitionDate to the date of sale; EStG § 52 Abs. 28 S. 11 (shares acquired before 2009), § 23 Abs. 1 S. 1 Nr. 1 (land, 10 years)
* DZ: the model's holding-period rules for gains, counted from acquisitionDate to the date of sale
* HR: the model's holding-period rules for gains, counted from acquisitionDate to the date of sale
* IN: the model's holding-period rules for gains, counted from acquisitionDate to the date of sale
* IS: the model's holding-period rules for gains, counted from acquisitionDate to the date of sale
* LU: the model's holding-period rules for gains, counted from acquisitionDate to the date of sale
* MK: the model's holding-period rules for gains, counted from acquisitionDate to the date of sale
* MX: the model's holding-period rules for gains, counted from acquisitionDate to the date of sale
* MY: the model's holding-period rules for gains, counted from acquisitionDate to the date of sale
* NP: the model's holding-period rules for gains, counted from acquisitionDate to the date of sale
* NZ: the model's holding-period rules for gains, counted from acquisitionDate to the date of sale
* PL: the model's holding-period rules for gains, counted from acquisitionDate to the date of sale
* PT: the model's holding-period rules for gains, counted from acquisitionDate to the date of sale; Decreto-Lei n.º 442-A/88 art. 5.º (assets acquired before 1 January 1989)
* RS: the model's holding-period rules for gains, counted from acquisitionDate to the date of sale
* RU: the model's holding-period rules for gains, counted from acquisitionDate to the date of sale
* SI: the model's holding-period rules for gains, counted from acquisitionDate to the date of sale
* SM: the model's holding-period rules for gains, counted from acquisitionDate to the date of sale
* SV: the model's holding-period rules for gains, counted from acquisitionDate to the date of sale
* TG: the model's holding-period rules for gains, counted from acquisitionDate to the date of sale
* TH: the model's holding-period rules for gains, counted from acquisitionDate to the date of sale
* TN: the model's holding-period rules for gains, counted from acquisitionDate to the date of sale
* TW: the model's holding-period rules for gains, counted from acquisitionDate to the date of sale
* UA: the model's holding-period rules for gains, counted from acquisitionDate to the date of sale
* US: the model's holding-period rules for gains, counted from acquisitionDate to the date of sale

### `purchaserStatus` (purchases[]): 6 countries

subsumes: `{"nonResident": "nonResident"}`

* AU: Duties Act 1997 (NSW) s. 104J, 104N (surcharge purchaser duty, foreign person)
* CA: Land Transfer Tax Act (Ontario) s. 9.2 (first-time purchaser refund: citizens and permanent residents)
* IL: Real Estate Taxation Law art. 9 (ג1ו) (foreign resident: additional-dwelling rates)
* MY: Stamp Act 1949 First Schedule item 32 (a) (non-citizen buyer, 4 %)
* SG: Stamp Duties Act 1929 First Schedule Art. 3 (bf) (ABSD, foreigner 60 %)
* UK: FA 2003 Sch. 9A (non-resident purchaser, 2 %)

### `donorYearsNonResident` (transfers[]): 1 countries

subsumes: `{"donorYearsAbroad": true}`

* JP: 相続税法 1条の3, 1条の4 (assets abroad outside the scope when donor and heir have been non-resident more than 10 years)

### `heirYearsNonResident` (transfers[]): 1 countries

subsumes: `{"recipientYearsAbroad": true}`

* JP: 相続税法 1条の3, 1条の4 (assets abroad outside the scope when donor and heir have been non-resident more than 10 years)

### `dividendHoldingDays` (incomes[]): 1 countries

subsumes: `{"heldDays": true}`

* AU: ITAA 1997 s. 207-145 (1) (a); ITAA 1936 former s. 160APHO (45 days)

### `dividendHoldingDays` (company): 1 countries

subsumes: `{"holdingDaysAroundDividend": true}`

* DE: EStG § 36a (1)-(3) (45 days around the dividend date)

## 3. Wiring

| concept | record | countries (2025 model and 2026 key) |
|---|---|---|
| `lawAsOf` | scenario | 19: AU BR CA DE GH HU ID IE IN JP KR NL NZ PL SG UK US ZA ZM |
| `yearsResident` | adult | 14: AT CY DK ES FR GR IE IT KR LU NL PL PT SE |
| `yearsNonResidentBefore` | adult | 14: AT CY DK ES FR GR IE IT KR LU NL PL PT SE |
| `inboundRegimeElected` | adult | 14: AT CY DK ES FR GR IE IT KR LU NL PL PT SE |
| `daysOutsideCountry` | adult | 4: DK FI SE ZA |
| `wagesForWorkAbroad` | adult | 4: DK FI SE ZA |
| `taxResident` | adult | 14: AU BR ES FI ID JP MT MX MY PE PT SG TW VN |
| `departureDate` | adult | 10: AT AU CA DE ES FR IL JP PL ZA |
| `acquisitionDate` | disposals[] | 29: AR AT AU CO CZ DE DZ HR IN IS LU MK MX MY NP NZ PL PT RS RU SI SM SV TG TH TN TW UA US |
| `purchaserStatus` | purchases[] | 6: AU CA IL MY SG UK |
| `donorYearsNonResident` | transfers[] | 1: JP |
| `heirYearsNonResident` | transfers[] | 1: JP |
| `dividendHoldingDays` | incomes[] | 1: AU |
| `dividendHoldingDays` | company | 1: DE |

Concept x country pairs: 132. Compat evidence: `compat/<cc>.txt` (every cycle byte-identical on lines without the new keys, both years, `--global` and legacy). Evidence pairs: `evidence.jsonl`.

## 4. Data concepts (composer tables, `cover/data/`)

* **D1 treaty caps** (`wht.json`): 189 source-state treaty entries added (74 before), each with its official source,
  `asymmetric` (the source state's own table): HMRC Double Taxation Relief Manual treaty summaries (76 partner states
  taxing UK residents), Inland Revenue NZ "NRWT rates for DTA countries" (40), SARS "Dividends Tax: summary of DTA
  rates" version 9 (73 dividend caps with the holding thresholds). Existing entries unchanged; backups
  `wht.json.preCXX.*`. Raw sources: `CXX/data/` (hmrc_dt.json, raw/ird_nrwt.html, raw/sars_*.pdf).
* **D2 residence tests** (`residence.json`): 22 countries or parts added (company incorporation/management tests,
  dated where the test changed: FI 2021, RU 2015; individual day and home tests), each with its statute.

## 5. Not wired (reason)

* `nonDomiciled`, `remittedAmount`, `incomeEarnedYear`: no model computes tax on foreign items by remittance; the
  composer already applies remittance relief to flows (`relief.json` method `remittance`, flow `remitted`,
  `earnedYear`). Not registered.
* Non-resident regimes left out for want of a certain current rate or threshold in an official text: FR art. 197 A,
  SE SINK, NO PAYE; exit taxes NO § 10-70, DK ABL § 38, NL art. 4.16 (protective assessment); inbound regimes BE, IS,
  TW, MT.

