# CXE concepts: company, entity and flow records (phase 1)

Each concept is an optional input on a company line (`company.<key>`), read by every model whose statute has the rule,
through one generated file per country (`<Cc>Global/CxeConcepts.lean`: the same engine, the country's statute table for
the 2025 model and the 2026 key). A line without the keys is byte-identical (compat/<cc>.txt). Statutes per country are
below and in the registry lines (`statute`). Evidence pairs: evidence.jsonl.

## 1. Concepts (definition, record, type, class, substitutes_for, subsumes)

* **`participationHeldDays`** (company, count, class asset-attribute, substitutes_for null; unit days): days the company has held without interruption the shares on which its dividendsReceived or shareGain arise, at the dividend or disposal date (counting a later holding where the statute lets the period be completed afterwards); read with participationBp and participationCost.
  Statutory idea: a participation exemption or dividend deduction applies only after a minimum holding period. subsumes: `{}`
* **`participationCost`** (company, amount, class valuation, substitutes_for null; unit local currency): acquisition cost of the shareholding on which dividendsReceived or shareGain arise.
  Statutory idea: a participation exemption accepts a minimum acquisition cost instead of a minimum stake. subsumes: `{}`
* **`shareGain`** (company, amount, class gain, substitutes_for "dividendsReceived"; unit local currency / year): gain realised by the company on a disposal of shares in the year, included in profit; read with participationBp, participationHeldDays and participationCost.
  Statutory idea: gains on shareholdings are exempt in whole or part when stake and holding-period conditions are met. subsumes: `{"participationGain": true}`
* **`ipRegimeIncome`** (company, amount, class business-income, substitutes_for "profit"; unit local currency / year): net income from qualifying intellectual property (patents, software and similar rights) included in profit.
  Statutory idea: income from qualifying intellectual property is taxed at a reduced effective rate (an exemption or deduction of part of it). subsumes: `{"qualifyingIpIncome": true}`
* **`ipNexusBp`** (company, bp, class asset-attribute, substitutes_for null; unit bp): nexus fraction of the IP income: qualifying R&D expenditure (as the statute uplifts it) over total expenditure on the asset, at most 10000; absent: 10000.
  Statutory idea: the reduced rate on IP income is limited to the share of the asset developed by the company itself. subsumes: `{"nexusBp": true}`
* **`shippingProfit`** (company, amount, class business-income, substitutes_for "profit"; unit local currency / year): profit from operating qualifying sea-going ships in international traffic, included in profit.
  Statutory idea: shipping profit is replaced by a deemed profit computed from the ships' net tonnage, or exempt. subsumes: `{}`
* **`netTonnage`** (company, count, class asset-attribute, substitutes_for null; unit net tons (operated all year)): net tonnage of the qualifying ships the company operates in the year (365 operating days); giving it elects the tonnage regime where it is elective.
  Statutory idea: the deemed profit of the tonnage regime is a daily amount per net ton by tonnage bands. subsumes: `{}`
* **`groupLossClaimed`** (company, amount, class deduction, substitutes_for "lossesForward"; unit local currency / year): loss of the year of another group company surrendered to, or consolidated with, this company's profit; read with groupStakeBp.
  Statutory idea: losses of one group company are set against the profit of another when the ownership link meets the statute's threshold. subsumes: `{}`
* **`groupStakeBp`** (company, bp, class entity-status, substitutes_for null; unit bp): the ownership link between this company and the loss company (the parent's direct and indirect holding in the subsidiary, or their common owner's lower holding).
  Statutory idea: group relief and consolidation need a minimum common ownership (50 %, 66 %, 75 %, 80 %, 90 %, 95 % or 100 %). subsumes: `{}`
* **`incentiveYear`** (company, count, class regime-election, substitutes_for null; unit year of the incentive period (1 = first)): the year of a statutory tax holiday the company holds (pioneer or incentive status granted under the statute), counted from its first year.
  Statutory idea: profits are exempt or reduced for a fixed number of years after a qualifying start. subsumes: `{"pioneerYear": true}`
* **`rdSpend`** (company, amount, class deduction, substitutes_for null; unit local currency / year): qualifying research and development expenditure of the year, deducted as an expense in profit.
  Statutory idea: R&D expenditure earns an additional deduction or a tax credit. subsumes: `{"rdExpenditure": true, "rdCosts": true}`
* **`ringFencedLoss`** (company, amount, class deduction, substitutes_for null; unit local currency / year): loss of the year of another licence area, project or mineral operation of the company, not included in profit; a statute without ring-fencing deducts it, one with ring-fencing does not.
  Statutory idea: losses of one ring-fenced activity are not set against the profit of another. subsumes: `{"otherAreaLoss": true}`
* **`turnoverRegime`** (company, flag, class regime-election, substitutes_for null; unit None): the company opts for (or falls under) the statute's turnover-based regime for small companies; applies only within its turnover and other limits.
  Statutory idea: small companies pay a tax on turnover (or presumed profit) instead of the profit tax. subsumes: `{"lucroPresumido": true}`
* **`distributedBp`** (company, bp, class entity-status, substitutes_for null; unit bp): share of the year's distributable profit paid out as dividends within the statute's period, read for a property investment company (entityKind reit or company flag reit).
  Statutory idea: a property investment company is exempt, or deducts its distributions, when it distributes at least the statute's share of its profit. subsumes: `{}`
* **`patronageRefunds`** (company, amount, class transfer, substitutes_for "dividendsPaid"; unit local currency / year): refunds paid by a cooperative (entityKind cooperative or company flag cooperative) to its members in proportion to their business with it, out of the year's profit.
  Statutory idea: a cooperative deducts refunds paid to members in proportion to their dealings. subsumes: `{}`
* **`shareholderLoans`** (company, amount, class transfer, substitutes_for "dividendsPaid"; unit local currency): loans by the company to its individual shareholders (participators) and their associates outstanding at the date the statute tests; read with shareholderLoanRateBp.
  Statutory idea: a loan by a closely held company to its shareholder is taxed at the company (a tax on the loan or a deemed interest). subsumes: `{}`
* **`shareholderLoanRateBp`** (company, bp, class asset-attribute, substitutes_for null; unit bp a year): interest rate the shareholder pays on shareholderLoans; absent: 0.
  Statutory idea: the deemed interest on a loan to a shareholder is the statutory rate less the rate charged. subsumes: `{}`
* **`charitableDonations`** (company, amount, class deduction, substitutes_for null; unit local currency / year): donations of the year by the company to qualifying public-benefit bodies, deducted as an expense in profit.
  Statutory idea: corporate donations are deductible within caps (a share of income or turnover, or an amount), deductible with an uplift, or give a credit. subsumes: `{}`

Subsumed keys keep working: the models that read them are unchanged, and where such a model implements the
statute, the concept key is passed to it (`alias`: JP ipRegimeIncome/ipNexusBp -> qualifyingIpIncome/nexusBp, AU rdSpend ->
rdExpenditure, GH ringFencedLoss -> otherAreaLoss, BR turnoverRegime -> company flag lucroPresumido).

## 2. Inventory: the allowed keys of the company, entity and flow records

| key | record | type | read_by | concept |
|---|---|---|---|---|
| `accruedNotEconomicallyPerformed` | company | amount | US | single-model statute detail (no shared concept found) |
| `addBacks` | company | amount | kernel | shared already (kernel or composer input) |
| `aircraftLessor` | company | flag | HK | single-model statute detail (no shared concept found) |
| `amortizableIntangiblesCost` | company | amount | US | single-model statute detail (no shared concept found) |
| `applied` | company | amount | IN | single-model statute detail (no shared concept found) |
| `apportionmentElection` | company | enum | US | single-model statute detail (no shared concept found) |
| `armsLength` | company | flag | CA | single-model statute detail (no shared concept found) |
| `assets` | company | amount | kernel | shared already (kernel or composer input) |
| `buybackCapitalLoss` | company | amount | JP | single-model statute detail (no shared concept found) |
| `buybackDeemedDividend` | company | amount | JP | single-model statute detail (no shared concept found) |
| `caUi` | company | amount | US | single-model statute detail (no shared concept found) |
| `cfcDividends` | company | amount | US | single-model statute detail (no shared concept found) |
| `cfcLoansShortTerm` | company | amount | US | single-model statute detail (no shared concept found) |
| `cfcTestedForeignTaxes` | company | amount | US | single-model statute detail (no shared concept found) |
| `cfcTestedIncome` | company | amount | US | single-model statute detail (no shared concept found) |
| `connectedCompanyClaims` | company | flag | UK | single-model statute detail (no shared concept found) |
| `contractProfitDeferred` | company | amount | AU | single-model statute detail (no shared concept found) |
| `contractProfitOnCompletion` | company | amount | AU | single-model statute detail (no shared concept found) |
| `correspondingInclusionAbroad` | company | flag | NL | single-model statute detail (no shared concept found) |
| `couponRuleBefore2022` | company | flag | CA | dated-law switch (CXX: lawAsOf) |
| `couponStrippingArrangement` | company | flag | CA | single-model statute detail (no shared concept found) |
| `coveredEmployeeCompensation` | company | amount | US | single-model statute detail (no shared concept found) |
| `coveredEmployees` | company | count | US | single-model statute detail (no shared concept found) |
| `deductionEligibleIncome` | company | amount | US | single-model statute detail (no shared concept found) |
| `deemedInterestDeduction` | company | amount | NL | single-model statute detail (no shared concept found) |
| `discCombinedTaxableIncome` | company | amount | US | single-model statute detail (no shared concept found) |
| `discCommissionPaid` | company | amount | US | single-model statute detail (no shared concept found) |
| `dividendRulesBefore2019` | company | flag | CA | dated-law switch (CXX: lawAsOf) |
| `dividendsPaid` | company | amount | kernel | shared already (kernel or composer input) |
| `dividendsReceived` | company | amount | kernel | shared already (kernel or composer input) |
| `donatedToTrusts` | company | amount | IN | single-model statute detail (no shared concept found) |
| `ebitda` | company | amount | kernel | shared already (kernel or composer input) |
| `economicSubstance` | company | flag | HK | single-model statute detail (no shared concept found) |
| `employees` | company | count | kernel | shared already (kernel or composer input) |
| `employmentAllowanceClaim` | company | flag | UK | single-model statute detail (no shared concept found) |
| `equalisationReserve` | company | amount | LU | single-model statute detail (no shared concept found) |
| `equity` | company | amount | kernel | shared already (kernel or composer input) |
| `etiEmployees` | company | count | ZA | single-model statute detail (no shared concept found) |
| `etiMonthlyRemuneration` | company | amount | ZA | single-model statute detail (no shared concept found) |
| `exemptIncome` | company | amount | kernel | shared already (kernel or composer input) |
| `exemptShareBp` | company | bp | kernel | shared already (kernel or composer input) |
| `fastPayPreferredDividends` | company | amount | US | single-model statute detail (no shared concept found) |
| `flags` | company | enum | kernel | shared already (kernel or composer input) |
| `flavorProofGallons` | company | count | US | single-model statute detail (no shared concept found) |
| `foreignDerivedDeductionEligibleIncome` | company | amount | US | single-model statute detail (no shared concept found) |
| `foreignGroupLosses` | company | amount | AT | single-model statute detail (no shared concept found) |
| `foreignMembersBp` | company | bp | AU | single-model statute detail (no shared concept found) |
| `foreignPassiveReceived` | company | amount | HK | single-model statute detail (no shared concept found) |
| `foreignSourceProfit` | company | amount | HK | single-model statute detail (no shared concept found) |
| `goodwillRuleBefore2015` | company | flag | BR | dated-law switch (CXX: lawAsOf) |
| `holdingDaysAroundDividend` | company | count | DE | single-model statute detail (no shared concept found) |
| `icmsCredits` | company | amount | BR | single-model statute detail (no shared concept found) |
| `icmsSales` | company | amount | BR | single-model statute detail (no shared concept found) |
| `icmsState` | company | enum | BR | single-model statute detail (no shared concept found) |
| `inKindRedemptions` | company | flag | US | single-model statute detail (no shared concept found) |
| `inputs.good` | company | enum | kernel | shared already (kernel or composer input) |
| `inputs.net` | company | amount | kernel | shared already (kernel or composer input) |
| `insurancePremium` | company | amount | JP | single-model statute detail (no shared concept found) |
| `integratedGroup` | company | amount | MX | single-model statute detail (no shared concept found) |
| `interCorporateDividends` | company | amount | CA | single-model statute detail (no shared concept found) |
| `interestExpense` | company | amount | kernel | shared already (kernel or composer input) |
| `ivaFixedAssetCredit` | company | amount | CL | single-model statute detail (no shared concept found) |
| `kapEStCertificateOnly` | company | flag | DE | single-model statute detail (no shared concept found) |
| `kapEStWithheld` | company | amount | DE | single-model statute detail (no shared concept found) |
| `leaseRentals` | company | amount | HK | single-model statute detail (no shared concept found) |
| `leasingProfit` | company | amount | HK | single-model statute detail (no shared concept found) |
| `liquidatingDistributions` | company | amount | US | single-model statute detail (no shared concept found) |
| `liquidationFromReitOrRic` | company | amount | US | single-model statute detail (no shared concept found) |
| `lossesForward` | company | amount | kernel | shared already (kernel or composer input) |
| `lucroPresumido` | company | flag | BR | subsumed by `turnoverRegime` |
| `mergerGoodwill` | company | amount | BR | single-model statute detail (no shared concept found) |
| `minValueRiskBp` | company | bp | DE | single-model statute detail (no shared concept found) |
| `mineralMarketValue` | company | amount | ZM | single-model statute detail (no shared concept found) |
| `mineralSales` | company | amount | ZM | single-model statute detail (no shared concept found) |
| `modifiedEquity` | company | amount | LI | single-model statute detail (no shared concept found) |
| `muslimOwnershipBp` | company | bp | kernel | shared already (kernel or composer input) |
| `ncmiShareBp` | company | bp | AU | single-model statute detail (no shared concept found) |
| `nexusBp` | company | bp | JP | subsumed by `ipNexusBp` |
| `optionExerciseSpread` | company | amount | US | single-model statute detail (no shared concept found) |
| `otherAreaLoss` | company | amount | GH | subsumed by `ringFencedLoss` |
| `ownerKind` | company | enum | IR | single-model statute detail (no shared concept found) |
| `participationBp` | company | bp | kernel | shared already (kernel or composer input) |
| `participationGain` | company | amount | TR | subsumed by `shareGain` |
| `paymentsAbroad.amount` | company | amount | kernel | shared already (kernel or composer input) |
| `paymentsAbroad.euEea` | company | flag | kernel | shared already (kernel or composer input) |
| `paymentsAbroad.kind` | company | enum | kernel | shared already (kernel or composer input) |
| `paymentsAbroad.lowTax` | company | flag | kernel | shared already (kernel or composer input) |
| `paymentsAbroad.nonCooperative` | company | flag | kernel | shared already (kernel or composer input) |
| `paymentsAbroad.recipientState` | company | enum | kernel | shared already (kernel or composer input) |
| `paymentsAbroad.stakeBp` | company | bp | kernel | shared already (kernel or composer input) |
| `paymentsAbroad.toCompany` | company | flag | kernel | shared already (kernel or composer input) |
| `paymentsAbroad.treaty` | company | flag | kernel | shared already (kernel or composer input) |
| `payroll` | company | amount | kernel | shared already (kernel or composer input) |
| `payrollCalifornia` | company | amount | US | single-model statute detail (no shared concept found) |
| `payrollEverywhere` | company | amount | US | single-model statute detail (no shared concept found) |
| `peakSurrenderBp` | company | bp | JP | single-model statute detail (no shared concept found) |
| `performanceBasedCompensation` | company | amount | US | single-model statute detail (no shared concept found) |
| `personnelSubcontracting` | company | amount | MX | single-model statute detail (no shared concept found) |
| `pioneer` | company | flag | NG | single-model statute detail (no shared concept found) |
| `pioneerYear` | company | count | NG | subsumed by `incentiveYear` |
| `planAcquisitionBp` | company | bp | US | single-model statute detail (no shared concept found) |
| `pre2012CumExRule` | company | flag | DE | dated-law switch (CXX: lawAsOf) |
| `pre2016CumCumRule` | company | flag | DE | dated-law switch (CXX: lawAsOf) |
| `pre2017IntangibleCap` | company | flag | IE | dated-law switch (CXX: lawAsOf) |
| `pre2022InformalCapitalRule` | company | flag | NL | dated-law switch (CXX: lawAsOf) |
| `preferenceDividends` | company | amount | ZA | single-model statute detail (no shared concept found) |
| `presumidoActivity` | company | enum | BR | single-model statute detail (no shared concept found) |
| `profit` | company | amount | kernel | shared already (kernel or composer input) |
| `propertyCalifornia` | company | amount | US | single-model statute detail (no shared concept found) |
| `propertyEverywhere` | company | amount | US | single-model statute detail (no shared concept found) |
| `propertyGainPre2023` | company | amount | TR | single-model statute detail (no shared concept found) |
| `provisionForFines` | company | amount | UK | single-model statute detail (no shared concept found) |
| `provisionMeetsGaap` | company | flag | UK | single-model statute detail (no shared concept found) |
| `ptetElected` | company | flag | US | single-model statute detail (no shared concept found) |
| `ptuAvgPriorYears` | company | amount | MX | single-model statute detail (no shared concept found) |
| `publiclyTraded` | company | flag | US | single-model statute detail (no shared concept found) |
| `qualifiedExportReceipts` | company | amount | US | single-model statute detail (no shared concept found) |
| `qualifyingIncomeBp` | company | bp | US | single-model statute detail (no shared concept found) |
| `qualifyingIpIncome` | company | amount | JP | subsumed by `ipRegimeIncome` |
| `qualifyingPurpose` | company | flag | ZA | single-model statute detail (no shared concept found) |
| `rdExpenditure` | company | amount | AU | subsumed by `rdSpend` |
| `redemptionGains` | company | amount | US | single-model statute detail (no shared concept found) |
| `reinsurancePremiumsToForeign` | company | amount | US | single-model statute detail (no shared concept found) |
| `relevantTradeIncome` | company | amount | IE | single-model statute detail (no shared concept found) |
| `remitsTax` | company | flag | BR | single-model statute detail (no shared concept found) |
| `residentialRentalBuilding` | company | flag | JP | single-model statute detail (no shared concept found) |
| `riskClass` | company | enum | kernel | shared already (kernel or composer input) |
| `royaltyRateBp` | company | bp | ZM | single-model statute detail (no shared concept found) |
| `sales.export` | company | flag | kernel | shared already (kernel or composer input) |
| `sales.good` | company | enum | kernel | shared already (kernel or composer input) |
| `sales.net` | company | amount | kernel | shared already (kernel or composer input) |
| `sbdRulesBefore2016` | company | flag | CA | dated-law switch (CXX: lawAsOf) |
| `secondHandFromUnregistered` | company | flag | AU | single-model statute detail (no shared concept found) |
| `section197MonthsInYear` | company | count | US | single-model statute detail (no shared concept found) |
| `section956Amount` | company | amount | US | single-model statute detail (no shared concept found) |
| `sector` | company | enum | kernel | shared already (kernel or composer input) |
| `skaRulesBefore2014` | company | flag | PL | dated-law switch (CXX: lawAsOf) |
| `specifiedIntangibleAllowance` | company | amount | IE | single-model statute detail (no shared concept found) |
| `specifiedPartnershipIncome` | company | amount | CA | single-model statute detail (no shared concept found) |
| `spinoffBuiltInGain` | company | amount | US | single-model statute detail (no shared concept found) |
| `spiritsProofGallons` | company | count | US | single-model statute detail (no shared concept found) |
| `spiritsTotalProofGallons` | company | count | US | single-model statute detail (no shared concept found) |
| `stockCompBookExpense` | company | amount | US | single-model statute detail (no shared concept found) |
| `taxExemptUseLeaseDeductions` | company | amount | US | single-model statute detail (no shared concept found) |
| `taxExemptUseLeaseIncome` | company | amount | US | single-model statute detail (no shared concept found) |
| `tenEightPolicyInterest` | company | amount | CA | single-model statute detail (no shared concept found) |
| `tenEightRuleBefore2014` | company | flag | CA | dated-law switch (CXX: lawAsOf) |
| `thirdPartyBacked` | company | flag | ZA | single-model statute detail (no shared concept found) |
| `totalExpenses` | company | amount | AU | single-model statute detail (no shared concept found) |
| `turnover` | company | amount | kernel | shared already (kernel or composer input) |
| `txFranchise` | company | amount | US | single-model statute detail (no shared concept found) |
| `undistributedProfit` | company | amount | ES | single-model statute detail (no shared concept found) |
| `unrelatedBusinessTaxableIncome` | company | amount | US | single-model statute detail (no shared concept found) |
| `whollyOwnedGroup` | company | flag | JP | single-model statute detail (no shared concept found) |
| `wineRebateShareBp` | company | bp | AU | single-model statute detail (no shared concept found) |
| `wineWholesaleValue` | company | amount | AU | single-model statute detail (no shared concept found) |
| `zakatBase` | company | amount | kernel | shared already (kernel or composer input) |
| `zakatShareBp` | company | bp | kernel | shared already (kernel or composer input) |
| `branch` | entity | enum | composer | shared already (kernel or composer input) |
| `capital` | entity | amount | composer | shared already (kernel or composer input) |
| `company` | entity | enum | composer | shared already (kernel or composer input) |
| `controlFunctions` | entity | flag | composer | shared already (kernel or composer input) |
| `distributedToBeneficiaries` | entity | amount | CA | single-model statute detail (no shared concept found) |
| `entityKind` | entity | enum | US | single-model statute detail (no shared concept found) |
| `globe.payroll` | entity | amount | composer | shared already (kernel or composer input) |
| `incorporated` | entity | date | composer | shared already (kernel or composer input) |
| `incorporatedIn` | entity | enum | composer | shared already (kernel or composer input) |
| `inversion.formerOwnersBp` | entity | bp | composer | shared already (kernel or composer input) |
| `levy` | entity | amount | composer | shared already (kernel or composer input) |
| `managedIn` | entity | enum | composer | shared already (kernel or composer input) |
| `owners.shareBp` | entity | bp | composer | shared already (kernel or composer input) |
| `passiveIncome` | entity | amount | composer | shared already (kernel or composer input) |
| `presence.profit` | entity | amount | composer | shared already (kernel or composer input) |
| `rdCosts` | entity | amount | composer | subsumed by `rdSpend` |
| `rdReimbursed` | entity | amount | composer | shared already (kernel or composer input) |
| `reit` | entity | enum | composer | shared already (kernel or composer input) |
| `remitted` | entity | amount | composer | shared already (kernel or composer input) |
| `structuredArrangement` | entity | flag | composer | shared already (kernel or composer input) |
| `substance.employees` | entity | count | composer | shared already (kernel or composer input) |
| `trustDeemedDisposition` | entity | amount | CA | single-model statute detail (no shared concept found) |
| `asset.acquired` | flow | date | composer | shared already (kernel or composer input) |
| `asset.issuerCountry` | flow | enum | composer | shared already (kernel or composer input) |
| `character` | flow | enum | composer | shared already (kernel or composer input) |
| `commission` | flow | amount | composer | shared already (kernel or composer input) |
| `earnedYear` | flow | count | composer | shared already (kernel or composer input) |
| `profitShare` | flow | amount | composer | shared already (kernel or composer input) |
| `remittedYear` | flow | count | composer | shared already (kernel or composer input) |
| `sale` | flow | amount | composer | shared already (kernel or composer input) |
| `supply` | flow | amount | composer | shared already (kernel or composer input) |
| `supplyKind` | flow | enum | composer | shared already (kernel or composer input) |

Counts: single-model statute detail (no shared concept found): 109; shared already (kernel or composer input): 63; dated-law switch (CXX: lawAsOf): 10; subsumed by: 8

## 3. Survey and wiring (countries with the rule, provision cited; wired = built, compat byte-identical, evidence pair)

### Participation exemption: holding period and cost (`participationHeldDays`, `participationCost`): 31 wired of 31
Dev entries served: LC-004, LB-035, LB-036, LA-109, GX-019.

* AE: Federal Decree-Law 47/2022 art. 23 (participation exemption: at least 5 % or acquisition cost of at least AED 4 million, held at least 12 months); Federal Decree-Law 47/2022 art. 23 (gains on a participating interest of at least 5 % or AED 4 million held 12 months)
* BE: CIR 92 art. 202 § 1-2 and art. 203 (revenus définitivement taxés: at least 10 % or acquisition value of at least EUR 2.5 million, held at least one year in full ownership; 100 % deduction); CIR 92 art. 192 § 1 (gains on shares exempt when the art. 202 § 2 participation and one-year holding conditions are met)
* CA: ITA s. 38 (a) (taxable capital gain: one half of the gain)
* CH: DBG art. 69-70 (Beteiligungsabzug: at least 10 % or a value of at least CHF 1 million; tax reduced in proportion to the net participation income); DBG art. 70 (4) b (gains on at least 10 % held at least one year)
* CY: Income Tax Law 2002 art. 8 (22) (gains on titles exempt)
* CZ: ZDP § 19 (1) (ze), (3) (mateřská společnost: at least 10 % for at least 12 months); ZDP § 19 (1) (zi) (gains on a holding meeting the § 19 (3) conditions: at least 10 % for 12 months)
* DE: KStG § 8b (2), (3) S. 1 (gains on shares exempt; 5 % treated as non-deductible expenses)
* DK: ABL § 8 (1) with § 4 A (datterselskabsaktier: at least 10 %; gains exempt)
* ES: LIS art. 21.1 (at least 5 % held at least one year); art. 21.10 (5 % of the dividend taxed as management expenses); LIS art. 21.3 and 21.10 (gains on holdings meeting art. 21.1: 95 % exempt)
* FI: EVL 6 b § (at least 10 % of the capital held at least one year as fixed assets; not shares in a real estate company)
* FR: CGI art. 145 (régime mère-fille: at least 5 % held at least two years) and art. 216 I (quote-part de frais et charges 5 %); CGI art. 219 I a quinquies (titres de participation held at least two years: net gain taxed at 0 %, a quote-part of 12 % of the gross gain taxed)
* GR: ν. 4172/2013 art. 48 (1) (dividends from at least 10 % held at least 24 months exempt); ν. 4172/2013 art. 48A (gains on at least 10 % held at least 24 months exempt)
* IE: TCA 1997 s. 626B (holding of at least 5 % held for 12 months in the two years before the disposal)
* IT: TUIR art. 87 (participation exemption: shares held without interruption from the first day of the twelfth month before the sale and booked as financial fixed assets: 95 % exempt)
* JP: 法人税法23条 (1), (4)-(7) (完全子法人株式等 100 % all year: 100 %; 関連法人株式等 over one third held six months: 100 %; その他 50 %; 非支配目的株式等 at most 5 %: 20 %)
* KR: 법인세법 18조의2 (1) (수입배당금 익금불산입: 50 % 이상 100 %, 20 % 이상 80 %, 미만 30 %), (2) (shares acquired within three months before the record date excluded)
* LT: Pelno mokesčio įstatymas 33 str. 2 d. (dividends from a holding of at least 10 % held at least 12 months not taxed)
* LU: LIR art. 166 (1)-(2) (participation of at least 10 % or acquisition price of at least EUR 1.2 million, held at least 12 months); LIR art. 166 (9) and Grand-Ducal Regulation of 21 December 2001 art. 1 (gains on a participation of at least 10 % or acquisition price of at least EUR 6 million, held at least 12 months)
* MT: Income Tax Act art. 12 (1) (u) and art. 2 (participating holding of at least 5 %: gains exempt)
* NL: Wet Vpb 1969 art. 13 lid 1-2 (deelnemingsvrijstelling: deelneming van ten minste 5 % van het nominaal gestorte kapitaal; geen bezitsduur); Wet Vpb 1969 art. 13 lid 1-2 (deelnemingsvrijstelling, ook voor vervreemdingsvoordelen; deelneming van ten minste 5 %)
* NO: sktl. § 2-38 (1) a, (2) a (fritaksmetoden: gains on shares exempt)
* PL: ustawa o CIT art. 22 ust. 4 (dividends from a company in which the recipient holds at least 10 % for two years exempt)
* PT: CIRC art. 51 (1) (dividends from a holding of at least 10 % held for one year excluded); CIRC art. 51-C (1) (gains on holdings meeting the art. 51 conditions not taxed)
* RU: НК РФ ст. 284 п. 3 пп. 1 (0 % on dividends from at least 50 % held at least 365 days)
* SE: IL 25 a kap. 5 § with 24 kap. 13-14 §§ (näringsbetingade andelar: unlisted shares held as capital assets; gains exempt)
* SG: ITA 1947 s. 13W (gains on ordinary shares of at least 20 % held for at least 24 months not taxable)
* SI: ZDDPO-2 art. 25 (50 % of gains on holdings of at least 8 % held at least six months)
* SK: ZDP § 13c (gains on shares of at least 10 % held at least 24 months exempt)
* TH: Revenue Code s. 65 bis (10) (dividends from Thai companies: all exempt with at least 25 % held, half otherwise; shares held three months before and three months after)
* TR: KVK art. 5 (1) (e) (75 % of gains on participation shares held at least two years exempt)
* UK: TCGA 1992 Sch. 7AC paras 1, 7, 8 (substantial shareholding of at least 10 % held for a continuous 12 months in the six years before the disposal)

### Participation exemption: gains on shares (`shareGain`): 25 wired of 25
Dev entries served: GX-032, LC-004, LC-016, GA-010, GX-019.

* AE: Federal Decree-Law 47/2022 art. 23 (gains on a participating interest of at least 5 % or AED 4 million held 12 months)
* BE: CIR 92 art. 192 § 1 (gains on shares exempt when the art. 202 § 2 participation and one-year holding conditions are met)
* CA: ITA s. 38 (a) (taxable capital gain: one half of the gain)
* CH: DBG art. 70 (4) b (gains on at least 10 % held at least one year)
* CY: Income Tax Law 2002 art. 8 (22) (gains on titles exempt)
* CZ: ZDP § 19 (1) (zi) (gains on a holding meeting the § 19 (3) conditions: at least 10 % for 12 months)
* DE: KStG § 8b (2), (3) S. 1 (gains on shares exempt; 5 % treated as non-deductible expenses)
* DK: ABL § 8 (1) with § 4 A (datterselskabsaktier: at least 10 %; gains exempt)
* ES: LIS art. 21.3 and 21.10 (gains on holdings meeting art. 21.1: 95 % exempt)
* FI: EVL 6 b § (at least 10 % of the capital held at least one year as fixed assets; not shares in a real estate company)
* FR: CGI art. 219 I a quinquies (titres de participation held at least two years: net gain taxed at 0 %, a quote-part of 12 % of the gross gain taxed)
* GR: ν. 4172/2013 art. 48A (gains on at least 10 % held at least 24 months exempt)
* IE: TCA 1997 s. 626B (holding of at least 5 % held for 12 months in the two years before the disposal)
* IT: TUIR art. 87 (participation exemption: shares held without interruption from the first day of the twelfth month before the sale and booked as financial fixed assets: 95 % exempt)
* LU: LIR art. 166 (9) and Grand-Ducal Regulation of 21 December 2001 art. 1 (gains on a participation of at least 10 % or acquisition price of at least EUR 6 million, held at least 12 months)
* MT: Income Tax Act art. 12 (1) (u) and art. 2 (participating holding of at least 5 %: gains exempt)
* NL: Wet Vpb 1969 art. 13 lid 1-2 (deelnemingsvrijstelling, ook voor vervreemdingsvoordelen; deelneming van ten minste 5 %)
* NO: sktl. § 2-38 (1) a, (2) a (fritaksmetoden: gains on shares exempt)
* PT: CIRC art. 51-C (1) (gains on holdings meeting the art. 51 conditions not taxed)
* SE: IL 25 a kap. 5 § with 24 kap. 13-14 §§ (näringsbetingade andelar: unlisted shares held as capital assets; gains exempt)
* SG: ITA 1947 s. 13W (gains on ordinary shares of at least 20 % held for at least 24 months not taxable)
* SI: ZDDPO-2 art. 25 (50 % of gains on holdings of at least 8 % held at least six months)
* SK: ZDP § 13c (gains on shares of at least 10 % held at least 24 months exempt)
* TR: KVK art. 5 (1) (e) (75 % of gains on participation shares held at least two years exempt)
* UK: TCGA 1992 Sch. 7AC paras 1, 7, 8 (substantial shareholding of at least 10 % held for a continuous 12 months in the six years before the disposal)

### IP regime (`ipRegimeIncome`, `ipNexusBp`): 16 wired of 16
Dev entries served: LC-012.

* BE: CIR 92 art. 205/1-205/4 (déduction pour revenus d'innovation: 85 % of the net innovation income times the nexus fraction)
* CN: 企业所得税法 27条 (4), 实施条例 90条 (technology transfer income: first CNY 5 million exempt, the excess halved)
* CY: Income Tax Law 2002 art. 9 (1) (l) (80 % of the qualifying profit times the nexus fraction deducted)
* ES: LIS art. 23 (income from patents and software reduced by 60 %, times the nexus ratio)
* FR: CGI art. 238 (net income from patents and software taxed at 10 % instead of the 25 % rate of art. 219 I, times the nexus ratio)
* IE: TCA 1997 s. 769I (knowledge development box: 20 % of the qualifying profits deducted, an effective 10 %)
* IL: Law for the Encouragement of Capital Investments 1959 s. 51 (preferred technology income taxed at 12 % instead of 23 %)
* JP: read as the model's own input (alias)
* LU: LIR art. 50ter (80 % of the net income from qualifying IP assets, times the nexus ratio, exempt)
* MT: Patent Box Regime (Deduction) Rules 2019 (L.N. 208 of 2019) (95 % of the qualifying IP income times the nexus fraction deducted)
* NL: Wet Vpb 1969 art. 12b (innovatiebox: voordelen slechts in aanmerking genomen tot 9/25,8 deel; tarief art. 22 lid 1 25,8 %); art. 12ba-12bb (nexus: kwalificerende voortbrengingskosten x 1,3 / totale voortbrengingskosten)
* PL: ustawa o CIT art. 24d (IP box: 5 % instead of 19 % on qualified IP income, times the nexus ratio)
* PT: CIRC art. 50-A (85 % of income from patents and other industrial property excluded, times the nexus ratio)
* SK: ZDP § 13a (50 % of income from patents, utility models and software exempt)
* TR: KVK art. 5/B (50 % of income from qualifying inventions exempt)
* UK: CTA 2010 Part 8A s. 357A (patent box: deduction of relevant IP profits x (main rate 25 % - 10 %)/main rate; nexus fraction s. 357BLB)

### Tonnage regime (`shippingProfit`, `netTonnage`): 12 wired of 12
Dev entries served: LC-014.

* DE: EStG § 5a (1) with KStG § 8 (1) (Gewinn je 100 Nettotonnen und Tag: EUR 0,92 bis 1 000; 0,69 bis 10 000; 0,46 bis 25 000; 0,23 darüber)
* ES: LIS art. 114.1 (importe diario por cada 100 toneladas netas: EUR 0,90 hasta 1 000; 0,70 hasta 10 000; 0,40 hasta 25 000; 0,20 desde 25 001)
* FR: CGI art. 209-0 B II (taxable income per day per 100 tonneaux nets: EUR 0,93 to 1 000; 0,71 to 10 000; 0,39 to 25 000; 0,20 above)
* IE: TCA 1997 s. 697C (EUR 1.00 per 100 net tons a day to 1 000; 0.75 to 10 000; 0.50 to 25 000; 0.25 above)
* IN: Income-tax Act 1961 s. 115VG (3) (Rs 70 per 100 tons a day to 1 000; 46 to 10 000; 32 to 25 000; 18 above)
* IT: TUIR art. 155-156 (reddito giornaliero per tonnellata di stazza netta: EUR 0,0090 fino a 1 000; 0,0070 fino a 10 000; 0,0040 fino a 25 000; 0,0020 oltre)
* KR: 조세특례제한법 104조의10 (해운소득 과세표준: 톤당 운항일 1일당 1 000톤 이하 14원, 10 000톤 이하 11원, 25 000톤 이하 7원, 초과 4원)
* NL: Wet Vpb 1969 art. 8 lid 1 with Wet IB 2001 art. 3.22-3.23 (winst uit zeescheepvaart per dag per 1000 nettoton: EUR 9,08 tot 1000; 6,81 tot 10 000; 4,54 tot 25 000; 2,27 tot 50 000; 0,50 daarboven)
* SG: ITA 1947 s. 13A (income from the operation of Singapore-registered ships exempt)
* UK: FA 2000 Sch. 22 para. 5 (profits per 100 net tons a day: GBP 0.60 to 1 000; 0.45 to 10 000; 0.30 to 25 000; 0.15 above)
* US: IRC §§ 1352-1353 (notional shipping income: 40 cents per 100 net tons a day up to 25 000, 20 cents above)
* ZA: Income Tax Act s. 12Q (2) (income from international shipping of an international shipping company exempt)

### Group loss relief and consolidation (`groupLossClaimed`, `groupStakeBp`): 27 wired of 27
Dev entries served: GA-032, GN-020, GX-040.

* AT: KStG § 9 (4) (Gruppenbesteuerung: more than 50 % of capital and votes)
* AU: ITAA 1997 s. 703-15 (consolidated group: 100 % owned)
* BE: CIR 92 art. 205/5 (contribution de groupe: at least 90 % held without interruption for five years)
* CY: Income Tax Law 2002 art. 13 (8)-(9) (group relief: 75 %)
* DE: KStG § 14 (1) Nr. 1, 3 (Organschaft: majority of the voting rights from the start of the year; profit transfer agreement for five years)
* DK: SEL § 31 (sambeskatning: control, more than 50 % of the votes)
* ES: LIS art. 58.2 (grupo fiscal: at least 75 % held; 70 % for listed companies)
* FI: Konserniavustuslaki 825/1986 3 § (at least 90 % owned)
* FR: CGI art. 223 A (intégration fiscale: at least 95 % of the capital)
* IE: TCA 1997 ss. 411, 420A (group relief: 75 % subsidiary)
* IT: TUIR art. 117 (consolidato nazionale: control of more than 50 %)
* JP: 法人税法64条の5 (グループ通算制度: 100 % group)
* KR: 법인세법 76조의8 (연결납세방식: 100 % owned)
* LU: LIR art. 164bis (intégration fiscale: at least 95 % of the capital)
* MT: Group Relief Rules made under the Income Tax Act (group companies: more than 50 % owned)
* MY: ITA 1967 s. 44A (group relief: at least 70 % of the paid-up capital; up to 70 % of the adjusted loss surrendered)
* NL: Wet Vpb 1969 art. 15 lid 1 (fiscale eenheid: ten minste 95 % van de aandelen)
* NO: sktl. §§ 10-2 til 10-4 (konsernbidrag: more than 90 % of the shares and votes)
* NZ: Income Tax Act 2007 s. IC 5 (loss offset: 66 % common ownership)
* PL: ustawa o CIT art. 1a (podatkowa grupa kapitałowa: at least 75 %)
* PT: CIRC art. 69 (regime especial de tributação dos grupos de sociedades: at least 75 % of the capital)
* RO: Codul fiscal art. 42^1 (grup fiscal: at least 75 % held for one year)
* SE: IL 35 kap. 2-3 §§ (koncernbidrag: subsidiary owned more than 90 %)
* SG: ITA 1947 s. 37C (group relief: 75 %)
* TW: 企業併購法 40條 (連結申報: at least 90 % held for 12 months)
* UK: CTA 2010 ss. 99, 131, 151 (group relief between a company and its 75 % subsidiary)
* US: IRC § 1504 (a) (2) (affiliated group: 80 % of vote and value); § 1501 (consolidated return)

### Statutory tax holiday (`incentiveYear`): 5 wired of 5
Dev entries served: LC-008.

* CN: 企业所得税法 27条 (2), 实施条例 87条 (public infrastructure projects: three years exempt, three years halved, from the first year with operating income)
* MY: Promotion of Investments Act 1986 s. 7 (pioneer status: 70 % of the statutory income exempt for five years)
* NG: Industrial Development (Income Tax Relief) Act 1971 ss. 10-11 (pioneer period of three years, extendable by two; profits exempt)
* TH: Investment Promotion Act B.E. 2520 s. 31 (corporate income tax exemption on net profit for up to eight years by category)
* VN: Law on Corporate Income Tax 2008 art. 14; Decree 218/2013 art. 16 (1) (four years exempt and 50 % reduction for the next nine years)

### R&D additional deduction or credit (`rdSpend`): 21 wired of 21
Dev entries served: LC-033, LC-073, GE-030.

* AT: EStG § 108c (1)-(2) (14 % of research expenses, paid out)
* AU: read as the model's own input (alias)
* BR: Lei 11.196/2005 art. 19 (60 % of R&D expenditure excluded from the IRPJ and CSLL bases)
* CA: ITA s. 127 (5), (9) (SR&ED investment tax credit 15 %; 35 % refundable for CCPCs not modelled)
* CL: Ley 20.241 art. 1 (35 % of certified R&D expenditure as a credit; 15 000 UTM limit not modelled)
* CN: 企业所得税法 30条 (1), 实施条例 95条; 财政部 税务总局公告2023年第7号 (100 % additional deduction of R&D expenses)
* CN-HK: IRO s. 16B (enhanced deduction for domestic R&D, type B expenditure: 300 % of the first HKD 2 million and 200 % of the remainder)
* CZ: ZDP § 34 (4), §§ 34a-34e (odpočet na podporu výzkumu a vývoje: 100 % of the expenses; 110 % on the increase not modelled)
* DE: FZulG § 3 (5) (base at most EUR 10 million), § 4 (1) (25 %), § 10 (set off against the tax and paid out)
* ES: LIS art. 35.1 (25 % of R&D expenses; 42 % on the excess over the two-year average not modelled); art. 39.1 (credit within the tax)
* FR: CGI art. 244 quater B I (30 % of research expenditure up to EUR 100 million; 5 % above not modelled); art. 199 ter B (set off and refunded)
* IE: TCA 1997 s. 766 (30 % of qualifying expenditure; payable in instalments, s. 766C)
* IT: Legge 160/2019 art. 1 c. 203 (10 % of R&D expenditure, at most EUR 5 million; used in compensation)
* NO: sktl. § 16-40 (19 % of eligible costs; cost base at most NOK 25 million; paid out above the tax)
* NZ: Income Tax Act 2007 subpart LY (RDTI: 15 % of eligible expenditure)
* PL: ustawa o CIT art. 18d (ulga badawczo-rozwojowa: eligible costs deducted a second time, 100 %)
* PT: Código Fiscal do Investimento art. 38 (32,5 % of R&D expenses; incremental 50 % not modelled)
* RO: Codul fiscal art. 20 (1) a (additional 50 % deduction of eligible R&D expenses)
* TR: Law 5746 art. 3 (1) (R&D expenses deducted an additional 100 %)
* UK: CTA 2009 Part 13 Ch. 2 ss. 1042A-1042C (merged scheme: credit of 20 % of qualifying expenditure, taxable as a receipt, payable)
* ZA: Income Tax Act s. 11D (1) (additional 50 % deduction of R&D expenditure)

### Ring-fenced losses (`ringFencedLoss`): 1 wired of 1
Dev entries served: LC-021.

* GH: read as the model's own input (alias)

### Turnover-based small-company regime (`turnoverRegime`): 6 wired of 6
Dev entries served: LB-052.

* BR: read as the model's own input (alias)
* ID: PP 55/2022 art. 56-60 (0,5 % final tax on gross turnover up to IDR 4,8 billion; companies for three tax years)
* KE: Income Tax Act s. 12C (turnover tax of 1,5 % on gross turnover above KES 1 million and not above KES 25 million)
* PE: Ley del Impuesto a la Renta art. 117-118, 120 (RER: 1,5 % of net income; income up to S/ 525 000 a year)
* UA: ПКУ ст. 291.4 (3 група: дохід до 1167 мінімальних заробітних плат, 2025: 9 336 000 грн), ст. 293.3 (5 %)
* ZA: Income Tax Act s. 48-48C and Sixth Schedule (turnover up to R1 million: 0 % to R335 000, then 1 %, 2 %, 3 %)

### Property investment company regime (`distributedBp`): 13 wired of 13
Dev entries served: GW-011, GN-017, GX-027, LC-032.

* BG: ЗКПО чл. 175 (special purpose investment companies not taxed); ЗДСИЦ чл. 29 (at least 90 % distributed)
* BR: Lei 8.668/1993 art. 10 (FII: at least 95 % of profits distributed every six months; exempt)
* DE: REITG § 16 (1) (REIT-AG exempt from KSt and GewSt) and § 13 (1) (at least 90 % of the profit distributed)
* FR: CGI art. 208 C (SIIC: rental profit exempt; II: at least 95 % of the rental profit distributed)
* IE: TCA 1997 Part 25A ss. 705A-705R (REIT: property income exempt; at least 85 % of the property income distributed)
* IT: Legge 296/2006 art. 1 c. 119-123 (SIIQ: rental income exempt from IRES and IRAP; c. 123: at least 70 % of the rental profit distributed)
* JP: 租税特別措置法67条の15 (投資法人: dividends deducted when more than 90 % of the distributable profit is paid)
* KR: 법인세법 51조의2 (1) (REIT: dividends of at least 90 % of the distributable income deducted)
* MY: ITA 1967 s. 61A (1) (REIT exempt when at least 90 % of the total income is distributed)
* NL: Wet Vpb 1969 art. 28 (fiscale beleggingsinstelling: tarief 0 %; lid 2 onderdeel b: de voor uitdeling beschikbare winst binnen acht maanden uitgedeeld)
* PH: RA 9856 (REIT Act of 2009) s. 10 (dividends deducted when at least 90 % of the distributable income is distributed)
* UK: CTA 2010 s. 534 (profits of the property rental business exempt) and s. 530 (1) (at least 90 % distributed)
* ZA: Income Tax Act s. 25BB (2) (qualifying distributions of a REIT deducted)

### Cooperative refunds to members (`patronageRefunds`): 9 wired of 9
Dev entries served: none.

* AU: ITAA 1936 s. 120 (1) (co-operative company: rebates to shareholders deducted)
* CA: ITA s. 135 (1) (patronage payments deducted)
* DE: KStG § 22 (genossenschaftliche Rückvergütungen from business with members deducted)
* FR: CGI art. 214, 1, 9° (ristournes paid to members by cooperatives deducted)
* IT: DPR 601/1973 art. 12 (ristorni to members of cooperatives deducted)
* JP: 法人税法60条の2 (協同組合等の事業分量配当 deducted)
* NO: sktl. § 10-50 (1) (samvirkeforetak: etterbetaling to members deducted)
* SE: IL 39 kap. 22 § (ekonomisk förening: utdelning i förhållande till varuköp deducted)
* US: IRC § 1382 (b) (1) (patronage dividends deducted)

### Loans to shareholders (`shareholderLoans`, `shareholderLoanRateBp`): 3 wired of 3
Dev entries served: LC-026.

* IE: TCA 1997 s. 438 (loan by a close company to a participator: tax on the grossed-up amount at the standard rate 20 %, 25 % of the loan)
* KR: 법인세법 52조, 시행령 89조 (3) (가지급금 인정이자 at the 당좌대출이자율 4.6 %)
* UK: CTA 2010 s. 455 (33.75 % of a loan by a close company to a participator outstanding nine months after the year end; repaid: s. 458)

### Corporate donations (`charitableDonations`): 46 wired of 46
Dev entries served: LA-028, GJ-018.

* AR: Ley de Impuesto a las Ganancias art. 85 c) (donations up to 5 % of net income)
* AT: EStG § 4a (1) with KStG § 8 (1) (donations at most 10 % of the profit before the deduction)
* AU: ITAA 1997 s. 30-15 and s. 26-55 (gifts deductible, not creating a loss)
* BE: CIR 92 art. 200 (libéralités: at most 5 % of the taxable profit and EUR 500 000)
* BG: ЗКПО чл. 31 (1) (donations deductible up to 10 % of the positive accounting financial result)
* BR: Lei 9.249/1995 art. 13 § 2 III (donations up to 2 % of the operating profit)
* CA: ITA s. 110.1 (1) (a) (gifts up to 75 % of net income)
* CH: DBG art. 59 (1) c (donations at most 20 % of the net profit)
* CN: 企业所得税法 9条 (donations up to 12 % of the annual accounting profit)
* CN-HK: IRO s. 16D (approved charitable donations up to 35 % of assessable profits)
* CO: Estatuto Tributario art. 257, 258 (25 % of donations as a tax discount; discounts limited to 25 % of the tax)
* CZ: ZDP § 20 (8) (gifts at most 10 % of the reduced base)
* DE: KStG § 9 (1) Nr. 2 (donations at most 20 % of the income or 4 per mille of turnover plus wages and salaries)
* EG: Income Tax Law 91/2005 art. 23 (8) (donations up to 10 % of the annual net profit)
* ES: Ley 49/2002 art. 20.1 (40 % of donations; base at most 15 % of the taxable base; donations not deducted)
* FR: CGI art. 238 bis 1 (60 % of donations, within EUR 20 000 or 5 per mille of turnover when higher; donations not deducted)
* HR: Zakon o porezu na dobit čl. 7 (1) 12. (donations deductible up to 2 % of the prior year's revenue)
* ID: PP 93/2010 art. 3 (donations up to 5 % of the prior year's net income)
* IE: TCA 1997 s. 848A (relevant donations deducted as a trading expense)
* IL: Income Tax Ordinance s. 46 (companies: credit at the company rate on donations; base at most 30 % of taxable income)
* IT: D.Lgs. 117/2017 art. 83 c. 2 (donations to third-sector bodies deductible up to 10 % of the total income declared)
* JP: 法人税法37条 (1), 法人税法施行令73条 (一般寄附金: (capital x 2.5/1000 + income x 2.5/100) x 1/4; the capital part not given)
* KE: Income Tax Act s. 15 (2) (w) (donations to registered charities deducted)
* KR: 법인세법 24조 (3) (일반기부금: 10 % of income)
* LU: LIR art. 109 (1) 3 and art. 112, applied by art. 162 (gifts at most 20 % of the total net income and EUR 1 million)
* MA: CGI art. 10-I-B-2° (donations up to 2 per mille of turnover)
* MX: LISR art. 27 I (donations up to 7 % of the prior year's taxable profit)
* MY: ITA 1967 s. 44 (11B) (gifts to approved institutions up to 10 % of aggregate income)
* NG: Companies Income Tax Act s. 25 (1), (3) (donations up to 10 % of total profits before the deduction)
* NL: Wet Vpb 1969 art. 16 (giften aan ANBI's: ten hoogste 50 % van de winst en EUR 100 000)
* NO: sktl. § 6-50 (gifts to voluntary organisations: at most NOK 25 000)
* NZ: Income Tax Act 2007 s. DB 41 (2) (up to the net income)
* PH: NIRC s. 34 (H) (1) (corporations: donations up to 5 % of taxable income before the deduction)
* PL: ustawa o CIT art. 18 ust. 1 pkt 1 (donations at most 10 % of income)
* RO: Codul fiscal art. 25 (4) i (sponsorship deducted from the profit tax up to the lower of 0,75 % of turnover and 20 % of the profit tax)
* RS: Zakon o porezu na dobit pravnih lica čl. 15 (1) (donations deductible up to 5 % of total revenue)
* RU: НК РФ ст. 270 п. 34 (donations not deducted)
* SE: IL 9 kap. 2 § (gifts not deductible)
* SG: ITA 1947 s. 37 (3) (b) (250 % deduction for donations to institutions of a public character)
* SI: ZDDPO-2 art. 59 (1) (donations deductible up to 0,3 % of taxable revenue)
* TH: Revenue Code s. 65 ter (3) (donations to public charities up to 2 % of net profit)
* TR: KVK art. 10 (1) (c) (donations at most 5 % of the income)
* UA: ПКУ п. 140.5.10 (donations to non-profit organisations up to 4 % of the prior year's taxable profit)
* UK: CTA 2010 Part 6 s. 189 (qualifying charitable donations deducted from total profits)
* US: IRC § 170 (b) (2) (A) (corporations: 10 % of taxable income before the deduction)
* ZA: Income Tax Act s. 18A (1) (at most 10 % of taxable income before the deduction)

## 4. Ranking (countries wired + dev entries served)

| rank | concept | countries | dev entries |
|---|---|---|---|
| 1 | Corporate donations | 46 | 2 |
| 2 | Participation exemption: holding period and cost | 31 | 5 |
| 3 | Participation exemption: gains on shares | 25 | 5 |
| 4 | Group loss relief and consolidation | 27 | 3 |
| 5 | R&D additional deduction or credit | 21 | 3 |
| 6 | Property investment company regime | 13 | 4 |
| 7 | IP regime | 16 | 1 |
| 8 | Tonnage regime | 12 | 1 |
| 9 | Cooperative refunds to members | 9 | 0 |
| 10 | Turnover-based small-company regime | 6 | 1 |
| 11 | Statutory tax holiday | 5 | 1 |
| 12 | Loans to shareholders | 3 | 1 |
| 13 | Ring-fenced losses | 1 | 1 |

## 5. Entity kinds (record entity)

`entity_treatment.json[cc].cooperative` is `model` where a cooperative rule is wired (the composer then sends
`entityKind: cooperative`, which the concept engine reads with `patronageRefunds`); `reit` was already `model`
everywhere. See REPORT.md for the table changes.

