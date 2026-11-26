# CXH concepts: household, adult, child, incomes[], disposals[], transfers[], purchases[], assets[], property

Registry lines: `cover/registry/inputs.jsonl`, `"since": "concept-1"`, `"by": "CXH"`, `"concept": true`, each with a
machine-readable `"subsumes"` (old key -> `true` for the same amount or flag, or the concept's enum value) and the
country's provision in `"statute"`. Countries are added with `"extends": true` lines. Implementation: `bin/engine.lean`
(generic) + `specs/<CC>.lean` (the provisions), installed as `<Lib>/HouseholdConcepts.lean` in each model.

## 1. Inventory: the allowed keys of my records grouped into concepts

| Concept (record, type, class, substitutes_for) | Definition | Subsumes (old key -> concept value) | Statutory idea |
|---|---|---|---|
| `terminationPayment` (adult, amount, labour-income, wages); attribute `serviceYears` (existing key, extended) | payment on the end of an employment (severance, redundancy, retirement payment from the employer) | `retirementAllowance`: true, `severanceToOwnCompany`: true | a payment for loss of office is exempt up to a cap (often per year of service), spread, or taxed at a special rate |
| `retirementLumpSum` (adult, amount, transfer, pension) | lump sum drawn from a retirement scheme or account instead of a pension | `srsWithdrawal`, `pensionSurrenderLumpSum`, `rrspWithdrawal`, `iraDistributions`, `inheritedIraDistribution`: true | a retirement lump sum is partly tax-free, taxed by a separate table, or taxed as income |
| `employerPensionContribution` (adult, amount, contribution, wages) | employer contributions to a pension or provident scheme for the employee | `employerPlanContributions`: true | employer contributions are not pay up to a cap; the excess is pay; some states levy a special contribution on them |
| `companyCarListPrice` (adult, amount, benefit-in-kind, wages); attributes `carCo2`, `carFuelType` (existing keys), `companyCarEngineCc` | list price of a car the employer makes available for private use | `carListPrice`: true | private use of a company car is valued by a statutory formula (share of price, CO2, engine) and taxed as pay or by a fringe-benefit tax |
| `employeeShareBenefit` (adult, amount, labour-income, wages); `employeeShareScheme` (flag) | value of employer shares or option shares less the price paid, when taxed | `stockOptionBenefit`, `restrictedStockVestedValue`, `employeeShares`: true; `employeeShareScheme` <- `stockOptionPriceAtFmv`: true | share awards are pay, with an exempt amount or no charge under an approved plan |
| `employerHousingValue` (adult, amount, benefit-in-kind, wages) | rental value of accommodation the employer provides | (none; statute-only) | housing from the employer is pay at its rental value or at a statutory value |
| `farmIncome` (adult, amount, business-income, selfEmployment) | net income from agriculture | `agriculturalIncome`: true | agricultural income is exempt, partly exempt, or taxed as business income |
| `businessRevenue` (adult, amount, business-income, selfEmployment); `businessCosts`, `simplifiedRegime` (flag), `businessActivity` (enum goods/services/profession) | gross revenue of the adult's own business | `selfEmploymentRevenue`, `kataRevenue`: true | small businesses may use flat-rate expenses or a tax on turnover below a revenue limit |
| `homeLoanInterest` (household, amount, deduction); `homeLoanBalance` | interest on the loan for the own main home; its year-end balance | `mortgageInterest`, `ownHomeMortgageInterest`: true; `homeLoanBalance` <- `mortgageBalance`: true | home-loan interest is deductible, credited, or expressly not deductible |
| `investmentLoanInterest` (household, amount, deduction) | interest on money borrowed to buy shares, bonds or let property | `investmentInterestPaid`: true | investment interest is deductible (sometimes only against investment income) or not |
| `tuitionPaid` (household, amount, consumption) | tuition paid for household members | `qualifiedTuition`, `ownQualifiedTuition`: true | education fees give a credit or a capped deduction |
| `childInvestmentIncome` (child, amount, capital-income, interest) | a minor child's investment income from capital the parents gave | `unearnedIncome`: true | a minor's investment income is taxed on the child, on the parent, or at special rates |
| `childEarnings` (child, amount, labour-income, wages); `childEmployedByParent` (flag) | wages earned by a child; paid by the parent's business | (none) | a child's earnings are the child's own; wages paid by a parent are deductible or not |
| `buyerConnected` (disposals[], flag); `marketValueAtDisposal` (amount) | the buyer is connected with the seller | `relatedBuyer`: true | a disposal to a connected person is at market value, or its loss is restricted |
| `acquiredBy` (disposals[], enum purchase/gift/inheritance/spouseGift); `valueWhenAcquired`, `priorOwnerCost` | how the seller acquired the asset | `acquiredBy` <- `valueAtDeath`: "inheritance"; `valueWhenAcquired` <- `valueAtDeath`: true | the cost of an asset received for free is its value then or the transferor's cost |
| `donatedToCharity` (disposals[], flag) | the asset is given to a recognised charity | (none) | a gift to charity is no disposal (or a disposal at value) and its value is deductible or not |

Allowed keys left as they are: (a) kernel keys already read by every model (`age`, `wages`, `selfEmployment`, `pension`,
`interest`, `dividends`, `capitalGains`, `rentalIncome`, `charitable`, `pensionContributions`, `married`, `cohabiting`,
`region`, employer and nationality keys of 2.6, `consumption.*`, `flows.*`, `documents.*`, `securitiesTrades.*`,
`gambling.*`, `netWealth.*`, asset kinds and `vehicle.*`, `property.*`, purchases, transfers and disposals kernel
fields, incomes[] kinds and payer keys); (b) keys of one statute with no rule shared by other countries (US §§ 183, 36B,
1202, 1091, 453, 664, 170 (h), 280A, 469, 107; UK vans, Carer's Allowance, Universal Credit, SDLT, spread bets, EOT;
CA flow-through, OAS/GIS, DFA, straddles, spousal loans, province on 31 December; AU Div 7A, franking, super balance,
LAFHA, small business CGT; JP housing kind, NHI, gift trusts, heirs; KR multi-home and family-company keys; NZ PIE; SG
SRS and buyer profiles; BR/CL book value and distributions; NL stamrecht and paper gifts; ES impatriate regime and fund
transfers; HU KATA flags; AR judges; IL study fund; KE betting; FI/CH housing and premium subsidies; FR monuments; IT
building bonus; PL structures; RU CFC). Their rules are expressible through the models that read them.

Concepts the statutes suggest that no key covered: `employerHousingValue`, `investmentLoanInterest` outside the US,
`tuitionPaid`, `childEarnings`, `childEmployedByParent`, `buyerConnected` beyond CL/ZM, `acquiredBy` beyond the US,
`donatedToCharity`, `businessActivity`, `companyCarEngineCc`. Not taken (left to CXX as residence rules): impatriate
regimes (`impatriateRegime`, `yearsSinceArrival`).

## 2. Survey and ranking

Rank = countries whose statute has the rule (wired below) + dev entries served. Dev entries served (dev split):
`businessRevenue` LB-052, GN-021, LB-057; `companyCarListPrice` LB-055, LB-006; `terminationPayment` GX-021, GE-027;
`employerPensionContribution` LB-004, LA-011, RD-007, GX-026, GX-031, GE-016, LC-027; `retirementLumpSum` LC-083,
LC-027, LA-013, LA-014, LB-032, GN-016, LA-105; `homeLoanInterest` GE-033, GJ-001, RD-003, LA-036, LA-051, GN-010,
LC-041; `investmentLoanInterest` LC-041, LC-017, LA-003; `farmIncome` LC-018; `employeeShareBenefit` LA-100, RD-017,
GX-028, GX-016; `childInvestmentIncome` LC-043, RD-001; `childEarnings` LA-038; `tuitionPaid` RD-001, RD-006, LC-052;
`acquiredBy` LA-003, GE-024, LB-015, LA-006; `buyerConnected` LC-004, GE-024, GJ-013; `donatedToCharity` LA-028,
LA-099; `employerHousingValue` LA-051, GX-034, HA-003.

The per-country provisions (survey) follow, generated from the specs (`bin/survey.py`).
