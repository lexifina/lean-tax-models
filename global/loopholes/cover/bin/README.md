# cover composer (`compose.py`)

Turns `cover/2` scenarios (several entities, countries and years) into tax totals by running one kernel `--global`
line per entity on its country's exe.

    python3 cover/bin/compose.py --year 2026 < scenarios.jsonl > totals.jsonl
    python3 cover/bin/compose.py --explain --lines < s.jsonl      # each entity's charges and the kernel lines run
    python3 cover/bin/compose.py --no-treaties < s.jsonl          # domestic withholding only, no treaty caps

Options: `--year` (default for scenarios without `"year"`; a scenario's own year wins), `--jobs` (exes at once, at
most 4), `--explain`, `--lines`, `--no-treaties`, `--version`. From Python:

    import sys; sys.path.insert(0, "<cover>/bin"); import compose      # <cover>: this folder's parent
    outs = compose.compose_all(scenarios, year=2026, jobs=4, explain=False, lines=False)

All scenarios of one call are batched: each exe runs once per phase (phase 1 every entity; source runs; phase 2
recipients of foreign income). Pass many scenarios per call.

## Scenario

    {"id": "s1", "country": "GB", "year": 2026,
     "household": {"adults": [{"age": 45, "wages": 0}], "married": false, "children": [], "dividends": 0,
                   "disposals": [...], "transfers": [...], "property": {...}},
     "entities": [{"id": "co1", "kind": "company", "country": "GB",
                   "owners": [{"of": "adult1", "shareBp": 10000}],
                   "company": {"turnover": 300000, "profit": 150000, "flags": []},
                   "incomes": [], "assets": [], "disposals": []}],
     "flows": [{"from": "co1", "to": "adult1", "kind": "salary", "amount": 100000}],
     "years": null, "treaties": true}

* `household`: canon fields (`adults married children interest dividends capitalGains rentalIncome charitable
  pensionContributions cohabiting`) go to the kernel household; list and object inputs (`incomes assets disposals
  transfers purchases consumption property flows incomePayers date ...`) go to the top of the line; any other key goes
  to both. A full kernel line (with its own `"household"` object inside) is also accepted.
* Adults are `adult1`, `adult2`, ... (`household` = `adult1`). `"residence": "XX"` on an adult runs that adult on XX's
  exe; adults resident in different countries become separate lines.
* `entities[].kind`: company, partnership, llp, limitedPartnership, llc, trust, foundation, fund, reit, cooperative,
  huf, branch, captive (open list). `"treatment"` on the entity overrides the data file.
* `entities[].country` defaults to the scenario's `country`. Codes as in the exes (`GB` -> `UK`, `HK` -> `CN-HK`).
* Any other entity key (`entityKind`, `date`, `property`, ...) is copied to the entity's kernel line.

## Treatment (`data/entity_treatment.json[cc][kind]`, overridden by `data/requests.jsonl`)

* `opaque`: a kernel company line (`entity: company`).
* `transparent`: no line. Its `company.profit` (business income), `incomes` (dividend, interest, rent, royalty keep
  their character), disposals (gains) and inflows pass to the owners by `shareBp`: an individual owner gets business
  income as `selfEmployment`, a company owner adds it to `profit`. A transparent entity in another country is also
  taxed there (a source run, the owner marked `"resident": false`), and the owner's country gives relief.
* `exempt`: no line; its outflows are still taxed at the recipients.
* `model`: a company line carrying `"entityKind": "<kind>"`; the country model decides.

To ask for a treatment, append to `data/requests.jsonl` (it applies on the next run):

    {"cc": "US", "kind": "trust", "treatment": "model", "by": "WU", "statute": "IRC ss. 641-685"}

## Flows (`data/flow_rules.json`)

`{"from", "to", "kind", "amount"}` plus optional `basis` (cost of what is sold, contributed or redeemed), `asset`
(`{"kind", "heldMonths", "stakeBp", "listed", ...}` for sales and contributions in kind), `stakeBp` (the recipient's
stake in the payer; default: from the payer's `owners`), `relation` (gifts, inheritances), `deductible` (true/false)
and `character` (override). `from`/`to` may be `"outside"` (a third party, with `fromCountry`/`toCountry`).

| kind | payer | recipient |
|---|---|---|
| salary, bonus | deducted from profit | adult's `wages` (employer contributions on the household line, not on company payroll) |
| commission | deducted | `selfEmployment` |
| managementFee, services, premium | deducted | company: profit and turnover; adult: an `incomes` record if the model reads one, else `selfEmployment` |
| dividend, distribution | `dividendsPaid` (opaque payer) | adult: `dividends`; company: `profit` + `dividendsReceived` + `participationBp` |
| interest, rent | deducted | adult: `interest` / `rentalIncome`; company: profit |
| royalty | deducted | adult: `incomes` royalty if read, else `selfEmployment`; company: profit |
| buyback, liquidation | (distribution) | gain = amount - `basis` (UK, IE buybacks: dividend) |
| sale | buyer: a purchase record when `asset` is given | seller: gain (a `disposals` record when the model reads one) |
| contributionInKind | contributor realises amount - `basis` | nothing (capital) |
| gift, inheritance | company payer: expense added back | adult: a `transfers` record; company: profit |
| pensionContribution | company: deducted; adult: `pensionContributions` | nothing |
| loan, loanRepayment, capitalReturn | nothing | nothing |

A country can override any field (`countries.<CC>.<kind>`).

## Cross-border flows

When payer and recipient are in different countries:

1. An opaque payer's line gets a `paymentsAbroad` record (kind, amount, `toCompany`, `stakeBp`). The withholding the
   source model books for it is used, capped by the treaty (`data/wht.json`) or by the EU directives (dividends:
   stake of 10 % or more; interest and royalties: 25 % or more). If the model books none (grade C) or the payer has
   no line, the rate is the `wht.json` domestic rate capped by the treaty. `"treaties": false` or `--no-treaties`
   drops the caps.
2. The recipient's residence line includes the income. For individuals: an `incomes` record with `foreign: true,
   withheld: w` when the residence model reads one, else the aggregate (`dividends`, `interest`, ...). Relief per
   `data/relief.json[residence][individual|company][kind]`: `exemption` (left out), `credit` (the model's own credit if
   it gives one; else the composer's: min(withheld, income tax with the item - income tax without it), booked as a
   negative `foreign tax credit` charge), `none`.

## v2: residence, branches, source runs, VAT chain

* **Company residence** (`data/residence.json`): an entity with `incorporatedIn`, `managedIn` (and `incorporated`
  date, `continuedTo`) is resident where the country's test (incorporation and/or management, dated rules, rules for
  companies incorporated before a date) says. Resident nowhere: no income-tax line (`treatment: nowhere`). Resident
  in two: the treaty tie-breaker in `wht.json` (`tieBreaker: management` -> place of effective management; `map` or
  no treaty -> taxed in both, a second line `<id>@<cc>`). `residenceDate` on the scenario evaluates the rules on
  another date (default 31 December of the year). `remittanceBasis` rules: a resident company not incorporated
  there is taxed on foreign profit only as remitted (entity `foreignProfit`, `remitted`).
* **Individual residence**: an adult's `residence`, else from `days` (`{"UK": 120, "AE": 100}`), `home` and
  `nationality` by each country's test (days threshold, home, citizenship, deemed residence of citizens resident
  nowhere). Resident nowhere: only source taxation. Resident in two: a line in each.
* **No model**: an entity in a jurisdiction listed in `data/no_cit.json` (BM, KY, VG, JE, GG, IM, TC, AI) is taxed
  at the rate listed there (0, or BM 15 % from 2025 for groups with `groupRevenueEur` >= 750 million).
* **Branch / permanent establishment** (`kind: branch`, treatment `pe`): a company line in the branch's country
  (`resident: false`, `peProfit` or its `company.profit` plus flows); the first owner (head office) gets the profit
  as foreign `branch` income, relieved by `relief.json[cc].company.branch` (exemption in NL, CH, FR, ES, CY, MT, AU,
  AE; treaty exemption in LU, DE, AT, BE; else credit of the branch's tax).
* **Source runs**: salary or bonus paid from another country to an adult runs a household line in the source
  country (adult `resident: false`); a transparent entity abroad runs its owners' shares there. Their taxes are
  entries `<id>@<cc>` (kind `source:*`); the residence country credits or exempts by `relief.json`. Social
  contributions on such wages are those of the state of work only (`"socialSecurity": "both"` on the scenario keeps
  both).
* **Withholding**: payments abroad carry `recipientState`, `euEea` and `treaty` for models that read them. The
  source model's withholding is capped by the treaty (`wht.json`, US rates from IRS Table 1, May 2023; IN-MU,
  IN-SG, CN-HK, JP-NL, IE-MT, NL-IE, CA-BB with their dated protocols) or by Directives 2011/96/EU and 2003/49/EC
  and the EU-CH agreement (in code). Treaty benefits need the recipient entity to pass `ppt` (entity
  `principalPurpose: true` fails it), `lob` (entity `substance: {expenditure, employees}`) and `beneficialOwner`.
  `data/wht_model.json` is each model's own domestic rate (from `bin/probe_wht.py`).
* **Relief conditions** (`relief.json`): `{method, minStakeBp, sources, notSources, treatyOnly, from, until, else}`;
  `remittance` (flow fields `remitted`, `earnedYear`, `remittedYear`; rule `sameYear`).
* **VAT chain**: flow kind `supply` (`from` customer, `to` supplier, `amount` net of VAT, `good`, `supplyKind`
  services|goods). Domestic B2B: the supplier's `sales` and the customer's `inputs` (refunds come out negative);
  customer abroad: an export (zero-rated, input VAT refunded); consumer abroad: `data/vat_place.json` decides: place
  `customer` -> the supplier registers there (entry `<supplier>@<cc>`, VAT only), `supplier` -> a domestic sale of
  the supplier. Thresholds are the models' (a small registration line can fall under a country's threshold).

## v2.1: dated law, currencies, rules between lines, owner landings

* **Dated law** (closed rules): `"lawBefore": "YYYY-MM-DD"` on a scenario reads every dated composer rule (treaties
  and their protocols, residence tests, relief, place of supply, `data/xrules.json`) as in force the day before;
  `"law": "pre-<year>"` means `lawBefore` = 1 January of that year (models may also read `law` for their own rules).
  Without either, rules are read on the scenario's `date` (default 1 July of the year; residence on 31 December).
  `"lawAsOf": "YYYY-MM-DD"` (v2.2) dates the whole run: it goes to every line (each model applies its dated rules as
  in force that day) and the composer's dated rules are read on it (`lawAsOf` D = `lawBefore` D + 1 day); it wins over
  `lawBefore` and `law`. `lawBefore` and `law` keep dating the composer's rules only.
* **Currencies**: a flow's amounts are in the payer's currency (else `fromCountry`'s, else the recipient's; or
  `currencyOf: "<cc>"`). Each side is converted at the 2025 average rates; foreign tax is converted for credits.
* **Rules between lines** (`data/xrules.json`, each dated and cited):
  * `lists`: payments abroad get `lowTax` / `nonCooperative` when the payer country lists the recipient's state.
  * `cfc`: a controlled foreign entity taxed below the owner country's threshold has its passive (or all) income
    included in the owner's line with credit for its tax (entity inputs `passiveIncome`, `substance.economicActivity`;
    individual owners: `<cc>-IIT` rules, included as a dividend).
  * `globe`: scenario `group: {revenueEur, upe}`; per jurisdiction top-up = (15 % - ETR) x (income - payroll and
    tangible-asset exclusion, entity `globe: {payroll, tangibleAssets}`), collected by the jurisdiction's domestic
    minimum tax, else the parent's IIR, else a UTPR state; refundable credits count as income; US parents spared
    from 2026 (side-by-side). Entries `globe:<cc>@<collector>`.
  * `antihybrid`: a payment deducted by the payer and received as a dividend, as branch profit or not at all: the
    payer's state denies the deduction where its rule is in force, else the payee's state includes it.
  * `sourceGains`: a sale with `asset: {issuerCountry, localValueBp: {cc: bp}, acquired}` is taxed in the issuer's
    country (direct) or where the value lies (indirect), unless the treaty `gains` rule (with grandfathering by
    acquisition date and LOB/PPT) leaves it to the seller's state. Entries `gains@<cc>`.
  * `pe`: entity `presence: {<cc>: {fixedPlace, auxiliaryOnly, agent, concludesContractsInName, principalRole,
    siteMonths, profit, arrangedWithoutPE}}` creates a permanent establishment (a `pe` line `<id>#pe<cc>`) or not (MLI arts.
    12 and 14 only between two adopters); the UK diverted profits charge where an activity is arranged so that no PE arises.
  * `digital`: entity `marketRevenue: {cc: revenue}` with `groupRevenueEur`: digital services taxes and
    significant-economic-presence taxes (`digital@<cc>`).
  * `usStates`: a `supply` between US parties with states (`state` on entities/households, `sellerState`,
    `buyerState`): seller collects at home or where it has nexus (physical before 21 June 2018, economic after:
    entity `presence: {US-ND: {physical}}`, `salesInto`); else the buyer's use tax if `useTaxSelfAssessed`; vehicles:
    `registeredIn`, `garagedIn`, `monthsBeforeEntry` (home-state presumption). Entries `salesTax@<state>`.
  * `situs`: inheritance flows with `asset: {situs, kind}` from a decedent resident elsewhere: the situs state's
    estate tax on non-residents (US: shares of US companies). Entries `estate@<cc>`.
  * `transferPricing`: interest, fees, premiums or royalties to an entity with `controlFunctions: false` and
    `capital`: deductible only up to a risk-free return (from the 2017 guidelines).
  * `sourceRules` (payer `activeForeignIncomeBp`), `inversion` (entity `inversion: {formerOwnersBp,
    substantialBusiness}`), `levy` (branch `levy`: credited or deducted), `structured` (`structuredArrangement`),
    `rd` (entity `rdCosts`, `rdReimbursed`), `taxCredits` (entity input).
* **Owner landings** (`entity_treatment.json`): `entityKindAs` (the `entityKind` value a model reads; IN
  partnership -> `firm`, trust -> `charitableTrust`; a request line may give `entityKind`), `ownerLanding` (US:
  an individual owner's share of a partnership, LLC, LLP or LP lands on `adults[].partnershipShare` with
  `limitedPartner`, from the owner record's `limited` or the LP kind), `passToOwners` (US `sCorp`: the entity line
  runs and its profit also lands on `adults[].sCorpShare`).
* Witnesses using all of this: `cover/CH/witness.py` (26 pairs), results `cover/CH/express.jsonl`.

## v2.2: registered keys reach the lines

What a scenario sets reaches the line of the right country, entity and year, driven by the input registry
(`registry/inputs.jsonl`, read on every call): a key registered for a record reaches the record of the line built
from it, so a key registered later passes without a composer change.

* **Scenario keys** a model or the kernel reads (record `scenario`: `lawAsOf`, `law`, `lawDate`, `trips`,
  `localRates`, `fxRates`, `date`) go to the top of every line of the run: households, entities, source-country
  lines, branches, second residence lines, each year of `years` (a year inherits every scenario key it does not set).
  A value the household or the entity gives wins. `date` goes to the lines only when it lies in the scenario's year;
  a date in another year dates the composer's rules only, as before (use `lawAsOf` for the law of another date).
* **Household and adults**: on the residence line as before. Adults resident in different countries: each record
  of `incomes`, `disposals`, `transfers`, `purchases`, `assets`, `consumption` goes to the line of the adult its
  `person` names (renumbered 0 there; no `person`: the first adult); household amounts other than the canon
  aggregates stay with the first adult, as the aggregates do.
* **Source-country lines** (salary paid from another country, a share of a transparent entity abroad): the adult is
  non-resident there: `resident: false`, `taxResident: false` and `residenceCountry` (ISO code of the country of
  residence). The adult's other attributes the source model reads (registry `read_by` that country or the kernel:
  `age`, `nationality`, ...) go with it, except income amounts (they stay on the residence line) and the adult's
  residence history (the cross-border and time concepts read on the adult, such as `yearsResident` or
  `departureDate`, and the keys they replace). Scenario keys given on the household apply there too.
* **Entities**: `company` keys to the line's `company`, other entity keys to the top of the line (as before).
* **Flows**: the keys of a flow, and of its `asset`, registered for the record the composer builds from it are
  copied into that record (its own fields win):
  * a sale or a contribution in kind as `disposals` (`asset.acquired` is also given as `acquisitionDate`; without
    `heldMonths` on the asset the model counts the holding period from that date to the disposal's `date`, else the
    line's);
  * the buyer's `purchases` record (e.g. `purchaserStatus` on the flow or its asset);
  * gifts and inheritances as `transfers`;
  * royalties, services and other income as `incomes`; a dividend, interest or rent flow carrying `incomes` keys
    (e.g. a holding period) lands as an `incomes` record when the model reads that record, else in the aggregate
    (noted); a flow `character` naming an `incomes` kind the model reads (e.g. `frankedDividend`) lands as that
    record.
  * Keys of record `company` on a flow go to the company that realises it (the recipient; the contributor of a
    contribution in kind), keys of record `adult` to the recipient adult (and to its source-country line for a
    salary); the entity's or adult's own value wins, amounts of several flows add up.
* **Payer of a flow** (kernel `payer`, `payerResident`): from the paying node: an adult `individual`, a fund or
  REIT `fund`, a trust, foundation or HUF `other`, a company flagged `bank` `bank`, another transparent entity
  `other`, any other entity `company`; a flow's own `payer` wins; a payer outside the scenario gives none (as before).
  `incomes` records built from flows carry it; the household aggregates `interest` and `dividends` get
  `incomePayers.<interest|dividends>` when every amount the composer lands there has one payer and the household
  gives no amount (nor `incomePayers`) of its own. Foreign income is `payerResident: false`.
* **Foreign dividends of a company**: dividends from a company resident elsewhere that stay on the recipient's line
  (relief credit, remittance or none; an exemption by `relief.json` leaves them out) are also counted in
  `company.foreignDividendsReceived`, as are entity `incomes` dividends marked `foreign` or `payerResident: false`.
* Compat and evidence: `cover/CP/compat.txt` (earlier scenarios), `cover/CP/evidence.jsonl` (each concept key: the
  composed change equals the single line's). `COVER_PASS_OFF=scenario,source,flows,split,payer` (or `all`) switches
  these groups off (composer 2.1 behaviour), for comparisons only.

## Output (one line per scenario)

    {"id", "country", "year", "schema": "cover/2", "composer",
     "entities": [{"id", "kind", "country", "treatment", "yearKey", "currency", "tax", "benefits", "net",
                   "taxUsd", "netUsd", "byOecd", "withheldOnPayments", "gradeC", "foreign", "composer", "error"}],
     "byCountry": {"UK": {"tax", "benefits", "net", "currency", "taxUsd", "netUsd", "benefitsUsd"}},
     "tax", "benefits", "net", "currency",          # only when every entity uses one currency
     "taxUsd", "benefitsUsd", "netUsd", "gradeC": ["UK:6000"], "errors": [], "notes": []}

`tax` is every charge on the entity's line (all bearers: withholding on its payments, employer contributions on an
adult's wages) plus the composer's charges (withholding from `wht.json`, treaty relief, foreign tax credits). `net` =
tax - benefits. USD at 2025 average rates (the fx table `../arbitrage/loopB/fx.json` beside this folder). `gradeC` lists headings a line says
are not modelled: compare scenarios on the same headings. With `"years": [{...}, {...}]` each element is one year
(fields not given are inherited from the scenario; years default to consecutive) and the totals are summed; carry
losses, basis or deferred gains through the inputs of each year.

## Examples

    # owner-manager: salary vs dividend (one country)
    {"id": "a", "country": "GB", "year": 2026, "household": {"adults": [{"age": 45}]},
     "entities": [{"id": "co1", "kind": "company", "owners": [{"of": "adult1", "shareBp": 10000}],
                   "company": {"turnover": 300000, "profit": 150000}}],
     "flows": [{"from": "co1", "to": "adult1", "kind": "salary", "amount": 100000}]}
    {"id": "b", ... "flows": [{"from": "co1", "to": "adult1", "kind": "salary", "amount": 12570},
                              {"from": "co1", "to": "adult1", "kind": "dividend", "amount": 70000}]}

    # partnership: profit passes to two partners
    {"id": "p", "country": "GB", "household": {"adults": [{"age": 45}, {"age": 44}], "married": true},
     "entities": [{"id": "p1", "kind": "partnership", "owners": [{"of": "adult1", "shareBp": 5000},
                   {"of": "adult2", "shareBp": 5000}], "company": {"profit": 150000}}]}

    # royalty from a German company to an Irish one
    {"id": "r", "country": "DE", "entities": [{"id": "opco", "kind": "company", "country": "DE",
       "company": {"turnover": 5000000, "profit": 2000000}},
      {"id": "ipco", "kind": "company", "country": "IE", "company": {"profit": 0}}],
     "flows": [{"from": "opco", "to": "ipco", "kind": "royalty", "amount": 1000000, "stakeBp": 10000}]}

    # two years: a loss carried by the inputs
    {"id": "y", "country": "IE", "entities": [{"id": "co", "kind": "company", "company": {"profit": 0}}],
     "years": [{"year": 2025, "entities": [{"id": "co", "kind": "company", "company": {"profit": -100000}}]},
               {"year": 2026, "entities": [{"id": "co", "kind": "company",
                                            "company": {"profit": 150000, "lossesForward": 100000}}]}]}

Test scenarios and their outputs: `cover/CH/tests/`. Caches: `data/meta.json` (exe, years, currency) and
`data/probes.json` (which inputs a model reads), both refreshed when an exe is rebuilt.

## Statutory corrections of 2026-11-25 (MF4; same command and output format)

* A company's `gift` to its own shareholder is booked as a `distribution` (dividend at the owner; UK CTA 2010 s. 1000
  (1) B, s. 1064; DE KStG s. 8 (3); US IRC ss. 301, 316; FR CGI art. 109).
* `salary` / `bonus` paid to an entity is booked as `services` (an entity is not an employee).
* Salary from one source country to one person: one non-resident source return per person and country; its tax is
  credited to each flow by amount.
* `rent` paid from another country (to a household or a company): a non-resident return in the source state (OECD MTC
  art. 6), relieved at residence; it replaces the payer's withholding on that rent. Recurrent taxes on a non-resident's
  property still follow the owner's line.
* A transparent entity's payment to one of its own partners for work (all countries) and, in DE and AT, also interest,
  rent and royalties (EStG s. 15 (1) S. 1 Nr. 2; AT EStG s. 23 Z 2) is that partner's share of the profit, allocated
  ahead of the others and passed through with the rest. A `dividend` or `distribution` from a transparent entity to
  its owner is a withdrawal (no income again).
* A transparent entity's business profit is taxed in its own country only through a permanent establishment there:
  give `presence: {<its country>: {fixedPlace: true, ...}}` as for companies; without it the owners' shares of the
  business profit are taxed where the owners are (OECD MTC arts. 5, 7).
* A branch's `levy` is booked as an entry `levy@<cc>` (1200) of the branch's state; the head office's relief is as before.
* CFC rules (`data/xrules.json cfc`) count what the controlled entity receives from abroad (interest, royalties,
  dividends, rent as passive income; everything for an entity without a model).
* A `pensionContribution` flow from an employer to its employee (same country) reaches the employee's line as
  `adult.employerPensionContribution`, so the employee's model applies its cap or charge.
* An individual resident in two countries with no tie-breaker: the second residence line reads the person's amounts
  converted into that country's currency and gets what the flows landed on the person (as for dual-resident companies).
* CFC rules (`data/xrules.json cfc`) may give `char` (how the owner books the inclusion), `tested` ({inclusionBp,
  creditBp}: the other income included in part) and `ownerKeys` (company keys the owner's model computes the inclusion
  from; US: cfcSubpartFIncome/Taxes, cfcTestedIncome, cfcTestedForeignTaxes). `US-IIT`: individual US shareholders.

## Statutory correction of 2026-11-25 (MF5; same command and output format)

* An entity the US treats as a domestic corporation under IRC s. 7874 (b) (`inversion.formerOwnersBp` at the
  threshold, no `substantialBusiness`) keeps the scenario's amounts in its own country's currency: its company amounts
  are converted into USD at the 2025 average rates when its line moves to the US (note "amounts converted ... -> USD"),
  and the flows it pays (or receives with no payer) are read in its own country's currency. Before, they were read as
  USD. The new parent stays resident in its own country too: a second residence line `<id>@<cc>` with the scenario's
  own amounts, and the US line credits that country's income tax up to the US federal tax (IRC s. 901 (b) (1),
  s. 904). CP: 1024/1025 identical; r0022 gains the IE line and the credit, total unchanged
  (cover/MF5/changes/composer.md).
* Salary and bonus paid to a person resident nowhere (the residence tests give no state) are taxed on a
  non-resident's source return in the payer's country, also when the payer is in the scenario's own country (MF5
  patch c; before, such pay was taxed nowhere). CP: 1025/1025 identical.
* CFC rules (`data/xrules.json cfc`) test the owners up a chain of companies with a model as well as the direct owners,
  with the product of the stakes (IRC s. 958 (a) (2), CN EIT Regs art. 117, DE AStG § 7 (2) ...); a holding without a
  model ends the chain (MF5 patch d). CP: 1025/1025 identical.

## MF6: separately documented withholding rates

A `wht.json` treaty record with `ratesOnly: true` is consulted only by `treaty_cap` for a kind explicitly present in that record. It does not assert other treaty provisions or supply defaults for residence, gains, or treaty-only relief. AU→NL royalty coverage from 2025 uses this form (Agreement art. 12; 10%, existing beneficial-owner/PPT tests). See `MF6/changes/au.md` for the ordinary-royalty scope and remaining effective-connection/related-excess cases.

## MF7 corrections and current boundaries

Amounts retain the declared country's currency through residence derivation and convert once. controlFunctions:false applies the deduction cap with absent capital default0. ES retained-profit input defaults to positive profit less distributions unless undistributedProfit is explicit.

Unsupported royalty receipts give a stable validation error; an explicitly established business-income character remains available. Domestic transparent assets pass to owners by share; cross-border source-property attribution is rejected. Multiple UK/PH inheritance records require distinct estateId values; one estate's fragments are rejected pending aggregation.

AU trust present entitlement defaults to represented beneficiary shares. Resident household beneficiaries include allocated income once, trustee tax applies to the balance, and no owners implies zero entitlement. Non-resident/unrepresented beneficiaries and trust capital-disposal character are rejected pending further assessment support.

Domestic DE company interest, deductible as a business expense and paid to an identified shareholder holding at least10percent, enters that adult's tariffInterest. Native ordinary assessment deducts tariffInterestExpenses without a saver allowance. Do not duplicate this income in household interest. Related-person and foreign-payer/PE cases are not inferred.

MF7 registered PT adult priorYearBusinessRevenue,secondPriorYearBusinessRevenue,priorYearBusinessRegime(entry/simplified),businessAccountingElected; PK child transferorAdultIndex(zero-based); PL company exemptCategoryIncome; NZ adult weeklyWorkHours and household mftcQualifyingWeeks; UK/PH flow/transfers[] estateId; DE adult tariffInterest,tariffInterestExpenses. These are context/presence inputs, not neutral concept keys. Required source-specific facts still apply.

Exact compatibility evidence and statutory/coverage limits: ../MF7/REPORT.md, ../MF7/OPEN.md, ../MF7/work/comp/*.checks.json. CP explicit fixture years persist in both default-year passes; targeted probes use each dated key explicitly.

## v2.3: holdings carried through the years, accounts, one amount solved (`ledger.py`, 2026-11-25)

A scenario without `holdings`, `solve` and `accounts` takes the earlier path, byte for byte (1,025 scenarios of
`cover/CP/regress/scen.jsonl`: `cover/blockers/work/LEAD/w6/compat/summary.json`). Interface and worked examples:
`blockers/out/W6_composer/INTERFACES.md`.

* **`holdings`** (`{"schema": "holdings/1", "assets": [{id, owner, kind, acquired, cost, value, growthBp |
  valueByYear, <asset keys>}], "debts": [{id, borrower, lender, principal, rateBp}], "cash": {owner: amount},
  "terminal": "hold" | "sell"}`) with `events` in each element of `years`: `sell` (asset, partBp, price, to),
  `give` (asset, to, relation, partBp), `donate` (asset, partBp), `bequeath` (from, heirs: [{to, shareBp, relation}]),
  `borrow` / `repay` (debt, amount), `spend` (who, amount). The composer keeps every asset's owner, basis, value and
  acquisition date and every debt's principal from year to year and writes each year's flows from them: a sale carries
  the basis kept so far; interest on each debt is a yearly `interest` flow; a gift or a death gives the successor the
  basis and holding period of the rule of its country in `data/xrules.json` `successorBasis` (carry-over or market
  value, a second basis for losses, a holding period deemed long), and the transferor a disposal at market value where
  its country's rule says so; a country with no rule there refuses the event. `donate` is a disposal at market value
  marked `donatedToCharity` (only where the model reads it). `terminal: "sell"` sells what is left on 31 December of
  the last year and repays the debts, so that two histories end in cash.
  Output `holdings`: `opening`, `closing` and `wealth` (`opening`, `closing`, `appreciation`, `spent`,
  `interestPaidOutside`, `transferredOutside`, `priceOverValue`, `unexplained` = 0, `latentGain`, `taxLessBenefits`,
  `closingAfterTax`). Amounts are in the scenario country's currency. Nothing here computes a tax.
* **`accounts: true`**: per year and entity `paid`, `received` (flows), `tax`, `benefits`, and on household lines
  `employerCharges` (charges whose bearer is the employer).
* **`solve`** (`{"vary": "flows[id=pay].amount", "measure": "co.remunerationCost", "target": 68251 | {"scenario":
  "<id>"}, "lo": 0, "hi": 100000, "tolerance": 1}`): the whole amount at `vary` for which the measure equals the
  target (bisection: the measure must not fall as the amount grows; every scenario with `solve` moves one step per
  pass). Measures: `total.<tax|net|taxUsd|netUsd>`, `<entity>.<tax|net|benefits>`, `<entity>.remunerationCost`
  (what the entity pays its people: salary, bonus, commission and pension flows to adults, flows marked
  `"for": "adultN"` such as a lease paid to a third party for that person's car, and the employer-borne charges on
  their lines), `household.remunerationValue` (the same flows received, `privateValue` of the `for` flows, less the
  household's own tax net of benefits). Output `solve`: `value`, `achieved`, `passes`.
