# How the models are tested

The 202 models in this repository are tested against independent referees. The tests, their data and their results
are kept outside this repository; this page describes the method.

## Referees

- International tables: OECD Taxing Wages country tables and the OECD tax database, Eurostat net-earnings tables.
- Country sources: official calculators, published withholding tables and formulas, worked examples in official
  guidance, and open-source official code.
- Open tax-benefit models, where their outputs are openly available.

## Fair-test rules

- A dataset is registered before it is used: publisher, address, version, fetch date, checksum of the raw file,
  countries, what it measures, and its role.
- The role is either development (may be looked at while a model is improved) or held-out (scored only in aggregate,
  never read case by case while a model is being improved).
- A split holds out whole datasets, or a random 30 % of a large grid chosen in advance with a recorded seed, never
  individual awkward cases.
- Raw files are never edited. Held-out cases are not in this repository.

## Comparison

A case is one household or company carrying one event of a tax family, the referee's value for one named charge, and
the model's value for the same charge. A case is exact when the two are within 1 currency unit, and close when they
are within 1 %.

The families tested are income tax and social contributions, company tax and cross-border payments, VAT and excise,
property and wealth taxes, inheritance and gifts, and transfer taxes.

## Status

See the README: the models are under active correction, and no output is tax advice.
