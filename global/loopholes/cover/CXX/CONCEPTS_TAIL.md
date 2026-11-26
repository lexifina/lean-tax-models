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
