# Lean tax models

Lean 4 models of the tax systems of 202 countries and territories, with the shared kernel they import, the
composer that chains entities, payments and years across countries, and the concept layers that give the models
shared inputs.

https://github.com/user-attachments/assets/7babb1b5-9f2a-412f-bf9d-22b58e3d4415

Every definition and proof in the 202 models, the 62 billion search runs, and the loopholes, drafting faults and
calculator mistakes they found ([also on YouTube](https://youtu.be/gmrBx5uVscs)).

It is part of [Global law](https://github.com/lexifina/global-law), the world's law in git, and of the Lean
formalisation in its [lean-proofs](https://github.com/lexifina/global-law/tree/main/lean-proofs) folder.

## Related repositories

Four repositories share these models and one source of law.

| Repository | What it holds |
|---|---|
| **lean-tax-models** (this repository) | the Lean 4 models and their shared kernel |
| [tax-calculator-search](https://github.com/lexifina/tax-calculator-search) | official tax calculators run against these models, and the calculator mistakes found |
| [tax-code-search](https://github.com/lexifina/tax-code-search) | drafting faults in the text of tax laws: dead references, contradictions, language versions that differ |
| [tax-calculator-benchmarks](https://github.com/lexifina/tax-calculator-benchmarks) | test cases and results for checking tax calculators against these models (rule checks, comparisons with PolicyEngine, Tax-Calculator and OpenFisca, US coverage) |

This repository is a history of the model sources only. Most commits come from a snapshot job on the build server
every five minutes: one commit per pass in which something changed, with the countries and shared files named in the
message. Corrections sent as issues or pull requests to [Global law](https://github.com/lexifina/global-law) are
committed under their authors' names. Tests, held-out test cases, statute texts, results, and tooling folders are not
here.

## Earlier models

These models supersede the tax year 2025 models in global-law's [lean-proofs/tax/archive](https://github.com/lexifina/global-law/tree/main/lean-proofs/tax/archive) folder, kept as the record:

| Earlier model | What it covered |
|---|---|
| [global-tax](https://github.com/lexifina/global-law/tree/main/lean-proofs/tax/archive/global-tax) | personal income tax on wages, 197 jurisdictions, 2025 |
| [global-tax-full](https://github.com/lexifina/global-law/tree/main/lean-proofs/tax/archive/global-tax-full) | every OECD tax heading, 199 jurisdictions, 2025 |
| [five-tax-systems](https://github.com/lexifina/global-law/tree/main/lean-proofs/tax/archive/five-tax-systems) | the US, French, UK, German and Japanese income taxes compared, 2025 |
| [FrTax](https://github.com/lexifina/global-law/tree/main/lean-proofs/tax/archive/france/FrTax) | the French income tax for income 2020 to 2025, checked against the DGFiP's own program |

## Quick start

Each country is its own Lake project that imports the shared kernel by a relative path, so a plain clone builds with
no setup beyond [elan](https://github.com/leanprover/elan) (each project's `lean-toolchain` selects Lean 4.35.0).

```
git clone https://github.com/lexifina/lean-tax-models
cd lean-tax-models/global/europe/ee/lean        # Estonia; see "Countries and years" for the others
lake build                                      # about half a minute on first build
echo '{"schema":"global/2.0","kind":"household","entity":"household","country":"EE","year":2026,"id":"c0","household":{"country":"EE","year":2026,"id":"c0","adults":[{"age":40,"wages":30000}],"married":false,"children":[]}}'   | .lake/build/bin/eeglobal --global
```

The model reads one case per line and writes one JSON line per case. For the case above (one adult, wages of 30,000
euros in 2026) the output includes:

```
"gross":30000, "net":24406, "byOecd":{"1100":4514,"2100":1080,"2200":10140}
```

`byOecd` groups the result under OECD revenue headings: 1100 income tax, 2100 employee social contributions, 2200
employer social contributions, and so on. The same line also says which headings the model covers (`covered`), which
taxes the country does not levy (`notLevied`), what is not modelled, and the legal source read for each rule.
`--version` and `--help` describe the executable. Checked on Linux from a fresh clone on 2 December 2026.

## Layout

| Path | What it is |
|---|---|
| `global/<region>/<cc>/lean/` | one country model (`R4`, `R5`, `europe`, `asiapac`, `americas` are build batches, not geography) |
| `global/<region>/common/`, `kernel/` | shared Lean libraries the models import |
| `global/loopholes/cover/bin/`, `data/`, `registry/`, `shared/` | the composer, its parameter tables and the registry of shared inputs |
| `global/loopholes/cover/CX*`, `CP`, `MF*` | concept layers and their generators |
| `TESTING.md`, `kernel/API.md` | how the models are tested, and the kernel's interface |

## Countries and years

All 202 models cover tax years 2025 and 2026; 16 also cover earlier or later years, as listed. A country code is the
folder name; the batch folder (`R4`, `R5`, `europe`, `asiapac`, `americas`) records when the model was built, not where
the country is.

<details><summary>The 202 models</summary>

| Code | Country | Folder | Currency | Tax years |
|---|---|---|---|---|
| AD | Andorra | `global/europe/ad/lean` | EUR | 2025-2026 |
| AE | United Arab Emirates | `global/R5/ae/lean` | AED | 2025-2026 |
| AF | Afghanistan | `global/asiapac/af/lean` | AFN | 2025-2026 |
| AG | Antigua and Barbuda | `global/americas/ag/lean` | XCD | 2025-2026 |
| AL | Albania | `global/europe/al/lean` | ALL | 2025-2026 |
| AM | Armenia | `global/R5/am/lean` | AMD | 2025-2026 |
| AO | Angola | `global/R4/ao/lean` | AOA | 2025-2026 |
| AR | Argentina | `global/americas/ar/lean` | ARS | 2025-2026 |
| AT | Austria | `global/europe/at/lean` | EUR | 2025-2026 |
| AU | Australia | `global/asiapac/au/lean` | AUD | 2025-2027 |
| AZ | Azerbaijan | `global/R5/az/lean` | AZN | 2025-2026 |
| BA | Bosnia and Herzegovina: Federation of BiH | `global/europe/ba/lean` | BAM | 2025-2026 |
| BB | Barbados | `global/americas/bb/lean` | BBD | 2025-2026 |
| BD | Bangladesh | `global/asiapac/bd/lean` | BDT | 2024-2026 |
| BE | Belgium | `global/europe/be/lean` | EUR | 2025-2026 |
| BF | Burkina Faso | `global/R4/bf/lean` | XOF | 2025-2026 |
| BG | Bulgaria | `global/europe/bg/lean` | BGN | 2025-2026 |
| BH | Bahrain | `global/R5/bh/lean` | BHD | 2025-2026 |
| BI | Burundi | `global/R4/bi/lean` | BIF | 2025-2026 |
| BJ | Benin | `global/R4/bj/lean` | XOF | 2025-2026 |
| BN | Brunei Darussalam | `global/asiapac/bn/lean` | BND | 2025-2026 |
| BO | Bolivia | `global/americas/bo/lean` | BOB | 2025-2026 |
| BR | Brazil | `global/americas/br/lean` | BRL | 2025-2026 |
| BS | The Bahamas | `global/americas/bs/lean` | BSD | 2025-2026 |
| BT | Bhutan | `global/asiapac/bt/lean` | BTN | 2025-2026 |
| BW | Botswana | `global/R4/bw/lean` | BWP | 2025-2026 |
| BY | Belarus | `global/europe/by/lean` | BYN | 2025-2026 |
| BZ | Belize | `global/americas/bz/lean` | BZD | 2025-2026 |
| CA | Canada | `global/americas/ca/lean` | CAD | 2022-2026 |
| CD | DR Congo | `global/R4/cd/lean` | CDF | 2025-2026 |
| CF | Central African Republic | `global/R4/cf/lean` | XAF | 2025-2026 |
| CG | Republic of the Congo | `global/R4/cg/lean` | XAF | 2025-2026 |
| CH | Switzerland | `global/europe/ch/lean` | CHF | 2025-2026 |
| CI | Côte d'Ivoire | `global/R4/ci/lean` | XOF | 2025-2026 |
| CL | Chile | `global/americas/cl/lean` | CLP | 2025-2026 |
| CM | Cameroon | `global/R4/cm/lean` | XAF | 2025-2026 |
| CN | China | `global/asiapac/cn/lean` | CNY | 2025-2026 |
| CN-HK | Hong Kong SAR | `global/asiapac/cn-hk/lean` | HKD | 2025-2026 |
| CN-MO | Macao SAR | `global/asiapac/cn-mo/lean` | MOP | 2025-2026 |
| CO | Colombia | `global/americas/co/lean` | COP | 2025-2026 |
| CR | Costa Rica | `global/americas/cr/lean` | CRC | 2025-2026 |
| CU | Cuba | `global/americas/cu/lean` | CUP | 2025-2026 |
| CV | Cabo Verde | `global/R4/cv/lean` | CVE | 2025-2026 |
| CY | Cyprus | `global/R5/cy/lean` | EUR | 2025-2026 |
| CZ | Czechia | `global/europe/cz/lean` | CZK | 2025-2026 |
| DE | Germany | `global/europe/de/lean` | EUR | 2025-2026 |
| DJ | Djibouti | `global/R4/dj/lean` | DJF | 2025-2026 |
| DK | Denmark | `global/europe/dk/lean` | DKK | 2022-2026 |
| DM | Dominica | `global/americas/dm/lean` | XCD | 2025-2026 |
| DO | Dominican Republic | `global/americas/do/lean` | DOP | 2025-2026 |
| DZ | Algeria | `global/R5/dz/lean` | DZD | 2025-2026 |
| EC | Ecuador | `global/americas/ec/lean` | USD | 2025-2026 |
| EE | Estonia | `global/europe/ee/lean` | EUR | 2025-2026 |
| EG | Egypt | `global/R5/eg/lean` | EGP | 2025-2026 |
| ER | Eritrea | `global/R4/er/lean` | ERN | 2025-2026 |
| ES | Spain | `global/europe/es/lean` | EUR | 2022-2026 |
| ET | Ethiopia | `global/R4/et/lean` | ETB | 2025-2026 |
| FI | Finland | `global/europe/fi/lean` | EUR | 2025-2026 |
| FJ | Fiji | `global/asiapac/fj/lean` | FJD | 2025-2026 |
| FM | Micronesia | `global/asiapac/fm/lean` | USD | 2025-2026 |
| FR | France | `global/europe/fr/lean` | EUR | 2024-2026 |
| GA | Gabon | `global/R4/ga/lean` | XAF | 2025-2026 |
| GD | Grenada | `global/americas/gd/lean` | XCD | 2025-2026 |
| GE | Georgia | `global/R5/ge/lean` | GEL | 2025-2026 |
| GG | Guernsey | `global/europe/gg/lean` | GBP | 2025-2026 |
| GH | Ghana | `global/R4/gh/lean` | GHS | 2025-2026 |
| GM | The Gambia | `global/R4/gm/lean` | GMD | 2025-2026 |
| GN | Guinea | `global/R4/gn/lean` | GNF | 2025-2026 |
| GQ | Equatorial Guinea | `global/R4/gq/lean` | XAF | 2025-2026 |
| GR | Greece | `global/europe/gr/lean` | EUR | 2025-2026 |
| GT | Guatemala | `global/americas/gt/lean` | GTQ | 2025-2026 |
| GW | Guinea-Bissau | `global/R4/gw/lean` | XOF | 2025-2026 |
| GY | Guyana | `global/americas/gy/lean` | GYD | 2025-2026 |
| HN | Honduras | `global/americas/hn/lean` | HNL | 2025-2026 |
| HR | Croatia | `global/europe/hr/lean` | EUR | 2025-2026 |
| HT | Haiti | `global/americas/ht/lean` | HTG | 2025-2027 |
| HU | Hungary | `global/europe/hu/lean` | HUF | 2022-2026 |
| ID | Indonesia | `global/asiapac/id/lean` | IDR | 2025-2026 |
| IE | Ireland | `global/europe/ie/lean` | EUR | 2025-2026 |
| IL | Israel | `global/R5/il/lean` | ILS | 2025-2026 |
| IM | Isle of Man | `global/europe/im/lean` | GBP | 2025-2026 |
| IN | India | `global/asiapac/in/lean` | INR | 2025-2026 |
| IQ | Iraq | `global/R5/iq/lean` | IQD | 2025-2026 |
| IR | Iran | `global/asiapac/ir/lean` | IRR | 2025-2026 |
| IS | Iceland | `global/europe/is/lean` | ISK | 2025-2026 |
| IT | Italy | `global/europe/it/lean` | EUR | 2025-2026 |
| JE | Jersey | `global/europe/je/lean` | GBP | 2025-2026 |
| JM | Jamaica | `global/americas/jm/lean` | JMD | 2025-2026 |
| JO | Jordan | `global/R5/jo/lean` | JOD | 2025-2026 |
| JP | Japan | `global/asiapac/jp/lean` | JPY | 2025-2026 |
| KE | Kenya | `global/R4/ke/lean` | KES | 2025-2026 |
| KG | Kyrgyzstan | `global/asiapac/kg/lean` | KGS | 2025-2026 |
| KH | Cambodia | `global/asiapac/kh/lean` | KHR | 2025-2026 |
| KI | Kiribati | `global/asiapac/ki/lean` | AUD | 2025-2026 |
| KM | Comoros | `global/R4/km/lean` | KMF | 2025-2026 |
| KN | Saint Kitts and Nevis | `global/americas/kn/lean` | XCD | 2025-2026 |
| KP | Democratic People's Republic of Korea | `global/asiapac/kp/lean` | KPW | 2025-2026 |
| KR | South Korea | `global/asiapac/kr/lean` | KRW | 2025-2026 |
| KW | Kuwait | `global/R5/kw/lean` | KWD | 2025-2026 |
| KZ | Kazakhstan | `global/asiapac/kz/lean` | KZT | 2025-2026 |
| LA | Laos | `global/asiapac/la/lean` | LAK | 2025-2026 |
| LB | Lebanon | `global/R5/lb/lean` | LBP | 2025-2026 |
| LC | Saint Lucia | `global/americas/lc/lean` | XCD | 2025-2026 |
| LI | Liechtenstein | `global/europe/li/lean` | CHF | 2025-2026 |
| LK | Sri Lanka | `global/asiapac/lk/lean` | LKR | 2025-2026 |
| LR | Liberia | `global/R4/lr/lean` | LRD | 2025-2026 |
| LS | Lesotho | `global/R4/ls/lean` | LSL | 2025-2026 |
| LT | Lithuania | `global/europe/lt/lean` | EUR | 2025-2026 |
| LU | Luxembourg | `global/europe/lu/lean` | EUR | 2025-2026 |
| LV | Latvia | `global/europe/lv/lean` | EUR | 2022-2026 |
| LY | Libya | `global/R5/ly/lean` | LYD | 2025-2026 |
| MA | Morocco | `global/R5/ma/lean` | MAD | 2025-2026 |
| MC | Monaco | `global/europe/mc/lean` | EUR | 2025-2026 |
| MD | Moldova | `global/europe/md/lean` | MDL | 2025-2026 |
| ME | Montenegro | `global/europe/me/lean` | EUR | 2025-2026 |
| MG | Madagascar | `global/R4/mg/lean` | MGA | 2025-2026 |
| MH | Marshall Islands | `global/asiapac/mh/lean` | USD | 2025-2026 |
| MK | North Macedonia | `global/europe/mk/lean` | MKD | 2025-2026 |
| ML | Mali | `global/R4/ml/lean` | XOF | 2025-2026 |
| MM | Myanmar | `global/asiapac/mm/lean` | MMK | 2025-2026 |
| MN | Mongolia | `global/asiapac/mn/lean` | MNT | 2025-2026 |
| MR | Mauritania | `global/R4/mr/lean` | MRU | 2025-2026 |
| MT | Malta | `global/europe/mt/lean` | EUR | 2025-2026 |
| MU | Mauritius | `global/R4/mu/lean` | MUR | 2025-2026 |
| MV | Maldives | `global/asiapac/mv/lean` | MVR | 2025-2026 |
| MW | Malawi | `global/R4/mw/lean` | MWK | 2025-2026 |
| MX | Mexico | `global/americas/mx/lean` | MXN | 2025-2026 |
| MY | Malaysia | `global/asiapac/my/lean` | MYR | 2025-2026 |
| MZ | Mozambique | `global/R4/mz/lean` | MZN | 2025-2026 |
| NA | Namibia | `global/R4/na/lean` | NAD | 2025-2026 |
| NE | Niger | `global/R4/ne/lean` | XOF | 2025-2026 |
| NG | Nigeria | `global/R4/ng/lean` | NGN | 2025-2026 |
| NI | Nicaragua | `global/americas/ni/lean` | NIO | 2025-2026 |
| NL | Netherlands | `global/europe/nl/lean` | EUR | 2025-2026 |
| NO | Norway | `global/europe/no/lean` | NOK | 2025-2026 |
| NP | Nepal | `global/asiapac/np/lean` | NPR | 2025-2026 |
| NR | Nauru | `global/asiapac/nr/lean` | AUD | 2025-2026 |
| NZ | New Zealand | `global/asiapac/nz/lean` | NZD | 2024-2026 |
| OM | Oman | `global/R5/om/lean` | OMR | 2025-2026 |
| PA | Panama | `global/americas/pa/lean` | PAB | 2025-2026 |
| PE | Peru | `global/americas/pe/lean` | PEN | 2025-2026 |
| PG | Papua New Guinea | `global/asiapac/pg/lean` | PGK | 2025-2026 |
| PH | Philippines | `global/asiapac/ph/lean` | PHP | 2025-2026 |
| PK | Pakistan | `global/asiapac/pk/lean` | PKR | 2025-2026 |
| PL | Poland | `global/europe/pl/lean` | PLN | 2022-2026 |
| PS | Palestine | `global/R5/ps/lean` | ILS | 2025-2026 |
| PT | Portugal | `global/europe/pt/lean` | EUR | 2025-2026 |
| PW | Palau | `global/asiapac/pw/lean` | USD | 2025-2026 |
| PY | Paraguay | `global/americas/py/lean` | PYG | 2025-2026 |
| QA | Qatar | `global/R5/qa/lean` | QAR | 2025-2026 |
| RO | Romania | `global/europe/ro/lean` | RON | 2025-2026 |
| RS | Serbia | `global/europe/rs/lean` | RSD | 2025-2026 |
| RU | Russia | `global/europe/ru/lean` | RUB | 2025-2026 |
| RW | Rwanda | `global/R4/rw/lean` | RWF | 2025-2026 |
| SA | Saudi Arabia | `global/R5/sa/lean` | SAR | 2025-2026 |
| SB | Solomon Islands | `global/asiapac/sb/lean` | SBD | 2025-2026 |
| SC | Seychelles | `global/R4/sc/lean` | SCR | 2025-2026 |
| SD | Sudan | `global/R5/sd/lean` | SDG | 2025-2026 |
| SE | Sweden | `global/europe/se/lean` | SEK | 2024-2026 |
| SG | Singapore | `global/asiapac/sg/lean` | SGD | 2025-2026 |
| SI | Slovenia | `global/europe/si/lean` | EUR | 2022-2026 |
| SK | Slovakia | `global/europe/sk/lean` | EUR | 2025-2026 |
| SL | Sierra Leone | `global/R4/sl/lean` | SLE | 2025-2026 |
| SM | San Marino | `global/europe/sm/lean` | EUR | 2025-2026 |
| SN | Senegal | `global/R4/sn/lean` | XOF | 2025-2026 |
| SO | Somalia | `global/R4/so/lean` | USD | 2025-2026 |
| SR | Suriname | `global/americas/sr/lean` | SRD | 2025-2026 |
| SS | South Sudan | `global/R4/ss/lean` | SSP | 2025-2026 |
| ST | Sao Tome and Principe | `global/R4/st/lean` | STN | 2025-2026 |
| SV | El Salvador | `global/americas/sv/lean` | USD | 2025-2026 |
| SY | Syria | `global/R5/sy/lean` | SYP | 2025-2026 |
| SZ | Eswatini | `global/R4/sz/lean` | SZL | 2025-2026 |
| TD | Chad | `global/R4/td/lean` | XAF | 2025-2026 |
| TG | Togo | `global/R4/tg/lean` | XOF | 2025-2026 |
| TH | Thailand | `global/asiapac/th/lean` | THB | 2025-2026 |
| TJ | Tajikistan | `global/asiapac/tj/lean` | TJS | 2025-2026 |
| TL | Timor-Leste | `global/asiapac/tl/lean` | USD | 2025-2026 |
| TM | Turkmenistan | `global/asiapac/tm/lean` | TMT | 2025-2026 |
| TN | Tunisia | `global/R5/tn/lean` | TND | 2025-2026 |
| TO | Tonga | `global/asiapac/to/lean` | TOP | 2025-2026 |
| TR | Türkiye | `global/R5/tr/lean` | TRY | 2022-2026 |
| TT | Trinidad and Tobago | `global/americas/tt/lean` | TTD | 2025-2026 |
| TV | Tuvalu | `global/asiapac/tv/lean` | AUD | 2025-2026 |
| TW | Taiwan | `global/asiapac/tw/lean` | TWD | 2025-2026 |
| TZ | Tanzania | `global/R4/tz/lean` | TZS | 2025-2026 |
| UA | Ukraine | `global/europe/ua/lean` | UAH | 2025-2026 |
| UG | Uganda | `global/R4/ug/lean` | UGX | 2025-2027 |
| UK | United Kingdom | `global/europe/uk/lean` | GBP | 2024-2026 |
| US | United States | `global/americas/us/lean` | USD | 2025-2026 |
| UY | Uruguay | `global/americas/uy/lean` | UYU | 2025-2026 |
| UZ | Uzbekistan | `global/asiapac/uz/lean` | UZS | 2025-2026 |
| VA | Holy See | `global/europe/va/lean` | EUR | 2025-2026 |
| VC | Saint Vincent and the Grenadines | `global/americas/vc/lean` | XCD | 2025-2026 |
| VE | Venezuela | `global/americas/ve/lean` | VES | 2025-2026 |
| VN | Viet Nam | `global/asiapac/vn/lean` | VND | 2025-2026 |
| VU | Vanuatu | `global/asiapac/vu/lean` | VUV | 2025-2026 |
| WS | Samoa | `global/asiapac/ws/lean` | WST | 2025-2026 |
| XK | Kosovo | `global/europe/xk/lean` | EUR | 2025-2026 |
| YE | Yemen | `global/R5/ye/lean` | YER | 2025-2026 |
| ZA | South Africa | `global/R4/za/lean` | ZAR | 2025-2026 |
| ZM | Zambia | `global/R4/zm/lean` | ZMW | 2025-2026 |
| ZW | Zimbabwe | `global/R4/zw/lean` | ZWG | 2025-2026 |

</details>

## Reporting a model error

Open an issue. A report that can be acted on has:

- the country code and tax year;
- the provision: act, article and the official address of the text;
- one concrete case: the input line, the figure the law gives for it with the arithmetic, and the figure the model gives;
- the commit you built.

A difference from another calculator is a lead, not yet an error: the models follow the statute, so say what the law
requires.

## Reading the history

A snapshot is committed every five minutes in which a model changed. The message names the countries and shared files
touched; "not yet described" marks a snapshot whose changes have not been summarised by hand. To follow one country:

```
git log --oneline -- global/europe/ee/lean
```

## Status

Public working history. The models are under active correction: many rules have been read against the statute and
tested against independent referees, many have not. Treat no output as tax advice.

## Licence

CC0 1.0 Universal (public domain dedication); see `LICENSE`.
