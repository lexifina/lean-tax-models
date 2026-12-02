# Lean tax models

Lean 4 models of the tax systems of 202 countries and territories, with the shared kernel they import, the
composer that chains entities, payments and years across countries, and the concept layers that give the models
shared inputs.

It is part of [Global law](https://github.com/lexifina/global-law), the world's law in git, and of the Lean
formalisation in its [lean-proofs](https://github.com/lexifina/global-law/tree/main/lean-proofs) folder.

## Related repositories

Three repositories share these models and one source of law.

| Repository | What it holds |
|---|---|
| **lean-tax-models** (this repository) | the Lean 4 models and their shared kernel |
| [tax-calculator-search](https://github.com/lexifina/tax-calculator-search) | official tax calculators run against these models, and the calculator mistakes found (private for now) |
| [tax-code-search](https://github.com/lexifina/tax-code-search) | drafting faults in the text of tax laws: dead references, contradictions, language versions that differ (private for now) |

This repository is a history of the model sources only. It is written by a snapshot job on the build server every
five minutes: one commit per pass in which something changed, with the countries and shared files named in the
message. Tests, held-out test cases, statute texts, results, and tooling folders are not here.

## Layout

| Path | What it is |
|---|---|
| `global/<region>/<cc>/lean/` | one country model (`R4`, `R5`, `europe`, `asiapac`, `americas` are build batches, not geography) |
| `global/<region>/common/`, `kernel/` | shared Lean libraries the models import |
| `global/loopholes/cover/bin/`, `data/`, `registry/`, `shared/` | the composer, its parameter tables and the registry of shared inputs |
| `global/loopholes/cover/CX*`, `CP`, `MF*` | concept layers and their generators |
| `TESTING.md`, `global/FT_TESTING.md`, `API.md` | the test protocol and the model contract |

## Status

Public working history. The models are under active correction: many rules have been read against the statute and
tested against independent referees, many have not. Treat no output as tax advice.

## Licence

CC0 1.0 Universal (public domain dedication); see `LICENSE`.
