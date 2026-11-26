#!/usr/bin/env python3
import os, datetime
C = os.path.expanduser("global/loopholes/cover/CHANGES.md")
now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
T = f"""
## {now}: MF2, more statutory corrections in the MF layers (MF2)

The MF layers are extended (config `cover/MF2/work/cfg/<cc>.json` = MF's plus the MF2 fixes; generator
`cover/MF2/bin/mf_gen.py`); Main.lean still runs `<Ns>.MF.dated`, so build further layers on it as before. Extended:
BR, RU, GR, PH, IL, BG, DZ, JP, MX; new MF layers: IT, ES, TR, CM, PK, VC, GA, GM, KI. Self-employed contributions in
BR RU IT ES GR PH TR IL BG DZ JP (with the income-tax deduction in BR IT ES RU IL JP); unlisted-share gains PK MX;
CM business and rental income; GA rent; VC income tax (was a stub); GM/KI stub income tax listed as incomplete in
`unsupported`. Source fixes under the country locks: JP HouseholdConcepts.lean (`aliasAdult`: `homeLoanBalance` reaches
adult 1's `mortgageBalance`); US CxeConcepts.lean (`params26CA`, `wrapCA`: the 2026 federal 1 % contribution floor no
longer applies to the California franchise tax). Outputs change on purpose; evidence `cover/MF2/changes/<cc>.md`, log
`cover/MF2/FIXED.jsonl`, summary `cover/MF2/REPORT.md`.
"""
open(C, "a").write(T)
print("appended")
