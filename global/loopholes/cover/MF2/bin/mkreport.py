#!/usr/bin/env python3
"""mkreport.py: cover/MF2/REPORT.md from FIXED.jsonl and the final diffs (work/diff/<cc>.json)."""
import json, os, collections, datetime
MF2 = os.path.expanduser("global/loopholes/cover/MF2")
fx = [json.loads(l) for l in open(os.path.join(MF2, "FIXED.jsonl")) if l.strip()]
by = collections.OrderedDict()
for f in fx:
    by.setdefault(f["country"], []).append(f)
rows = []
for cc, fs in by.items():
    d = json.load(open(os.path.join(MF2, "work", "diff", f"{cc.lower()}.json")))
    errs = "; ".join(sorted(set(f["error"].split(" (")[0] for f in fs)))
    rows.append(f"| {cc} | {errs} | {d['total']['lines']} | {d['total']['moved']} | {d['total']['explained']} | {d['unexplained']} |")
now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
T = f"""# MF2 report: statutory corrections to the tax models, second pass

{now}. Brief: `cover/MF/BRIEF.md` (same rules) with the MF2 item list. Fix log: `FIXED.jsonl` ({len(fx)} lines,
{len(by)} countries); evidence per country: `changes/<cc>.md` (JP source fix: `changes/jp_homeloan.md`).

## What was fixed

| country | fixes | test lines | moved | explained | unexplained |
|---|---|---|---|---|---|
""" + "\n".join(rows) + """

* Self-employed social contributions (item 1, ERRORS.md E10): BR, RU, IT, ES, GR, PH, TR, IL, BG, DZ, and JP (the
  model's national pension, behind the opt-in `nationalInsurance` key, now owed by default). With the income-tax
  deduction of the contribution where the statute gives it plainly: BR, IT, ES, RU, IL (52 % of national insurance), JP.
  Rates, minimum and maximum bases from the social-security statutes and the 2025 / 2026 official tables named in
  each changes file.
* Unlisted-share gains (item 2, E9): PK (ITO s. 37, at the scale), MX (LISR art. 120, averaging over the years held).
* Item 3: CM business and rental income (CGI art. 69 (2), 17, 71, 48: 33 %, rent net of 30 %); GA rent (the model's own
  taxe spéciale immobilière sur les loyers now reads the household rent); VC personal income tax (Cap. 435 Fifth
  Schedule as amended 2023, allowance XCD 25,000) replaces the stub.
* Item 4 (blind5): BS9 1: GM 2025 and KI 2025/2026 list their income-tax stub as grade C in `unsupported`
  ("1100 incomeTax: <year> not modelled (grade C ...)"); VC now computes the tax.
* reviewer: JP `homeLoanBalance` reaches the housing-loan credit (source fix in HouseholdConcepts.lean, act
  `aliasAdult`; class and move-in year stay adult keys).
* reviewer: US 2026 key: the federal 1 % floor on corporate contributions (P.L. 119-21 § 70426) no longer lowers
  the California franchise-tax deduction (R&TC § 24357, no floor): source fix in CxeConcepts.lean (`params26CA`,
  `wrapCA`); 2026 company lines with contributions move on the California charge only.

## How

* The MF layers are extended, not bypassed: `cover/MF2/work/cfg/<cc>.json` is MF's config plus the MF2 fixes
  (`"by": "MF2"`), `cover/MF2/bin/mf_gen.py` (MF's generator; adds `doc2` and grade-C `unsupported` notes) rewrites
  `<Ns>/MF.lean`; Main.lean keeps running `<Ns>.MF.dated` (new layers the same way where MF had none: IT, ES, TR, CM,
  PK, VC, GA, GM, KI). Every rule reads the year's own model, so the 2025 model and the 2026 key are both corrected.
* Tests: every input set of the compat harness (legacy grid, global grid, kernel extras, results/cases, FT grids; each
  global set also moved to 2026), the MF probe lines and fix-specific lines (`_extra_lines`), run with the exe before
  MF2 (`.preMF2`) and the current exe (`bin/finalize2.py` -> `mf_diff.py`). A moved line is explained only when a
  fix's trigger holds and every moved charge is that fix's; otherwise only `covered`/`notModelled` (a heading newly
  covered) or `unsupported` (grade-C note) may move. Unexplained moved outputs: 0 in every model above. Each country's
  edit-build-test cycle held `cover/locks/<cc>.lock` and the CC spelling.

## Published figures the fixes may move

* Household totals and effective rates with self-employment income in BR, RU, IT, ES, GR, PH, TR, IL, BG, DZ, JP
  (contributions now charged; the global grid's self-employed households moved in all of them), CM (business and
  rental income), GA (rent), VC (every household with income above XCD 25,000: the income tax was 0).
* Share-sale lines in PK and MX; JP lines with `homeLoanBalance`; US 2026 company lines with `charitableDonations`
  (California tax lower than after CX2's change); GM/KI `unsupported` lists (no amount).
* FT test agreement: no FT grid charge moved (grids moved only `covered`/`notModelled` where 2300 is newly covered).
* Loophole-search baselines resting on these zeros (self-employment as a zero-contribution channel in these countries,
  VC as a zero-income-tax residence, unlisted-share sales in PK and MX) should be re-run.

## Not fixed (open), with the reason

* FR self-employed contributions: the official rate pages (URSSAF, CLEISS) refused the connection; the regime has
  eight contributions and the 2025/2026 assiette reform, not done from memory.
* Other models without self-employed contributions: DE (health insurance compulsory but the choice of a private
  insurer; no statutory pension for most self-employed), CN, MX, TH, VN (voluntary schemes), AR (monthly indexed
  categories), CL (Ley 21.133 partial-coverage schedule), TW, MA, TN, EG, UY and the smaller European states: official
  tables not reached in the time box. JP national health insurance needs the municipality's rates (input exists).
* Unlisted-share gains elsewhere: many zeros are the statute (BE, CH, CY, HR, MY, NZ, SG, TR after two years, Gulf
  states); the rest (EG, NG, KZ, UZ, BD, MK, MD ...) need their gains provisions read; MT, MX-listed and others flag
  disposals as not modelled.
* OHADA states other than CM and GA: CF, TD, CG, KM, DJ (held CGIs) tax rent and business income in the IRPP's net
  global income at the scale, but the models' IRPP computes wages only (wage-only deductions), so stacking would
  misstate them; BJ, BF, ML, NE, GN, CI, TG, GW, GQ: codes not held or not legible.
* Employer pension-contribution cap: the flow is the composer's (`cover/bin`, held by CP): not editable now.
* ER 2025 stub: its Main.lean runs `globalMain` (not a dated model), so the layer generator cannot wrap it; needs the
  same grade-C note by hand or by the model's owner.
* BS8 (generic candidates: negative totals, ladders) were not individually actionable in the box; BS9 items 2-8 are
  composer issues (CP).
"""
open(os.path.join(MF2, "REPORT.md"), "w").write(T)
print("ok", len(rows))
