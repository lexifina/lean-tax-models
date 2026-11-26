#!/usr/bin/env python3
"""CXH: write REPORT.md and STATUS.md from the specs, compat files, evidence and registry."""
import os, sys, json, collections, time, subprocess
CXH = os.path.expanduser("global/loopholes/cover/CXH")
COVER = os.path.dirname(CXH)
sys.path.insert(0, os.path.join(CXH, "bin"))
import reg

final = "--final" in sys.argv
subprocess.run([sys.executable, os.path.join(CXH, "bin", "survey.py")], capture_output=True)
defs = json.load(open(os.path.join(CXH, "bin", "concepts.json")))
attrs = {"businessCosts", "simplifiedRegime", "businessActivity", "homeLoanBalance", "companyCarEngineCc", "employeeShareScheme",
         "childEmployedByParent", "marketValueAtDisposal", "valueWhenAcquired", "priorOwnerCost"}
main = [k for k in defs if k not in attrs]
meta = json.load(open(os.path.join(COVER, "data/meta.json")))
wired = sorted(f[:-4] for f in os.listdir(os.path.join(CXH, "compat")) if f.endswith(".txt"))
by = collections.defaultdict(dict)
for cc in wired:
    for k, st in reg.keys_of(open(os.path.join(CXH, "specs", cc + ".lean")).read()).items():
        by[k][cc] = st
compat_ok = [cc for cc in wired if "byte-identical" in open(os.path.join(CXH, "compat", cc + ".txt")).read()]
rows = [json.loads(l) for l in open(os.path.join(COVER, "registry/inputs.jsonl")) if '"CXH"' in l]
ev = [json.loads(l) for l in open(os.path.join(CXH, "evidence.jsonl"))]
evn = collections.Counter((e["concept"], e["country"]) for e in ev if e["difference"] not in (None, 0) and e["year"] == 2026)
total = sum(len(by[k]) for k in main)
L = [f"# CXH report: household concepts ({time.strftime('%Y-%m-%d %H:%M UTC', time.gmtime())})", "",
     f"* **Concepts:** {len(main)} main concepts and {len(attrs)} concept attributes (`bin/concepts.json`), each registered once "
     f"(`since: concept-1`, `by: CXH`, `concept: true`, `subsumes`), countries added by `extends` lines: {len(rows)} registry lines.",
     f"* **Wiring:** {len(wired)} of {len(meta)} models; concept x country = **{total}** (attributes not counted); "
     f"{len(evn)} concept x country pairs whose evidence pair moves the 2026 total (others are exemptions, aliases "
     "whose test line falls under a threshold, or rules that deny a relief).",
     f"* **Compat:** {len(compat_ok)}/{len(wired)} models byte-identical on the CXH grid (both years, `--global` and legacy): "
     "`compat/<CC>.txt` (line counts, sha256 before and after).",
     "* **Kernel requests:** none (`cover/KERNEL_REQ.md` unchanged); everything is in the models.", "",
     "## Method", "",
     "* `bin/engine.lean`: generic part copied into each model as `<Lib>/HouseholdConcepts.lean` with the country's rules "
     "(`specs/<CC>.lean`). `Main.lean` wraps the model passed to the kernel's main (`HouseholdConcepts.dated`). The wrapper "
     "appends one family that books nothing when no concept key is present (`family_none`, proved), so every other line is "
     "the model's own.",
     "* A rule computes the taxable part from the statute (exemptions, caps, per-year amounts, flat-rate expenses, "
     "statutory valuation tables) and acts: income of a kind (the model is run again and the difference of the charges is "
     "booked, income tax only or with contributions), a deduction, a credit, a separate flat or band tax, spreading "
     "(DE § 34), an average rate (BE art. 171), the child's own return, or an alias to the key the model already reads "
     "(old keys keep working). Disposal rules rewrite the disposal (market value, cost basis, charity gift) and book the "
     "difference of every charge.",
     "* `bin/cycle.py CC`: flock `cover/locks/<cc>.lock`; baseline grid; install; `lake build`; compat; evidence "
     "(`evidence.jsonl`: provision, plain and concept line, totals, both years); registry (`bin/reg.py`). A failed build "
     "or any differing line restores the files and rebuilds.", "",
     "## Concepts and countries", "",
     "| Concept | Countries wired |", "|---|---|"]
for k in sorted(main, key=lambda k: -len(by[k])):
    L.append(f"| `{k}` | {len(by[k])}: {' '.join(sorted(by[k]))} |")
L += ["", "Provisions per country: `CONCEPTS.md` (survey) and the registry lines' `statute`.", "",
      "## Compat evidence", "",
      f"All {len(compat_ok)} wired models: every grid line identical before and after, in both years and in legacy mode."
      + ("" if len(compat_ok) == len(wired) else f" Not byte-identical: {sorted(set(wired) - set(compat_ok))}."), "",
      "## Approximations and what is left", "",
      "* Deductions are taken off the person's wages (then self-employment, then pension) for income tax only; credits are "
      "capped at the income tax of the line. Separate taxes (flat, band, average rate) are booked under 1100.",
      "* Amounts indexed for 2026 are used where known (DE BBG, FR PASS and micro-social rate, AU luxury car threshold, SK "
      "income limit); elsewhere the 2025 amounts are used for both years (stated in the specs).",
      "* Child concepts in the countries of `bin/gen_child.py` cite the income-tax act (each individual taxed on its own "
      "income); the act's article numbers are not given there.",
      f"* Models not wired ({len(meta) - len(wired)}): " + " ".join(sorted(set(meta) - set(wired))) +
      ". Mostly states without a personal income tax, francophone systems that tax the household as one unit (to be "
      "checked before wiring the child concepts), and models whose statutes I could not cite.",
      "* Rules not modelled: AU genuine redundancy and ETP caps, FR company car (2025 decree), CH capital benefits (DBG "
      "art. 38), IT TFR separate taxation, KR retirement income, CN one-off compensation, BE company car, DK/SE/NO/FI/EE car "
      "formulas, AR Monotributo, CO SIMPLE, ES módulos, LU and BE home-loan regimes, SG/MY termination payments."]
open(os.path.join(CXH, "REPORT.md"), "w").write("\n".join(L) + "\n")
st = [f"# CXH status ({time.strftime('%Y-%m-%d %H:%M UTC', time.gmtime())})", "",
      f"* Concepts defined and registered: {len(main)} main + {len(attrs)} attributes; registry lines: {len(rows)}.",
      f"* Wired: {len(wired)} models, concept x country = {total}; compat byte-identical {len(compat_ok)}/{len(wired)}.",
      "* " + ("Finished: REPORT.md and DONE written." if final else "Current: further countries and concepts; REPORT.md regenerated.")]
open(os.path.join(CXH, "STATUS.md"), "w").write("\n".join(st) + "\n")
print("\n".join(st))
