#!/usr/bin/env python3
"""changes/us.md and the FIXED.jsonl line for the US California contribution-floor source fix (diff work/diff/us.json)."""
import json, os, datetime
MF2 = os.path.expanduser("global/loopholes/cover/MF2")
dj = json.load(open(os.path.join(MF2, "work", "diff", "us.json")))
L = ["# US: statutory correction (MF2): the 2026 federal floor on corporate contributions stays federal", "",
     f"Model `americas/us`; old exe `{os.path.basename(dj['old'])}`, new exe `{os.path.basename(dj['new'])}`; run {dj['at']}.", "",
     "## Provision", "",
     "IRC § 170 (b) (2) (A) as amended by P.L. 119-21 § 70426 (taxable years beginning after 31 December 2025): a corporation "
     "deducts contributions only to the extent they exceed 1 % and do not exceed 10 % of taxable income. CX2 applied it in the "
     "2026 key (UsGlobal/CxeConcepts.lean, `params26`), but the concept layer adjusts the company line every corporate family "
     "reads, so the California franchise tax also lost the first 1 %. California: Rev. & Tax. Code § 24357 allows contributions "
     "up to 10 % of net income computed without the deduction, with no floor (California does not conform to P.L. 119-21). Fix "
     "(source, under the country locks; backup in work/srcbak/): `params26CA` (= `params26` with the § 24357 contribution rule) "
     "and `wrapCA`, which reads the family \"1200 California corporation franchise tax\" through `params26CA` and every other "
     "family through `params26`; the 2025 model is unchanged (no floor in either).", "",
     "## Test sets (old exe vs new exe, both years)", "",
     f"Lines {dj['total']['lines']}, moved {dj['total']['moved']}, explained {dj['total']['explained']}, unexplained {dj['unexplained']}.", "",
     "Trigger: a company line with `charitableDonations` > 0; charges allowed to move: `California corporation franchise tax`.", "",
     "## Moved outputs", ""]
for m in dj["moved"][:40]:
    L.append(f"* {m['set']} `{m['id']}`: total {m['total'][0]} -> {m['total'][1]}; " +
             "; ".join(f"{c}: {a} -> {b}" for c, (a, b) in m["charges"].items()))
L += ["", "Expected and found: 2026 company lines with contributions within 10 % now pay the California tax of the line "
      "without the floor (federal tax unchanged); 2025 lines and lines without contributions do not move."]
open(os.path.join(MF2, "changes", "us.md"), "w").write("\n".join(L) + "\n")
with open(os.path.join(MF2, "FIXED.jsonl"), "a") as fo:
    fo.write(json.dumps({"error": "2026 federal 1 % floor on corporate contributions also applied to the California franchise tax",
                         "source": "maintainer (cover/CX2/REPORT.md)", "country": "US", "years": [2026],
                         "provision": "IRC § 170 (b) (2) (A) (P.L. 119-21 § 70426); Cal. Rev. & Tax. Code § 24357",
                         "files": ["americas/us/lean/UsGlobal/CxeConcepts.lean"],
                         "tests_before": {"sets": len(dj["sets"]), "lines": dj["total"]["lines"]},
                         "tests_after": {"lines": dj["total"]["lines"], "moved": dj["total"]["moved"], "explained": dj["total"]["explained"], "unexplained": dj["unexplained"]},
                         "outputs_changed": dj["total"]["moved"], "note": "source fix: params26CA, wrapCA",
                         "at": datetime.datetime.now(datetime.timezone.utc).isoformat()}, ensure_ascii=False) + "\n")
print("us written", dj["total"], dj["unexplained"])
