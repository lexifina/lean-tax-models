#!/usr/bin/env python3
"""final_compare.py CC ...: every test set of relayer.py, the exe before any MF3 change (<exe>.preMF3) against the
current exe; moved lines classified. Writes work/final/<cc>.json and prints one summary line per model."""
import json, os, sys, glob
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import relayer as R  # noqa: E402

SEK = {"businessRevenue", "businessCosts", "farmIncome"}
ATTR = {"childInvestmentIncome"}


def classify(r):
    if not r["charges"]:
        return "order"            # the same charges, rows in another order (concept rows now after MF's)
    if r.get("mf_triggers"):
        return "mf"               # an MF correction whose head the line gives now reaches the concept rule
    if set(r.get("keys", [])) & SEK:
        return "mf-se"            # business income turned into self-employment income by the concept: MF's SE rules apply
    if set(r.get("keys", [])) & ATTR:
        return "mf-attr"          # a child's investment income attributed to the parent: MF's investment-income rules apply
    return "other"


def main():
    os.makedirs(f"{R.MF3}/work/final", exist_ok=True)
    for cc in sys.argv[1:]:
        exe = R.META[cc]["exe"]
        if not os.path.exists(exe + ".preMF3"):
            print(cc, "no .preMF3"); continue
        rel = "/".join(exe.split("/cmp20/global/")[1].split("/")[:2])
        res = R.compare(rel, cc, exe + ".preMF3", exe)
        moved = res["moved_concept"]
        cls = {}
        for r in moved:
            r["class"] = classify(r)
            cls[r["class"]] = cls.get(r["class"], 0) + 1
        nonconcept = res["regress"]
        out = {"cc": cc, "rel": rel, "lines": res["lines"], "sets": res["sets"], "moved_without_concept_key": nonconcept,
               "moved_concept": moved, "classes": cls}
        json.dump(out, open(f"{R.MF3}/work/final/{cc.lower()}.json", "w"), indent=1, ensure_ascii=False)
        print(json.dumps({"cc": cc, "lines": res["lines"], "moved_without_concept_key": len(nonconcept), "concept": cls}), flush=True)


if __name__ == "__main__":
    main()
