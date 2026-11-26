#!/usr/bin/env python3
"""layerprobe.py: for every model whose exe runs CxeConcepts, run CXE's company grid with and without a neutral
concept key ("groupStakeBp": 0, which moves no rule) and report lines whose output differs. A difference means a layer
above CxeConcepts changes the company record that CxeConcepts then rebuilds from the raw line."""
import json, os, re, subprocess, sys, glob
COVER = os.path.expanduser("global/loopholes/cover")
sys.path.insert(0, f"{COVER}/CXE/bin")
import compat  # noqa: E402
META = json.load(open(f"{COVER}/data/meta.json"))
out = {}
for cc in sorted(META):
    exe = META[cc]["exe"]; proj = exe.split("/.lake/")[0]
    mains = glob.glob(f"{proj}/*/Main.lean")
    if not mains: continue
    src = open(mains[0], encoding="utf-8").read()
    if "CxeConcepts" not in src: continue
    body = src[src.index("def main"):]
    outer = bool(re.search(r"CxeConcepts\.wrap[DM] ", body))
    lines = [l for l in compat.grid(cc) if '"entity": "company"' in l]
    with_key = []
    for l in lines:
        j = json.loads(l); j["company"]["groupStakeBp"] = 0; j["id"] += "k"; with_key.append(json.dumps(j))
    r = subprocess.run(["nice", "-n", "10", exe, "--global"], input="\n".join(lines + with_key) + "\n", capture_output=True, text=True, timeout=600)
    res = {}
    for x in r.stdout.splitlines():
        try: j = json.loads(x); res[j["id"]] = j.get("byOecd")
        except Exception: pass
    diff = [json.loads(l)["id"] for l in lines if res.get(json.loads(l)["id"]) != res.get(json.loads(l)["id"] + "k")]
    out[cc] = {"cxe_outermost": outer, "lines": len(lines), "differ": diff}
    if diff: print(cc, "outermost" if outer else "inside", len(diff), "/", len(lines), diff[:6], flush=True)
json.dump(out, open(f"{COVER}/CX3/layerprobe.json", "w"), indent=1)
print("done", len(out), "models;", sum(1 for v in out.values() if v["differ"]), "with differences")
