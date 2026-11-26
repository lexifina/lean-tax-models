#!/usr/bin/env python3
"""apply or revert a CXX patch spec: {"root": dir, "edits": [{"file": rel, "replace": [[old, new], ...]} |
{"file": rel, "create": text}]}; backups go to <bak>/; every old string must occur exactly once."""
import json, os, sys, shutil
spec = json.load(open(sys.argv[2]))
bak = sys.argv[3]
root = spec["root"]
if sys.argv[1] == "apply":
    os.makedirs(bak, exist_ok=True)
    texts = {}
    for e in spec["edits"]:
        p = os.path.join(root, e["file"])
        if "create" in e:
            if os.path.exists(p) and p not in texts:
                texts[p] = open(p, encoding="utf-8").read()
            texts.setdefault(p, None)
            continue
        t = texts.get(p) or open(p, encoding="utf-8").read()
        for old, new in e["replace"]:
            n = t.count(old)
            if n != 1:
                sys.exit(f"patch: {e['file']}: old string occurs {n} times: {old[:120]!r}")
            t = t.replace(old, new)
        texts[p] = t
    man = []
    for e in spec["edits"]:
        p = os.path.join(root, e["file"])
        b = os.path.join(bak, e["file"].replace("/", "__"))
        if os.path.exists(p) and not os.path.exists(b):
            shutil.copy2(p, b)
            man.append([p, b])
        elif not os.path.exists(p):
            man.append([p, None])
    json.dump(man, open(os.path.join(bak, "manifest.json"), "w"))
    for e in spec["edits"]:
        p = os.path.join(root, e["file"])
        t = e["create"] if "create" in e else texts[p]
        with open(p, "w", encoding="utf-8", newline="\n") as f:
            f.write(t)
    print("patch applied:", ", ".join(e["file"] for e in spec["edits"]))
else:
    man = json.load(open(os.path.join(bak, "manifest.json")))
    for p, b in man:
        if b:
            shutil.copy2(b, p)
        elif os.path.exists(p):
            os.remove(p)
    print("patch reverted")
