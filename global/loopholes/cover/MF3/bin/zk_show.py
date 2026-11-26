#!/usr/bin/env python3
"""zk_show.py CC KEY [n] [--exe path]: show how the neutral value of KEY changes the first n failing lines."""
import json, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import zero_key_test as z

cc, key = sys.argv[1], sys.argv[2]
n = int(sys.argv[3]) if len(sys.argv) > 3 and not sys.argv[3].startswith("--") else 2
exe = sys.argv[sys.argv.index("--exe") + 1] if "--exe" in sys.argv else z.META[cc]["exe"]
keys = [k for k in z.concept_keys() if k[0] == key]
base = z.base_lines(cc)
shown = 0
for k, rec, v in keys:
    for b in base:
        x = z.put(b, k, rec, v)
        if x is None:
            continue
        o1, o2 = z.run(exe, [b, x])
        if o1 == o2:
            continue
        j1, j2 = json.loads(o1), json.loads(o2)
        print("==", b.get("id"), k, rec, v)
        for f in sorted(set(j1) | set(j2)):
            if j1.get(f) != j2.get(f) and f != "taxes":
                print("  ", f, json.dumps(j1.get(f))[:300], "->", json.dumps(j2.get(f))[:300])
        t1 = {(c.get("tax"), c.get("event")): c.get("due") for c in j1.get("taxes") or []}
        t2 = {(c.get("tax"), c.get("event")): c.get("due") for c in j2.get("taxes") or []}
        for t in sorted(set(t1) | set(t2), key=str):
            if t1.get(t) != t2.get(t):
                print("   tax", t, t1.get(t), "->", t2.get(t))
        if [c.get("tax") for c in j1.get("taxes") or []] != [c.get("tax") for c in j2.get("taxes") or []] and t1 == t2:
            print("   order of charges differs")
        shown += 1
        if shown >= n:
            sys.exit(0)
