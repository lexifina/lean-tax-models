#!/usr/bin/env python3
"""lg.py FILE REGEX [WIDTH=300] [MAX=12]: print matches with surrounding text (one line each)."""
import re, sys
f, pat = sys.argv[1], sys.argv[2]
w = int(sys.argv[3]) if len(sys.argv) > 3 else 300
mx = int(sys.argv[4]) if len(sys.argv) > 4 else 12
t = open(f, errors="ignore").read()
t = re.sub(r"\s+", " ", t)
n = 0
for m in re.finditer(pat, t, re.I):
    a = max(0, m.start() - w // 3); b = min(len(t), m.end() + w)
    print(f"@{m.start()}: ...{t[a:b]}...")
    n += 1
    if n >= mx: break
print(f"[{n} shown]")
