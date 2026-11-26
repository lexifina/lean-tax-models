#!/usr/bin/env python3
"""MF4 composer patch f: a CFC rule may include the controlled entity's other (tested) income in part, with a partial
credit (`tested`: {inclusionBp, creditBp}), besides its passive income in full."""
import sys
p = sys.argv[1]
s = open(p).read()
old = '''                inc = (passive if r.get("income") == "passive" else prof) * share // 10000
                if inc <= 0:
                    continue
'''
new = '''                inc = (passive if r.get("income") == "passive" else prof) * share // 10000
                wtax = tax * inc // prof
                ts = r.get("tested")
                if ts and r.get("income") == "passive":
                    # the other income is included in part (a deduction on it at the owner), with a partial credit
                    oth = max(0, prof - passive) * share // 10000
                    inc_t = oth * int(ts.get("inclusionBp", 10000)) // 10000
                    wtax += tax * inc_t // prof * int(ts.get("creditBp", 10000)) // 10000
                    inc += inc_t
                if inc <= 0:
                    continue
'''
assert s.count(old) == 1
s = s.replace(old, new)
old2 = '''                                  "withheld": cv(tax * inc // prof, s.cc, O.cc), "relief": "credit", "cfc": s.id,'''
new2 = '''                                  "withheld": cv(wtax, s.cc, O.cc), "relief": "credit", "cfc": s.id,'''
assert s.count(old2) == 1
s = s.replace(old2, new2)
open(p, "w").write(s)
print("patched f")
