#!/usr/bin/env python3
"""MF4 composer patch h: the owner whose CFC income goes to its line as keys gets a residence line in phase 2 (a
zero-amount foreign item marks it)."""
import sys
p = sys.argv[1]
s = open(p).read()
old = '''                    s.notes.append(f"controlled foreign company of {O.id}: income and taxes passed to its line "
                                   f"({', '.join(got) or 'nothing'}; ETR {etr / 100:.1f} %)")
                    continue
'''
new = '''                    s.notes.append(f"controlled foreign company of {O.id}: income and taxes passed to its line "
                                   f"({', '.join(got) or 'nothing'}; ETR {etr / 100:.1f} %)")
                    if got:     # the owner's line is re-run with the keys (phase 2 runs lines with foreign items)
                        O.foreign.append({"i": None, "kind": "cfc", "char": "business", "amount": 0, "src": s.cc,
                                          "res": O.cc, "pk": None, "person": a[1], "stakeBp": share, "withheld": 0,
                                          "relief": "credit", "cfc": s.id, "whtWhy": "CFC income passed as keys"})
                    continue
'''
assert s.count(old) == 1
s = s.replace(old, new)
open(p, "w").write(s)
print("patched h")
