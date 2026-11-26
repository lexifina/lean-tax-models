#!/usr/bin/env python3
"""MF4 composer patch d (GA-009 rest): a CFC rule may say how the inclusion is taxed at the owner (`char`)."""
import sys
p = sys.argv[1]
s = open(p).read()
old = '''                O.foreign.append({"i": None, "kind": "cfc", "char": "dividend" if O.kind == "household" else "business",'''
new = '''                O.foreign.append({"i": None, "kind": "cfc",
                                  "char": r.get("char") or ("dividend" if O.kind == "household" else "business"),'''
assert s.count(old) == 1
s = s.replace(old, new)
open(p, "w").write(s)
print("patched d")
