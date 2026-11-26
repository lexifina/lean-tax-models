#!/usr/bin/env python3
"""MF4 composer patch g: a CFC rule may pass the controlled entity's income and taxes to company keys the owner's
model computes the inclusion from (`ownerKeys`), instead of a foreign inclusion booked by the composer."""
import sys
p = sys.argv[1]
s = open(p).read()
old = '''                inc = (passive if r.get("income") == "passive" else prof) * share // 10000
                wtax = tax * inc // prof
'''
new = '''                ok = r.get("ownerKeys")
                if ok and O.kind != "household" and O.treat in ("opaque", "model"):
                    # the owner's model computes the inclusion, deduction and credit from these keys
                    pas = max(0, min(passive, prof)) * share // 10000
                    oth = max(0, prof - passive) * share // 10000
                    tp, tt = tax * pas // prof, tax * oth // prof
                    got = []
                    for k, v in ((ok.get("income"), pas - tp), (ok.get("taxes"), tp), (ok.get("testedIncome"), oth - tt),
                                 (ok.get("testedTaxes"), tt)):
                        if k and v > 0:
                            O.cattrs[k] = O.cattrs.get(k, 0) + cv(v, s.cc, O.cc)
                            got.append(k)
                    s.notes.append(f"controlled foreign company of {O.id}: income and taxes passed to its line "
                                   f"({', '.join(got) or 'nothing'}; ETR {etr / 100:.1f} %)")
                    continue
                inc = (passive if r.get("income") == "passive" else prof) * share // 10000
                wtax = tax * inc // prof
'''
assert s.count(old) == 1
s = s.replace(old, new)
open(p, "w").write(s)
print("patched g")
