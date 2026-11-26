#!/usr/bin/env python3
"""MF4 composer patch e (MF3 open item): a dual-resident individual's second residence line reads the person's
amounts converted into the second country's currency, with what the flows added."""
import sys
p = sys.argv[1]
s = open(p).read()
old = '''    for n2 in list(nodes.values()):
        src = nodes.get(getattr(n2, "twin", None) or "")
        if src is None or n2.kind == "household" or src.kind == "household":
            continue
        a, b = cur_of(src.cc), cur_of(n2.cc)
        f = (FX[a] / FX[b]) if (a and b and a != b and FX.get(a) and FX.get(b)) else 1.0
'''
new = '''    for n2 in list(nodes.values()):
        src = nodes.get(getattr(n2, "twin", None) or "")
        if src is None:
            continue
        a, b = cur_of(src.cc), cur_of(n2.cc)
        f = (FX[a] / FX[b]) if (a and b and a != b and FX.get(a) and FX.get(b)) else 1.0
        if n2.kind == "household" or src.kind == "household":
            if n2.kind != "household" or src.kind != "household":
                continue
            # an individual resident in two countries with no tie-breaker: the second residence line taxes the same
            # person's worldwide income: the amounts in the second country's currency, plus what the flows landed
            if f != 1.0:
                n2.spec = _scale_in(src.spec, f)
                n2.notes.append(f"amounts converted {a} -> {b} at the 2025 average rates")
            for d2, d1 in ((n2.wages, src.wages), (n2.se, src.se), (n2.pension, src.pension)):
                for q, v in d1.items():
                    d2[q] = d2.get(q, 0) + cv(v, src.cc, n2.cc)
            for k, v in src.add.items():
                n2.add[k] = n2.add.get(k, 0) + cv(v, src.cc, n2.cc)
            for k, lst in src.lists.items():
                n2.lists[k] = n2.lists.get(k, []) + [_scale_in(x, f) for x in lst]
            for q, d in src.fattrs.items():
                t = n2.fattrs.setdefault(q, {})
                for k, v in d.items():
                    t.setdefault(k, cv(v, src.cc, n2.cc) if REG is not None and REG.amount("adult", k)
                                 and isinstance(v, (int, float)) and not isinstance(v, bool) else v)
            n2.payers += list(src.payers)
            continue
'''
assert s.count(old) == 1
s = s.replace(old, new)
open(p, "w").write(s)
print("patched e")
