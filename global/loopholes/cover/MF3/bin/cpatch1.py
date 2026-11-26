#!/usr/bin/env python3
"""MF3 composer patch 1 (BS9 item 4): the second residence line of a dual-resident company (no tie-breaker) reads the
company's amounts converted into the second country's currency and carries what the flows added to the company."""
import sys
p = sys.argv[1]
s = open(p).read()
old_call = """            apply_flows(D, sc, self.nodes, self.alias, self.notes, Y, self.treaties)
            pass_through(D, sc, self.nodes, self.alias, self.notes, Y)
"""
new_call = """            apply_flows(D, sc, self.nodes, self.alias, self.notes, Y, self.treaties)
            pass_through(D, sc, self.nodes, self.alias, self.notes, Y)
            mirror_twins(self.nodes)
"""
assert s.count(old_call) == 1
s = s.replace(old_call, new_call)
anchor = "def stake_of(nodes, alias, holder, held):"
assert s.count(anchor) == 1
fn = '''def mirror_twins(nodes):
    """A company resident in two countries with no tie-breaker is taxed by both on the same profit: its second
    residence line (`<id>@<cc>`) gets the company's amounts and what the flows added to it (profit, income records,
    company keys), converted from the first country's currency into the second's at the 2025 average rates (the
    amounts were read in the second country's currency before)."""
    for n2 in list(nodes.values()):
        src = nodes.get(getattr(n2, "twin", None) or "")
        if src is None or n2.kind == "household" or src.kind == "household":
            continue
        a, b = cur_of(src.cc), cur_of(n2.cc)
        f = (FX[a] / FX[b]) if (a and b and a != b and FX.get(a) and FX.get(b)) else 1.0
        if f != 1.0:
            n2.spec = _scale_in(src.spec, f)
            n2.notes.append(f"amounts converted {a} -> {b} at the 2025 average rates")
        for k, v in src.add.items():
            n2.add[k] = n2.add.get(k, 0) + (v if k == "participationBp" else cv(v, src.cc, n2.cc))
        for k, lst in src.lists.items():
            n2.lists[k] = n2.lists.get(k, []) + [_scale_in(x, f) for x in lst]
        for k, v in src.cattrs.items():
            n2.cattrs.setdefault(k, cv(v, src.cc, n2.cc) if REG is not None and REG.amount("company", k)
                                 and isinstance(v, (int, float)) and not isinstance(v, bool) else v)


'''
s = s.replace(anchor, fn + anchor)
open(p, "w").write(s)
print("patched")
