#!/usr/bin/env python3
"""MF4 composer patch b (match audit 2: GE-010, GE-031, GA-009). usage: cpatch4b.py <compose.py copy>"""
import sys
p = sys.argv[1]
s = open(p).read()


def rep(old, new, n=1):
    global s
    assert s.count(old) == n, (s.count(old), old[:80])
    s = s.replace(old, new)


# GE-010: a transparent entity's distribution, whatever the flow calls it, is the owner's own profit already taxed
rep('''    if kind == "distribution" and payer_treat == "transparent":
        return "none"''', '''    if kind in ("distribution", "dividend") and payer_treat == "transparent":
        # the owners are taxed on the entity's profit as it arises (their shares); what it pays out to them is not
        # income again (a "dividend" from a partnership is a withdrawal of that profit)
        return "none"''')

# GE-031: a branch's levy is a tax of the branch's state: counted in the totals (the head office's relief as before)
rep('''                if O.cc == n.cc:
                    n.notes.append("branch in its head office's country: no separate line")''', '''                if int(n.spec.get("levy", 0)) and O.cc != n.cc:
                    extra_entry(sc, f"levy@{n.cc}", n.cc, (meta(n.cc) or {}).get("currency"),
                                {"oecd": "1200", "tax": "levy paid by the branch", "event": n.id, "bearer": "entity",
                                 "due": int(n.spec.get("levy", 0)), "statute": "branch `levy` as given (tax of the branch's state)",
                                 "by": "composer"})
                if O.cc == n.cc:
                    n.notes.append("branch in its head office's country: no separate line")''')

# GA-009: an entity's income from abroad counts for the CFC rules (its line leaves foreign inflows out)
rep('''            if s.zero is not None:
                prof = int((s.spec.get("company") or {}).get("profit", 0)) + s.add.get("profit", 0)
            if prof <= 0:''', '''            if s.zero is not None:
                prof = int((s.spec.get("company") or {}).get("profit", 0)) + s.add.get("profit", 0) + \\
                    sum(int(fr.get("amount", 0)) for fr in s.foreign if not fr.get("pe"))
            if prof <= 0:''')
rep('''                    int(getattr(s, "passive_in", 0))
            for owner, share in s.owners:''', '''                    int(getattr(s, "passive_in", 0)) + \\
                    sum(int(fr.get("amount", 0)) for fr in s.foreign
                        if fr.get("char") in ("interest", "royalty", "dividend", "rent") and not fr.get("pe"))
            for owner, share in s.owners:''')
open(p, "w").write(s)
print("patched b")
