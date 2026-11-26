#!/usr/bin/env python3
"""MF4 composer patch c (MF3 item: employer pension-contribution cap). usage: cpatch4c.py <compose.py copy>"""
import sys
p = sys.argv[1]
s = open(p).read()
old = '''        if kind in ("loan", "loanRepayment", "capitalReturn") or char == "none":
            if kind == "capitalReturn":'''
new = '''        if kind == "pensionContribution" and R.treat == "household" and P is not None and not cross and \
                P.treat in ("opaque", "model", "pe", "transparent") and REG is not None and not off("flows"):
            # an employer's contribution to its employee's pension scheme reaches the employee's line as
            # adult.employerPensionContribution: the employee's model applies its statute (exempt up to a cap, the
            # excess as earnings or an allowance charge, e.g. UK FA 2004 s. 227, IN s. 17 (2) (vii), DE EStG s. 3 Nr. 63)
            t = R.fattrs.setdefault(dst[1], {})
            t["employerPensionContribution"] = int(t.get("employerPensionContribution", 0)) + amt
            R.notes.append(f"flow {i}: employer pension contribution {amt} passed to the employee's line")
        if kind in ("loan", "loanRepayment", "capitalReturn") or char == "none":
            if kind == "capitalReturn":'''
assert s.count(old) == 1
s = s.replace(old, new)
open(p, "w").write(s)
print("patched c")
