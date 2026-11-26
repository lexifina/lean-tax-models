#!/usr/bin/env python3
"""CXF item 2: child concepts written from the statute text read (DM, VC, GD, BB, GY, LS)."""
import os
SP = os.path.expanduser("global/loopholes/cover/CXH/specs")
HEAD = "namespace __NS__\nopen TaxKernel TaxKernel.Global Lean\n\n/-! ## {cc}: {act} ({src}) -/\n\ndef rules25 : List Rule := [\n"
TAIL = "\ndef rules26 : List Rule := rules25\ndef disp25 : List DispRule := []\ndef disp26 : List DispRule := []\n\nend __NS__\n"
def rule(key, name, statute, taxable, acts):
    return f'  {{ key := "{key}", who := .child, name := "{name}",\n    statute := "{statute}",\n    taxable := {taxable}, acts := {acts} }}'
MINOR = 'fun c _ => if num c "age" < 18 then num c "childInvestmentIncome" else 0'
ADULT = 'fun c _ => if num c "age" < 18 then 0 else num c "childInvestmentIncome"'
EARN = 'fun c _ => num c "childEarnings"'
S = {}
def disp_spec(cc, act, src, sec, chg, defs):
    return [rule("childInvestmentIncome", "Income of a minor under a disposition taxed on the disponer",
                 f"{act}, {sec} (income accrued to a minor child by reason of a disposition made by any disponor, related or not, is deemed to have accrued to the disponor during the minority or until the disponor's prior death), (2) (only income accrued before the child ceases to be a minor); {defs}",
                 MINOR, '[.add "interest" .pit]'),
            rule("childEarnings", "The child's own tax on earnings",
                 f"{act}, {chg} (each person's chargeable income is charged in that person's name; {sec.split(' (')[0]} covers only income under a disposition)", EARN, '[.own "wages"]'),
            rule("childInvestmentIncome", "The child's own tax on investment income",
                 f"{act}, {chg} (after the minority the income is the child's own)", ADULT, '[.own "interest"]')]
DEFS = 's. 2 (“minor”: an individual under eighteen; “disposition”: a settlement, trust, agreement, arrangement or gift without consideration in money\'s worth, testamentary dispositions excepted)'
S["DM"] = ("Income Tax Act, Chap. 67:01", "Laws of Dominica, dominica.gov.dm",
           disp_spec("DM", "Income Tax Act, Chap. 67:01", "", "s. 14 (1)", "s. 12 (1)", DEFS))
S["VC"] = ("Income Tax Act, Cap. 435", "ird.gov.vc",
           disp_spec("VC", "Income Tax Act, Cap. 435", "", "s. 14 (1)", "s. 12", DEFS))
S["GD"] = ("Income Tax Act, Cap. 149", "laws.gov.gd",
           disp_spec("GD", "Income Tax Act, Cap. 149", "", "s. 14 (1)", "s. 12", DEFS))
S["BB"] = ("Income Tax Act, Cap. 73", "L.R.O. 2007, bra.gov.bb", [
    rule("childInvestmentIncome", "Income from property transferred to a minor taxed on the transferor",
         "Income Tax Act, Cap. 73, s. 25 (where a person transfers property, directly or indirectly, so that a minor is beneficially entitled to its income, that income is included in the transferor's assessable income for each income year until the minor is of full age or dies, and in no other person's); Minors Act, Cap. 215 (full age eighteen)",
         MINOR, '[.add "interest" .pit]'),
    rule("childEarnings", "The child's own tax on earnings",
         "Income Tax Act, Cap. 73 (employment income is the employee's, the child included; s. 25 covers only income from transferred property)", EARN, '[.own "wages"]'),
    rule("childInvestmentIncome", "The child's own tax on investment income",
         "Income Tax Act, Cap. 73, s. 25 (from the year the child is of full age the income is the child's own)", ADULT, '[.own "interest"]')])
S["GY"] = ("Income Tax Act, Cap. 81:01", "Laws of Guyana, L.R.O. 1/2012, mola.gov.gy", [
    rule("childInvestmentIncome", "Income from property transferred to a minor taxed on the transferor",
         "Income Tax Act, Cap. 81:01, s. 75 (1) (a person who transfers property to a minor, directly, indirectly, through a trust or by other means, is taxed on its income during the minority as if the transfer had not been made, and after the minority as well unless the Commissioner-General is satisfied as to the purpose of the transfer; that finding is not an input here)",
         'fun c _ => num c "childInvestmentIncome"', '[.add "interest" .pit]'),
    rule("childEarnings", "The child's own tax on earnings",
         "Income Tax Act, Cap. 81:01 (employment income is the employee's, the child included; s. 75 covers only income from transferred property)", EARN, '[.own "wages"]')])
S["LS"] = ("Income Tax Act 1993", "Revenue Services Lesotho consolidation to 1 April 2012, rsl.org.ls", [
    rule("childInvestmentIncome", "Tax on the chargeable property income of a resident minor",
         "Income Tax Act 1993, s. 9 (2) and Fourth Schedule item 1 (40 % on the chargeable property income of a resident minor), s. 14 (property income less its deductions), s. 73 (2) (a) (personal credit up to M400 against that tax); s. 3 (“minor”: under 18 at the end of the year); s. 74 (income splitting adjusted by the Commissioner General, not an input here)",
         'fun c _ => if num c "age" < 18 then pos (num c "childInvestmentIncome" - 1000) else 0',
         '[.flat "Income tax on a minor\'s chargeable property income (40 %)" 4000]'),
    rule("childEarnings", "The child's own tax on earnings",
         "Income Tax Act 1993, s. 9 (1) (Second Schedule rates on a resident individual's chargeable income), s. 73 (2) (b) (a minor's personal credit against tax on other chargeable income)", EARN, '[.own "wages"]'),
    rule("childInvestmentIncome", "The child's own tax on investment income",
         "Income Tax Act 1993, s. 9 (1), s. 73 (1) (an individual of 18 or more is taxed at the Second Schedule rates)", ADULT, '[.own "interest"]')])
import sys
for cc in (sys.argv[1:] or S):
    act, src, rs = S[cc]
    p = os.path.join(SP, cc + ".lean")
    open(p, "w").write(HEAD.format(cc=cc, act=act, src=src) + ",\n".join(rs) + " ]\n" + TAIL)
    print(cc, "written", len(rs), "rules")
