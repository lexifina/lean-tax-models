#!/usr/bin/env python3
"""CXF item 1: set the deduction base (`against`) and the standard-deduction option (`std`) per statute."""
import os, re, sys
SP = os.path.expanduser("global/loopholes/cover/CXH/specs")
INV = '"wages", "selfEmployment", "pension", "rentalIncome", "incomes:rent", "interest", "incomes:interest"'
P = {
 "AU": [("investmentLoanInterest", f'[{INV}, "capitalGains*5000"]', None,
   "; deducted from assessable income of every kind (s. 4-15: taxable income is assessable income less deductions; a net capital gain enters after the 50 % discount, s. 102-5); franked dividends not used as a base here (gross-up and offset, Div 207)")],
 "CA": [("investmentLoanInterest", f'[{INV}, "capitalGains*5000"]', None,
   "; deducted in computing income from every source (ITA s. 3; taxable capital gains at one half, s. 38 (a)); dividends not used as a base here (gross-up and dividend tax credit, ss. 82, 121)")],
 "NZ": [("investmentLoanInterest", f'[{INV}]', None,
   "; deducted from income of every kind (s. BC 4: net income is assessable income less deductions); dividends not used as a base here (imputation credits, subpart LE)")],
 "CH": [("homeLoanInterest", f'[{INV}, "dividends", "incomes:dividend"]', None,
   "; vom gesamten Einkommen abgezogen (DBG Art. 25: Einkünfte abzüglich der Abzüge der Art. 26-33a)"),
        ("investmentLoanInterest", f'[{INV}, "dividends", "incomes:dividend"]', None,
   "; vom gesamten Einkommen abgezogen (DBG Art. 25)")],
 "DE": [("tuitionPaid", '["wages", "selfEmployment", "pension", "rentalIncome", "incomes:rent"]',
   'fun h _ => pos (36 * (if flag h "married" then 2 else 1) - num h "charitable")',
   "; vom Gesamtbetrag der Einkünfte abgezogen (§ 2 (4); Kapitalerträge nach § 32d ausgenommen, § 2 (5b)); anstelle des Sonderausgaben-Pauschbetrags (§ 10c: 36 EUR, bei Zusammenveranlagung 72 EUR), soweit ihn Zuwendungen (§ 10b) nicht schon übersteigen")],
 "BR": [("tuitionPaid", '["wages", "selfEmployment", "pension", "rentalIncome", "incomes:rent"]', "brStd",
   "; deduzida da base de cálculo anual (art. 8º: rendimentos tributáveis, inclusive aluguéis e pensões; não os de tributação exclusiva ou isentos); a declaração completa substitui o desconto simplificado (art. 10: 20 % dos rendimentos tributáveis, até R$ 16.754,34; R$ 17.640,00 a partir de 2026, Lei 15.270/2025)")],
 "MX": [("homeLoanInterest", '["wages", "selfEmployment", "pension", "interest", "incomes:interest", "rentalIncome*6500", "incomes:rent*6500"]', None,
   "; deducción personal del cálculo anual (art. 152: sobre la suma de los ingresos de los capítulos del Título IV, intereses reales acumulables art. 136, arrendamiento con la deducción opcional del 35 %, art. 115)"),
        ("tuitionPaid", '["wages", "selfEmployment", "pension", "interest", "incomes:interest", "rentalIncome*6500", "incomes:rent*6500"]', None,
   "; en el cálculo anual (LISR art. 152)")],
 "CZ": [("homeLoanInterest", '["wages", "selfEmployment", "pension", "rentalIncome*7000", "incomes:rent*7000"]', None,
   "; od základu daně ze součtu dílčích základů (§ 15 odst. 1; nájem § 9 s výdaji 30 %, § 9 odst. 4; ne příjmy se samostatným základem daně, § 36)")],
 "MY": [("tuitionPaid", '["wages", "selfEmployment", "pension", "rentalIncome", "incomes:rent"]', None,
   "; deducted from total income of every source (s. 5 (1), s. 4 (d) rent)")],
 "TH": [("homeLoanInterest", '["wages", "selfEmployment", "pension", "rentalIncome*7000", "incomes:rent*7000"]', None,
   "; deducted after expenses from assessable income of every kind (s. 48 (1); rent of buildings s. 40 (5) with the 30 % standard expense)")],
}
BR = '''
/-- The part of the simplified discount (Lei 9.250 art. 10) the complete form's deductions the model counts (INSS of the
employee, dependants) do not reach: a deduction of the complete form saves tax only beyond it. -/
def brStdAt (cap : Int) : Json → Json → Int := fun h _ =>
  let a := (arr h "adults").getD 0 Json.null
  let couple := (arr h "adults").length > 1
  let ti := num a "wages" + num a "selfEmployment" + num a "pension" + (if couple then num h "rentalIncome" / 2 else num h "rentalIncome")
  let inss := 12 * bandTax [(0, 750), (1518, 900), (2794, 1200), (4191, 1400), (8157, 0)] (min (num a "wages" / 12) 8157)
  pos (min cap (bp ti 2000) - inss - 2275 * (arr h "children").length)
'''
def patch(cc, key, against, std, note):
    p = os.path.join(SP, cc + ".lean"); s = open(p).read()
    i = s.index(f'{{ key := "{key}"')
    j = s.index("acts := [.deduct]", i)
    assert s.find('{ key := "', i + 5) == -1 or s.find('{ key := "', i + 5) > j, (cc, key)
    blk = s[i:j]
    k = blk.index('statute := "') + len('statute := "'); e = blk.index('",', k)
    if note not in blk:
        blk = blk[:e] + note + blk[e:]
    add = f"acts := [.deduct],\n    against := {against}"
    if std:
        add += f",\n    std := some ({std})"
    s = s[:i] + blk + add + s[j + len("acts := [.deduct]"):]
    open(p, "w").write(s)
for cc in sys.argv[1:]:
    if cc == "BR":
        p = os.path.join(SP, "BR.lean"); s = open(p).read()
        if "brStdAt" not in s:
            k = s.index("def brRules") ; s = s[:k] + BR.lstrip("\n") + "\n" + s[k:]
            open(p, "w").write(s)
    for key, ag, std, note in P[cc]:
        if cc == "BR":
            std = "brStdAt (if sm ≥ 1600 then 17640 else 16754)"
        patch(cc, key, ag, std, note)
    print(cc, "patched")
