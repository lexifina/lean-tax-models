"""Write specs/<CC>.lean for countries where a child is an individual taxpayer (own return for earnings and investment
income), citing the income-tax act the model follows."""
import os, sys
ACTS = {
    "AL": "Ligji nr. 29/2023 për tatimin mbi të ardhurat", "AM": "Tax Code of the Republic of Armenia (2016), income tax chapter",
    "AR": "Ley 20.628 de Impuesto a las Ganancias (t.o. 2019)", "AZ": "Tax Code of the Republic of Azerbaijan, ch. 8 (income tax)",
    "BB": "Income Tax Act, Cap. 73", "BD": "Income Tax Act 2023", "BG": "Закон за данъците върху доходите на физическите лица",
    "BW": "Income Tax Act, Cap. 52:01", "BY": "Tax Code of the Republic of Belarus, special part, ch. 16",
    "BZ": "Income and Business Tax Act, Cap. 55", "CR": "Ley 7092 del Impuesto sobre la Renta",
    "CY": "Income Tax Law 118(I)/2002", "DO": "Código Tributario, Ley 11-92, Título II", "EC": "Ley Orgánica de Régimen Tributario Interno",
    "EE": "Tulumaksuseadus (Income Tax Act)", "ET": "Federal Income Tax Proclamation No. 979/2016", "FJ": "Income Tax Act 2015",
    "GH": "Income Tax Act 2015 (Act 896)", "GM": "Income and Value Added Tax Act 2012", "GR": "Κώδικας Φορολογίας Εισοδήματος, ν. 4172/2013",
    "GT": "Decreto 10-2012, Ley de Actualización Tributaria, Libro I", "GY": "Income Tax Act, Cap. 81:01", "HN": "Ley del Impuesto sobre la Renta (Decreto 25)",
    "HR": "Zakon o porezu na dohodak (NN 115/16)", "JM": "Income Tax Act (Jamaica)", "KG": "Tax Code of the Kyrgyz Republic (2022)",
    "KZ": "Tax Code of the Republic of Kazakhstan", "LK": "Inland Revenue Act No. 24 of 2017", "LR": "Revenue Code of Liberia 2000",
    "LS": "Income Tax Act 1993", "LT": "Gyventojų pajamų mokesčio įstatymas", "LV": "likums Par iedzīvotāju ienākuma nodokli",
    "MD": "Codul fiscal al Republicii Moldova, titlul II", "ME": "Zakon o porezu na dohodak fizičkih lica", "MK": "Закон за данокот на личен доход",
    "MN": "Law on Personal Income Tax (2019)", "MT": "Income Tax Act, Cap. 123", "MU": "Income Tax Act 1995", "MW": "Taxation Act, Cap. 41:01",
    "MZ": "Código do IRPS (Lei 33/2007)", "NA": "Income Tax Act 24 of 1981", "NG": "Personal Income Tax Act (Cap. P8 LFN 2004); Nigeria Tax Act 2025 from 2026",
    "NI": "Ley 822 de Concertación Tributaria", "NP": "Income Tax Act 2058 (2002)", "PA": "Código Fiscal, Libro IV, Título I",
    "PG": "Income Tax Act 1959", "PK": "Income Tax Ordinance 2001", "PY": "Ley 6380/2019 (Impuesto a la Renta Personal)",
    "RS": "Zakon o porezu na dohodak građana", "RW": "Law No. 027/2022 on taxes on income", "SC": "Income Tax Act 2010",
    "SI": "Zakon o dohodnini (ZDoh-2)", "SL": "Income Tax Act 2000", "SV": "Ley de Impuesto sobre la Renta (D.L. 134)",
    "SZ": "Income Tax Order 1975", "TJ": "Tax Code of the Republic of Tajikistan (2021)", "TT": "Income Tax Act, Chap. 75:01",
    "TZ": "Income Tax Act, Cap. 332", "UA": "Податковий кодекс України, розділ IV", "UG": "Income Tax Act, Cap. 338",
    "UY": "Ley 18.083, Título 7 (IRPF)", "UZ": "Tax Code of the Republic of Uzbekistan (2019)", "VE": "Ley de Impuesto sobre la Renta (2015)",
    "XK": "Ligji Nr. 05/L-028 për tatimin në të ardhurat personale", "ZM": "Income Tax Act, Cap. 323", "ZW": "Income Tax Act [Chapter 23:06]",
    "JO": "Income Tax Law No. 34 of 2014", "TN": "Code de l'IRPP et de l'IS (loi 89-114)", "LB": "Income Tax Law (Decree-Law 144/1959)",
    "IQ": "Income Tax Law No. 113 of 1982", "AD": "Llei 5/2014 de l'impost sobre la renda de les persones físiques",
    "DM": "Income Tax Act, Chap. 67:01", "GD": "Income Tax Act, Cap. 150", "LC": "Income Tax Act, Cap. 15.02",
    "VC": "Income Tax Act, Cap. 435", "WS": "Income Tax Act 2012", "TO": "Income Tax Act 2007", "SB": "Income Tax Act, Cap. 123",
    "MV": "Income Tax Act (Law 25/2019)", "LA": "Law on Income Tax (2019)", "KH": "Law on Taxation (2023)",
}
TPL = '''namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## {cc}: {act} -/

def rules25 : List Rule := [
  {{ key := "childInvestmentIncome", who := .child, name := "The child's own tax on investment income",
    statute := "{act} (each individual is taxed on its own income; no rule attributes a minor's income to the parents)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] }},
  {{ key := "childEarnings", who := .child, name := "The child's own tax on earnings",
    statute := "{act} (employment income is taxed on the employee, the child included)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] }} ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__
'''
out = sys.argv[1]
for cc, act in ACTS.items():
    p = os.path.join(out, cc + ".lean")
    if not os.path.exists(p):
        open(p, "w", encoding="utf-8", newline="\n").write(TPL.format(cc=cc, act=act))
print(" ".join(ACTS))
