import os
X = os.path.expanduser("global/loopholes/cover/CXX/rules")
NEW = {}
def nr(cc, doc, name, statute, kind, extra=""):
    NEW[cc] = (doc, f'def nr (_yr : String) : NonResident :=\n  {{ name := "{name}", statute := "{statute}",\n    kind := {kind}{extra} }}', "nonResident := some (nr _yr)")
nr("vn", "**Viet Nam.** Law on Personal Income Tax (04/2007/QH12, as amended) Article 25: the employment income of a non-resident individual is taxed at 20 % of the taxable income, without deductions.",
   "Non-resident employment income (PIT Law art. 25)", "Law on Personal Income Tax 04/2007/QH12 (as amended) Article 25 (1): 20 %", ".flat 2000")
nr("id", "**Indonesia.** UU PPh art. 26 ayat (1): income paid to a non-resident individual, including salaries, is subject to a final 20 % withholding on the gross amount.",
   "PPh Pasal 26 (non-resident)", "UU PPh art. 26 ayat (1) huruf c: 20 % of the gross amount", ".flat 2000")
nr("tw", "**Taiwan.** Income Tax Act art. 2 (2), 73 and 88 with the Standards for Withholding Rates art. 3 (1): salaries of a non-resident (in Taiwan less than 183 days in the year) are taxed by withholding at 18 % (6 % when not above 1.5 times the minimum wage: not modelled).",
   "Non-resident salaries (Income Tax Act art. 73, 88)", "Income Tax Act art. 2 (2), art. 73, art. 88; Standards for Withholding Rates art. 3 (1): 18 %", ".flat 1800")
nr("br", "**Brazil.** Lei 9.779/1999 art. 7: income from work paid to a resident abroad is subject to 25 % withholding at source.",
   "IRRF sobre rendimentos do trabalho de residente no exterior (Lei 9.779/1999 art. 7)", "Lei 9.779/1999 art. 7 (25 %)", ".flat 2500")
nr("mx", "**Mexico.** LISR art. 154: wages of a non-resident from a source in Mexico are exempt up to MXN 125,900 in 12 months, taxed at 15 % up to MXN 1,000,000 and at 30 % above.",
   "Salarios de residentes en el extranjero (LISR art. 154)", "Ley del Impuesto sobre la Renta art. 154 (exempt to MXN 125,900; 15 % to MXN 1,000,000; 30 % above)", ".bands [(0, 0), (125900, 1500), (1000000, 3000)]")
nr("pe", "**Peru.** Ley del Impuesto a la Renta art. 54 (e) and art. 76: employment income of a non-domiciled individual is taxed at 30 % without deductions.",
   "Rentas del trabajo de no domiciliados (LIR art. 54)", "Ley del Impuesto a la Renta (TUO DS 179-2004-EF) art. 54 inciso e), art. 76: 30 %", ".flat 3000")
nr("mt", "**Malta.** Income Tax Act (Cap. 123) art. 56 (1) (c): individuals not resident in Malta are taxed at 0 % to EUR 700, 20 % to EUR 3,100, 30 % to EUR 7,800 and 35 % above.",
   "Non-resident rates (ITA Cap. 123 art. 56 (1) (c))", "Income Tax Act (Cap. 123) art. 56 (1) (c): 0 % to EUR 700, 20 % to EUR 3,100, 30 % to EUR 7,800, 35 % above", ".bands [(0, 0), (700, 2000), (3100, 3000), (7800, 3500)]")
nr("fi", "**Finland.** Laki rajoitetusti verovelvollisen tulon verottamisesta (627/1978) 7 § 1 mom. 1 kohta: 35 % source tax on the wages of a non-resident, after deducting EUR 510 a month (6 §).",
   "Lähdevero palkasta (lähdeverolaki 7 §)", "Laki rajoitetusti verovelvollisen tulon verottamisesta 627/1978, 7 § 1 mom. 1 kohta (35 %), EUR 510 a month deducted", ".flat 3500", ", deduction := 6120")
NEW["il"] = ("Income Tax Ordinance s. 100A: an individual who ceases to be resident is taken to have sold his assets on the day before; the real gain is taxed at 25 % (s. 91 (b) (1); 30 % for a substantial shareholder: not modelled), payable then or on the actual sale.",
  'def ex (_yr : String) : Exit :=\n  { name := "Deemed sale on ceasing to be resident (ITO s. 100A)", statute := "Income Tax Ordinance s. 100A (deemed sale the day before ceasing to be resident); s. 91 (b) (1) (25 %)",\n    kinds := [.listedShares, .unlistedShares, .bonds, .business], kind := .flat 2500 }', "exit := some (ex _yr)")
NEW["fi"] = (NEW["fi"][0] + " Tuloverolaki 77 § (ulkomaantyötulo): pay for work abroad is exempt when the work abroad lasts at least six months (stays in Finland at most six days a month on average; taken as met; progression not modelled).",
  NEW["fi"][1] + '\ndef fw (_yr : String) : ForeignWork :=\n  { name := "Kuuden kuukauden sääntö (TVL 77 §)",\n    statute := "Tuloverolaki 77 § (pay for work abroad of at least six months exempt)",\n    minDays := 183 }',
  NEW["fi"][2] + ",\n    foreignWork := some (fw _yr)")
for cc, (doc, defs, fields) in NEW.items():
    p = os.path.join(X, cc + ".lean")
    if os.path.exists(p):
        t = open(p).read()
        if "def nr " in t and "nonResident" in fields and cc != "il":
            continue
        d, r = t.split("-- RULES\n", 1)
        d = d.rstrip() + "\n" + doc + "\n"
        r = r.rstrip()
        r = r[:-1].rstrip() + ",\n    " + fields + " }\n"
        j = r.index("def rules")
        r = r[:j] + defs + "\n" + r[j:]
        open(p, "w").write(d + "-- RULES\n" + r)
    else:
        open(p, "w").write("-- DOC\n" + doc + "\n-- RULES\n" + defs + "\ndef rules (_yr : String) : Rules :=\n  { " + fields + " }\n")
    print(cc)
