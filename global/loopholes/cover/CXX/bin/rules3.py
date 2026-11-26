import os, glob
G = os.path.expanduser("global")
X = os.path.join(G, "loopholes/cover/CXX/rules")
HM = "ar ca cl co mx sv us au in kh kr my np nz th tw at bg by cz de ee es fi fr gr hr hu ie is it li lt lu lv mk nl no pl pt ro rs ru se si sm ua uk xk tg am dz iq ps tn".split()
ACQ = {
 "au": ('''ITAA 1997 s. 104-10 (5) (a): a capital gain on an asset acquired before 20 September 1985 is disregarded.''',
        '''[{ name := "pre-CGT asset", statute := "ITAA 1997 s. 104-10 (5) (a) (acquired before 20 September 1985: gain disregarded)",
       kinds := [.home, .realEstate, .land, .listedShares, .unlistedShares, .bonds, .business, .other], before := "1985-09-20" }]'''),
 "de": ('''EStG § 52 Abs. 28 S. 11 with § 20 Abs. 2 S. 1 Nr. 1 and § 23 Abs. 1 S. 1 Nr. 2 (old version): gains on shares
acquired before 1 January 2009 (and held more than one year) are not taxed, unless the holding is within § 17 (1 %).''',
        '''[{ name := "Altbestand (vor 2009 erworbene Anteile)", statute := "EStG § 52 Abs. 28 S. 11; § 20 Abs. 2 S. 1 Nr. 1 applies only to shares acquired after 31 December 2008; § 17 holdings (1 %) excepted",
       kinds := [.listedShares, .unlistedShares], before := "2009-01-01", stakeBelowBp := 100 }]'''),
 "at": ('''EStG 1988 § 124b Z 185 lit. a: shares acquired before 1 January 2011 (Altvermögen) are outside § 27 Abs. 3; § 30 Abs. 4:
land not taxable on 31 March 2012 (acquired before 1 April 2002): the gain is 14 % of the proceeds (4.2 % at the 30 % rate).''',
        '''[{ name := "Altvermögen (Anteile vor 2011)", statute := "EStG 1988 § 124b Z 185 lit. a (shares acquired before 1 January 2011 outside § 27 Abs. 3)",
       kinds := [.listedShares, .unlistedShares], before := "2011-01-01" },
     { name := "Altgrundstück (§ 30 Abs. 4)", statute := "EStG 1988 § 30 Abs. 4 Z 2 (land acquired before 1 April 2002: gain 14 % of the proceeds)",
       kinds := [.realEstate, .land, .home], before := "2002-04-01", kind := .gainShareOfProceeds 1400 }]'''),
 "pt": ('''Decreto-Lei n.º 442-A/88, art. 5.º: gains on assets acquired before the CIRS took effect (1 January 1989) are not
subject to IRS.''',
        '''[{ name := "Bens adquiridos antes de 1989", statute := "Decreto-Lei n.º 442-A/88, art. 5.º (gains on assets acquired before 1 January 1989 not subject to IRS)",
       kinds := [.home, .realEstate, .land, .listedShares, .unlistedShares, .bonds, .business, .other], before := "1989-01-01" }]'''),
}
REG = {}
for p in glob.glob(os.path.join(G, "*", "*", "lean")):
    REG[os.path.basename(os.path.dirname(p))] = os.path.relpath(os.path.dirname(p), G)
out = []
for cc in HM:
    if cc not in REG:
        continue
    p = os.path.join(X, cc + ".lean")
    doc_add = "Disposals: the holding period (`heldMonths`) and the year acquired are counted from `acquisitionDate` to the date of sale, for the model's own holding-period rules."
    if cc in ACQ:
        doc_add += " " + ACQ[cc][0]
    if os.path.exists(p):
        t = open(p).read()
        if "acq :=" in t:
            out.append(REG[cc]); continue
        d, r = t.split("-- RULES\n", 1)
        d = d.rstrip() + "\n" + doc_add + "\n"
        if cc in ACQ:
            r = r.rstrip()
            r = r[:-1].rstrip() + ",\n    acq := " + ACQ[cc][1] + " }\n"
        open(p, "w").write(d + "-- RULES\n" + r)
    else:
        acq = ACQ[cc][1] if cc in ACQ else "[]"
        open(p, "w").write(f"-- DOC\n**{cc.upper()}.** {doc_add}\n-- RULES\ndef rules (_yr : String) : Rules :=\n  {{ acq := {acq} }}\n")
    out.append(REG[cc])
open(os.path.join(X, "..", "tmp", "acq_regions.txt"), "w").write("\n".join(out) + "\n")
print(len(out))
