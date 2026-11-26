import os
X = os.path.expanduser("global/loopholes/cover/CXX/rules")
P = {
 "uk": ('["nonResidentCitizen", "nonResident"]', "FA 2003 Sch. 9A (non-resident purchaser: not present in the UK on 183 days in the 12 months before; 2 % added to each rate)",
        "SDLT: a purchaser with `purchaserStatus` nonResident or nonResidentCitizen is a non-resident purchaser (FA 2003 Sch. 9A)."),
 "au": ('["foreignResident", "nonResident"]', "Duties Act 1997 (NSW) s. 104J (foreign person: Foreign Acquisitions and Takeovers Act 1975 s. 4, an individual not ordinarily resident in Australia), s. 104N (surcharge purchaser duty)",
        "Duties Act 1997 (NSW) s. 104J, 104N: a foreign person (not an Australian citizen and not ordinarily resident) pays surcharge purchaser duty."),
 "ca": ('["foreignResident", "nonResident"]', "Land Transfer Tax Act (Ontario) s. 9.2 (first-time purchaser refund only for Canadian citizens and permanent residents)",
        "Land Transfer Tax Act (Ontario) s. 9.2: the first-time purchaser refund is for Canadian citizens and permanent residents only."),
 "my": ('["foreignResident", "nonResident"]', "Stamp Act 1949 First Schedule item 32 (a) (instruments of transfer of residential property to a person who is not a citizen: 4 %)",
        "Stamp Act 1949 First Schedule item 32 (a): a buyer who is not a Malaysian citizen pays the flat 4 % on residential property."),
 "sg": ('["foreignResident", "nonResident"]', "Stamp Duties Act 1929 First Schedule Art. 3 (bf) (additional buyer's stamp duty: a foreigner, neither a citizen nor a permanent resident, 60 %)",
        "Stamp Duties Act 1929 First Schedule Art. 3 (bf): a buyer who is neither a citizen nor a permanent resident pays ABSD as a foreigner."),
 "il": ('["nonResidentCitizen", "nonResident"]', "Real Estate Taxation (Appreciation and Acquisition) Law 5723-1963 art. 9 (ג1ו): a foreign resident buying a dwelling pays the rates for a dwelling that is not a single dwelling",
        "**Israel.** Real Estate Taxation Law art. 9 (ג1ו): a foreign resident (purchaserStatus nonResident or nonResidentCitizen) buying a dwelling pays the purchase tax rates of an additional dwelling."),
}
for cc, (lst, st, doc) in P.items():
    p = os.path.join(X, cc + ".lean")
    fields = f'purchaserForeign := {lst},\n    purchaserStatute := "{st}"'
    if os.path.exists(p):
        t = open(p).read()
        if "purchaserForeign" in t:
            continue
        d, r = t.split("-- RULES\n", 1)
        d = d.rstrip() + "\n" + doc + "\n"
        r = r.rstrip()
        r = r[:-1].rstrip() + ",\n    " + fields + " }\n"
        open(p, "w").write(d + "-- RULES\n" + r)
    else:
        open(p, "w").write(f"-- DOC\n{doc}\n-- RULES\ndef rules (_yr : String) : Rules :=\n  {{ {fields} }}\n")
    print(cc)
