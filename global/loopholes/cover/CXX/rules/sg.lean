-- DOC
**Singapore.** Income Tax Act 1947 s. 40B: the employment income of a non-resident individual is taxed at 15 % or at
the resident rates, whichever gives the higher tax.
Stamp Duties Act 1929 First Schedule Art. 3 (bf): a buyer who is neither a citizen nor a permanent resident pays ABSD as a foreigner.
-- RULES
def nr (_yr : String) : NonResident :=
  { name := "Non-resident employment income (ITA s. 40B)", statute := "Income Tax Act 1947 s. 40B: 15 % of the gross employment income or the resident rates, whichever is higher",
    kind := .atLeast 1500 }
def rules (_yr : String) : Rules :=
  { nonResident := some (nr _yr),
    purchaserForeign := ["foreignResident", "nonResident"],
    purchaserStatute := "Stamp Duties Act 1929 First Schedule Art. 3 (bf) (additional buyer's stamp duty: a foreigner, neither a citizen nor a permanent resident, 60 %)" }
