-- DOC
**Indonesia.** UU PPh art. 26 ayat (1): income paid to a non-resident individual, including salaries, is subject to a final 20 % withholding on the gross amount.
-- RULES
def nr (_yr : String) : NonResident :=
  { name := "PPh Pasal 26 (non-resident)", statute := "UU PPh art. 26 ayat (1) huruf c: 20 % of the gross amount",
    kind := .flat 2000 }
def rules (_yr : String) : Rules :=
  { nonResident := some (nr _yr) }
