-- DOC
**Malaysia.** Income Tax Act 1967 Schedule 1 Part I paragraph 1A: a non-resident individual is taxed at 30 % on
chargeable income (year of assessment 2020 onwards).
Disposals: the holding period (`heldMonths`) and the year acquired are counted from `acquisitionDate` to the date of sale, for the model's own holding-period rules.
Stamp Act 1949 First Schedule item 32 (a): a buyer who is not a Malaysian citizen pays the flat 4 % on residential property.
-- RULES
def nr (_yr : String) : NonResident :=
  { name := "Non-resident individual (ITA 1967 Sch. 1 Pt. I para. 1A)", statute := "Income Tax Act 1967 Schedule 1 Part I paragraph 1A: 30 %",
    kind := .flat 3000 }
def rules (_yr : String) : Rules :=
  { nonResident := some (nr _yr),
    purchaserForeign := ["foreignResident", "nonResident"],
    purchaserStatute := "Stamp Act 1949 First Schedule item 32 (a) (instruments of transfer of residential property to a person who is not a citizen: 4 %)" }
