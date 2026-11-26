-- DOC
**South Africa.** Income Tax Act s. 9H (2): a person who ceases to be resident is treated as having disposed of each
asset (other than immovable property in the Republic) at market value on the day before; 40 % of the net gain is
included in taxable income (Eighth Schedule para. 10).
-- RULES
def ex (_yr : String) : Exit :=
  { name := "Exit charge (ITA s. 9H)", statute := "Income Tax Act s. 9H (2) (deemed disposal at market value on ceasing to be resident); Eighth Schedule para. 10 (40 % inclusion)",
    kinds := [.listedShares, .unlistedShares, .bonds, .business], kind := .ordinary 4000 }
def rules (_yr : String) : Rules :=
  { exit := some (ex _yr) }
