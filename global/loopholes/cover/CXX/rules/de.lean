-- DOC
**Germany.** AStG § 6 Abs. 1, 3 (as from 2022): a person unlimitedly liable for at least seven of the twelve years
before who ends the unlimited liability is taxed as if the shares within EStG § 17 (a holding of at least 1 %) were sold
at their fair value; Teileinkünfteverfahren: 60 % of the gain at the scale (EStG § 3 Nr. 40 S. 1 c, § 3c Abs. 2);
payment in seven instalments (§ 6 Abs. 4) not modelled.
Disposals: the holding period (`heldMonths`) and the year acquired are counted from `acquisitionDate` to the date of sale, for the model's own holding-period rules. EStG § 52 Abs. 28 S. 11 with § 20 Abs. 2 S. 1 Nr. 1 and § 23 Abs. 1 S. 1 Nr. 2 (old version): gains on shares
acquired before 1 January 2009 (and held more than one year) are not taxed, unless the holding is within § 17 (1 %).
-- RULES
def ex (_yr : String) : Exit :=
  { name := "Wegzugsbesteuerung (AStG § 6)", statute := "AStG § 6 Abs. 1, 3 (unlimited liability seven of the twelve previous years; shares within EStG § 17, at least 1 %); EStG § 17, § 3 Nr. 40 S. 1 c (60 % taxable)",
    kinds := [.listedShares, .unlistedShares], minYears := 7, minStakeBp := 100, kind := .ordinary 6000 }
def rules (_yr : String) : Rules :=
  { exit := some (ex _yr),
    acq := [
      { name := "Altbestand (vor 2009 erworbene Anteile)", statute := "EStG § 52 Abs. 28 S. 11; § 20 Abs. 2 S. 1 Nr. 1 applies only to shares acquired after 31 December 2008; § 17 holdings (1 %) excepted",
        kinds := [.listedShares, .unlistedShares], before := "2009-01-01", stakeBelowBp := 100 }] }
