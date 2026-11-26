-- DOC
**Poland.** Ustawa o podatku dochodowym od osób fizycznych art. 21 ust. 1 pkt 152 and ust. 43: revenue from employment
of a taxpayer who moved residence to Poland is exempt up to PLN 85,528 a year in four consecutive tax years from the
year of the move, if not resident in Poland in the three calendar years before (citizenship conditions taken as met;
the limit is shared with pkt 148, 153 and 154).
Ustawa o PIT art. 30da: on a change of residence the unrealised gain on assets is taxed at 19 % when their total market
value exceeds PLN 4,000,000.
Disposals: the holding period (`heldMonths`) and the year acquired are counted from `acquisitionDate` to the date of sale, for the model's own holding-period rules.
-- RULES
def ex (_yr : String) : Exit :=
  { name := "Podatek od dochodów z niezrealizowanych zysków (art. 30da PIT)", statute := "Ustawa o PIT art. 30da (19 %; assets worth more than PLN 4,000,000)",
    kinds := [.listedShares, .unlistedShares, .bonds, .business], minTotalValue := 4000000, kind := .flat 1900 }
def rules (_yr : String) : Rules :=
  { inbound := [
      { name := "Ulga na powrót (art. 21 ust. 1 pkt 152 PIT)",
        statute := "Ustawa o PIT art. 21 ust. 1 pkt 152, ust. 43: revenue up to PLN 85,528 a year exempt in the four tax years from the year of the move; not resident in the three previous calendar years",
        years := 4, minAbsent := 3, part := fun w _ => min w 85528 }],
    exit := some (ex _yr) }
