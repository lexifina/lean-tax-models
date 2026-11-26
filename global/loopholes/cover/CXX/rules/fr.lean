-- DOC
**France.** CGI art. 155 B, I-1: the impatriation premium of a person recruited from abroad is exempt until 31
December of the eighth year after taking up the post, if not resident in France in the five previous calendar years;
the person may opt for a premium of 30 % of the remuneration (forfait), modelled here.
CGI art. 167 bis: a person resident for at least six of the ten years before transferring residence abroad, holding
at least 50 % of the profits of a company or shares worth more than EUR 800,000 in total, is taxed on the unrealised
gain at the flat 12.8 % (art. 200 A) and 17.2 % social levies (30 %; 18.6 %, 31.4 % in all, in 2026 under the LFSS 2026); the deferral for moves within the EU and to
assisting states (sursis automatique) is not modelled.
Disposals: the holding period (`heldMonths`) and the year acquired are counted from `acquisitionDate` to the date of sale, for the model's own holding-period rules.
-- RULES
def ex (_yr : String) : Exit :=
  { name := "Exit tax (CGI art. 167 bis)", statute := "CGI art. 167 bis (resident six of the ten previous years; 50 % of a company's profits or more than EUR 800,000); art. 200 A (12.8 %) and social levies (CSS art. L136-6, L136-8: 17.2 %; 18.6 % in 2026, LFSS 2026)",
    kinds := [.listedShares, .unlistedShares], minYears := 6, minTotalValue := 800000, orStakeBp := 5000, orValue := 0, kind := .flat (if _yr == "2026" then 3140 else 3000) }
def rules (_yr : String) : Rules :=
  { inbound := [
      { name := "Régime des impatriés (CGI art. 155 B)",
        statute := "CGI art. 155 B, I-1: impatriation premium (option for 30 % of the remuneration) exempt until 31 December of the eighth year after taking up the post; not resident in France in the five previous calendar years",
        years := 9, minAbsent := 5, part := fun w _ => mulBp w 3000 }],
    exit := some (ex _yr) }
