-- DOC
**UK.** Disposals: the holding period (`heldMonths`) and the year acquired are counted from `acquisitionDate` to the date of sale, for the model's own holding-period rules.
SDLT: a purchaser with `purchaserStatus` nonResident or nonResidentCitizen is a non-resident purchaser (FA 2003 Sch. 9A).
-- RULES
def rules (_yr : String) : Rules :=
  { acq := [],
    purchaserForeign := ["nonResidentCitizen", "nonResident"],
    purchaserStatute := "FA 2003 Sch. 9A (non-resident purchaser: not present in the UK on 183 days in the 12 months before; 2 % added to each rate)" }
