-- DOC
**SM.** Disposals: the holding period (`heldMonths`) and the year acquired are counted from `acquisitionDate` to the date of sale, for the model's own holding-period rules.
-- RULES
def rules (_yr : String) : Rules :=
  { acq := [] }
