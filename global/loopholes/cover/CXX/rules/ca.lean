-- DOC
**Canada.** ITA s. 128.1 (4) (b): an individual who ceases to be resident is deemed to have disposed of each property
(other than Canadian real property and certain other property) at fair market value; one half of the gain is a
taxable capital gain (s. 38 (a)) taxed at the federal and Ontario rates.
Disposals: the holding period (`heldMonths`) and the year acquired are counted from `acquisitionDate` to the date of sale, for the model's own holding-period rules.
Land Transfer Tax Act (Ontario) s. 9.2: the first-time purchaser refund is for Canadian citizens and permanent residents only.
-- RULES
def ex (_yr : String) : Exit :=
  { name := "Deemed disposition on emigration (ITA s. 128.1 (4))", statute := "ITA s. 128.1 (4) (b) (deemed disposition at fair market value), s. 38 (a) (one half taxable)",
    kinds := [.listedShares, .unlistedShares, .bonds], kind := .ordinary 5000 }
def rules (_yr : String) : Rules :=
  { exit := some (ex _yr),
    purchaserForeign := ["foreignResident", "nonResident"],
    purchaserStatute := "Land Transfer Tax Act (Ontario) s. 9.2 (first-time purchaser refund only for Canadian citizens and permanent residents)" }
