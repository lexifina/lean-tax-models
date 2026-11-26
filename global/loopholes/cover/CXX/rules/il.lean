-- DOC
**Israel.** Real Estate Taxation Law art. 9 (ג1ו): a foreign resident (purchaserStatus nonResident or nonResidentCitizen) buying a dwelling pays the purchase tax rates of an additional dwelling.
Income Tax Ordinance s. 100A: an individual who ceases to be resident is taken to have sold his assets on the day before; the real gain is taxed at 25 % (s. 91 (b) (1); 30 % for a substantial shareholder: not modelled), payable then or on the actual sale.
-- RULES
def ex (_yr : String) : Exit :=
  { name := "Deemed sale on ceasing to be resident (ITO s. 100A)", statute := "Income Tax Ordinance s. 100A (deemed sale the day before ceasing to be resident); s. 91 (b) (1) (25 %)",
    kinds := [.listedShares, .unlistedShares, .bonds, .business], kind := .flat 2500 }
def rules (_yr : String) : Rules :=
  { purchaserForeign := ["nonResidentCitizen", "nonResident"],
    purchaserStatute := "Real Estate Taxation (Appreciation and Acquisition) Law 5723-1963 art. 9 (ג1ו): a foreign resident buying a dwelling pays the rates for a dwelling that is not a single dwelling",
    exit := some (ex _yr) }
