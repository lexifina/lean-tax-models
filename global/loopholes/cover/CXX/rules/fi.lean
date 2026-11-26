-- DOC
**FI.** Disposals: the holding period (`heldMonths`) and the year acquired are counted from `acquisitionDate` to the date of sale, for the model's own holding-period rules.
**Finland.** Laki rajoitetusti verovelvollisen tulon verottamisesta (627/1978) 7 § 1 mom. 1 kohta: 35 % source tax on the wages of a non-resident, after deducting EUR 510 a month (6 §). Tuloverolaki 77 § (ulkomaantyötulo): pay for work abroad is exempt when the work abroad lasts at least six months (stays in Finland at most six days a month on average; taken as met; progression not modelled).
-- RULES
def nr (_yr : String) : NonResident :=
  { name := "Lähdevero palkasta (lähdeverolaki 7 §)", statute := "Laki rajoitetusti verovelvollisen tulon verottamisesta 627/1978, 7 § 1 mom. 1 kohta (35 %), EUR 510 a month deducted",
    kind := .flat 3500, deduction := 6120 }
def fw (_yr : String) : ForeignWork :=
  { name := "Kuuden kuukauden sääntö (TVL 77 §)",
    statute := "Tuloverolaki 77 § (pay for work abroad of at least six months exempt)",
    minDays := 183 }
def rules (_yr : String) : Rules :=
  { acq := [],
    nonResident := some (nr _yr),
    foreignWork := some (fw _yr) }
