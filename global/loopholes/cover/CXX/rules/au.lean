-- DOC
**Australia.** Income Tax Rates Act 1986 Sch. 7 Part II: foreign residents are taxed at 30 % to $135,000, 37 % to
$190,000 and 45 % above, without the tax-free threshold and without the Medicare levy (2024-25 and 2025-26). ITAA 1997
s. 104-160 (CGT event I1): an individual who stops being a resident is taken to dispose of each CGT asset that is not
taxable Australian property at market value; the gain is discounted by 50 % (s. 115-25, held 12 months) and taxed at
the scale (the s. 104-165 choice to defer is not modelled).
Disposals: the holding period (`heldMonths`) and the year acquired are counted from `acquisitionDate` to the date of sale, for the model's own holding-period rules. ITAA 1997 s. 104-10 (5) (a): a capital gain on an asset acquired before 20 September 1985 is disregarded.
Duties Act 1997 (NSW) s. 104J, 104N: a foreign person (not an Australian citizen and not ordinarily resident) pays surcharge purchaser duty.
-- RULES
def nr (_yr : String) : NonResident :=
  { name := "Foreign resident rates (ITRA 1986 Sch. 7 Pt. II)", statute := "Income Tax Rates Act 1986 Schedule 7 Part II: 30 % to $135,000, 37 % to $190,000, 45 % above (no tax-free threshold, no Medicare levy)",
    kind := .bands [(0, 3000), (135000, 3700), (190000, 4500)] }
def ex (_yr : String) : Exit :=
  { name := "CGT event I1 (ITAA 1997 s. 104-160)", statute := "ITAA 1997 s. 104-160 (deemed disposal at market value of assets that are not taxable Australian property on ceasing to be resident), s. 115-25 (50 % discount)",
    kinds := [.listedShares, .unlistedShares, .bonds], kind := .ordinary 5000 }
def rules (_yr : String) : Rules :=
  { nonResident := some (nr _yr), exit := some (ex _yr),
    acq := [
      { name := "pre-CGT asset", statute := "ITAA 1997 s. 104-10 (5) (a) (acquired before 20 September 1985: gain disregarded)",
        kinds := [.home, .realEstate, .land, .listedShares, .unlistedShares, .bonds, .business, .other], before := "1985-09-20" }],
    purchaserForeign := ["foreignResident", "nonResident"],
    purchaserStatute := "Duties Act 1997 (NSW) s. 104J (foreign person: Foreign Acquisitions and Takeovers Act 1975 s. 4, an individual not ordinarily resident in Australia), s. 104N (surcharge purchaser duty)" }
