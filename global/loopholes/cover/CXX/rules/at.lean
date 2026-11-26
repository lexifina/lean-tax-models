-- DOC
**Austria.** EStG 1988 § 103 Abs. 1a: on application, for persons whose move from abroad serves science or research,
a tax-free amount of 30 % of the income from scientific activity taxed at the scale, for five years from the move;
§ 103 Abs. 2: more than five years must have passed since leaving Austria.
EStG 1988 § 27 Abs. 6 Z 1 lit. a: when Austria's right to tax a capital asset is restricted (moving abroad), the asset
is taken as sold at its fair value; special rate 27.5 % (§ 27a Abs. 1 Z 2); instalments for EU/EEA moves (§ 6 Z 6) not
modelled.
Disposals: the holding period (`heldMonths`) and the year acquired are counted from `acquisitionDate` to the date of sale, for the model's own holding-period rules. EStG 1988 § 124b Z 185 lit. a: shares acquired before 1 January 2011 (Altvermögen) are outside § 27 Abs. 3; § 30 Abs. 4:
land not taxable on 31 March 2012 (acquired before 1 April 2002): the gain is 14 % of the proceeds (4.2 % at the 30 % rate).
-- RULES
def ex (_yr : String) : Exit :=
  { name := "Wegzugsbesteuerung (EStG § 27 Abs. 6 Z 1)", statute := "EStG 1988 § 27 Abs. 6 Z 1 lit. a (deemed sale at fair value), § 27a Abs. 1 Z 2 (27.5 %)",
    kinds := [.listedShares, .unlistedShares, .bonds], kind := .flat 2750 }
def rules (_yr : String) : Rules :=
  { inbound := [
      { name := "Zuzugsfreibetrag (EStG § 103 Abs. 1a)",
        statute := "EStG 1988 § 103 Abs. 1a (30 % of the income from scientific activity, five years from the move, on application), Abs. 2 (more than five years since leaving Austria)",
        years := 5, minAbsent := 6, election := true, part := fun w _ => mulBp w 3000 }],
    exit := some (ex _yr),
    acq := [
      { name := "Altvermögen (Anteile vor 2011)", statute := "EStG 1988 § 124b Z 185 lit. a (shares acquired before 1 January 2011 outside § 27 Abs. 3)",
        kinds := [.listedShares, .unlistedShares], before := "2011-01-01" },
      { name := "Altgrundstück (§ 30 Abs. 4)", statute := "EStG 1988 § 30 Abs. 4 Z 2 (land acquired before 1 April 2002: gain 14 % of the proceeds)",
        kinds := [.realEstate, .land, .home], before := "2002-04-01", kind := .gainShareOfProceeds 1400 }] }
