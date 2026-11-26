import R4Common
import R4Common.K21
import R4Common.Dated

/-!
# Zambia 2025: VAT (5111) and excises (5121) (generated from `R4/specs/zm.json`)

Zambia Revenue Authority, 'Tax information' page (live copy of 2026-11-21 and copy of 2025-05-16); Income Tax (Amendment) Acts 2023-2025. The consolidated Income Tax, VAT and Customs and Excise Acts are not held. amendment Acts from parliament.gov.zm (/acts-of-parliament → /node/<n> → sites/default/files/documents/acts/*.pdf): Customs and Excise (Amendment) Acts No. 25 of 2022, No. 25 of 2023, No. 24 of 2024 (in operation 1 Jan 2025) and No. 11 of 2025 (published 19 Aug 2025); Income Tax (Amendment) Acts No. 17 of 2018, No. 15 of 2019, No. 43 of 2021, No. 24 of 2022, No. 22 of 2023, No. 22 of 2024 (1 Jan 2025) and No. 10 of 2025 (published 19 Aug 2025). Texts(pdftotext -layout). The consolidated Acts (Cap. 322, Cap. 323) are not held: only rates whose figure and unit are printed in an amending Act are modelled.

ZRA, Tax information, Value Added Tax: "STANDARD RATED SUPPLIES: These are supplies that attract VAT at the prescribed standard rate 16%. ZERO RATED SUPPLIES: These are supplies that attract VAT at 0%. EXEMPT SUPPLIES: These are supplies that do not attract any VAT at all." the Act was not read.

Customs and Excise (Amendment) Act No. 24 of 2024 (in operation 1 Jan 2025), App. II: "(e) heading 9, by the deletion of subheading (3) and the substitution therefor of the following: ... (a) Petroleum spirit (Motor spirit) 2710.12.10 Decalitre K2.34/ltr ... (e) Automotive gas-Oils diesel 2710.19.10 Decalitre K0.75"; "(d) heading 7 ... headings 24.01 and 24.02, by the deletion of the figure 'K400' and the substitution therefor of the figure 'K452'"; "(c) heading 3 ... 2202.10.20, 2202.91.00 and 2202.99.00 by the deletion of the figure 'K0.30' and the substitution therefor of the figure 'K1.00'". Customs and Excise (Amendment) Act No. 11 of 2025 (19 Aug 2025), App. I: "(c) heading 4 ... opposite subheading 2203.00.90, by the deletion of the figure '60%' and the substitution therefor of the figure '50%'; (d) heading 5 ... opposite headings 22.04 and 22.05, by the deletion of the figure '60%' and the substitution therefor of the figure '80%'; (e) heading 6 ... opposite subheadings 2207.10.00, 2207.20.10, 2207.20.90 and Ex.22.08, by the deletion of the figure '60%' and the substitution therefor of the figure '80%'; (f) heading 7 ... 'K452' ... 'K750'".
-/

namespace ZmGlobal
open TaxKernel TaxKernel.Global

def vatX : Vat :=
  { name := "Value Added Tax", standard := 1600, reduced := 0, reduced2 := 0,
    threshold := 0,
    classOf := fun gd => match gd with
      | _ => .standard }

def vat : Family := R4.vatFamily vatX "Value Added Tax Act Cap. 331 (standard rate 16 %), per the Zambia Revenue Authority guide (official secondary; the same sentence in copy of 2025-05-16 and the live page)"

-- the standard rate as printed: 16 % inside a tax-inclusive 11600
#guard vatX.embedded { good := .other, amount := 11600 } == 1600
def accises : List R4.Exc :=
  [ { good := .beer, name := "Excise clear beer (2203.00.90)", advBp := 6000, vatBp := 1600, statute := "Second Schedule heading 4, 2203.00.90: 60 % (to 18 Aug 2025)" },
    { good := .beer, name := "Excise clear beer (2203.00.90)", advBp := 5000, vatBp := 1600, statute := "Second Schedule heading 4, 2203.00.90: 50 % from 19 Aug 2025 (Customs and Excise (Amendment) Act No. 11 of 2025, App. I (c))" },
    { good := .wine, name := "Excise wine (22.04)", advBp := 6000, vatBp := 1600, statute := "Second Schedule heading 5, 22.04: 60 % (to 18 Aug 2025)" },
    { good := .wine, name := "Excise wine (22.04)", advBp := 8000, vatBp := 1600, statute := "Second Schedule heading 5, 22.04: 80 % from 19 Aug 2025 (Customs and Excise (Amendment) Act No. 11 of 2025, App. I (d))" },
    { good := .spirits, name := "Excise spirits (Ex.22.08)", advBp := 6000, vatBp := 1600, statute := "Second Schedule heading 6, Ex.22.08: 60 % (to 18 Aug 2025)" },
    { good := .spirits, name := "Excise spirits (Ex.22.08)", advBp := 8000, vatBp := 1600, statute := "Second Schedule heading 6, Ex.22.08: 80 % from 19 Aug 2025 (Customs and Excise (Amendment) Act No. 11 of 2025, App. I (e))" },
    { good := .petrol, name := "Excise petroleum spirit (2710.12.10)", perUnitNum := 2340, perUnitDen := 1000, vatBp := 1600, statute := "Second Schedule heading 9 (3) (a) (Act No. 24 of 2024): K2.34 per litre" } ]
def exciseWin : List (String × String) := [("", "2025-08-19"), ("2025-08-19", ""), ("", "2025-08-19"), ("2025-08-19", ""), ("", "2025-08-19"), ("2025-08-19", ""), ("", "")]
/-- the rates with their date windows (kernel 2.1 `ExciseRule.validFrom/validTo`; an undated line is taken for the window's share of the year) -/
def accisesD : List ExciseRule := (accises.zip exciseWin).map fun (e, w) => { e.toRule with validFrom := w.1, validTo := w.2 }
def excise : Family := exciseRuleFamily "Excise duty (Customs and Excise Act, Second Schedule)" accisesD
def excT (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- Second Schedule heading 4, 2203.00.90: 60 % (to 18 Aug 2025): dated 2025-01-01 (inside 1 Jan-2025-08-19): 3232
#guard (exciseRuleCharges [accisesD.getD 0 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"amount\":10000,\"quantity\":1000,\"abvBp\":500,\"date\":\"2025-01-01\"}]}")).map (·.due) == [3232]
-- undated 365 000 paid for 365 units: 230/365 of the year -> 230000 for 230 units -> 74352
#guard (exciseRuleCharges [accisesD.getD 0 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"amount\":365000,\"quantity\":365000,\"abvBp\":500}]}")).map (·.due) == [74352]
#guard (exciseRuleCharges [accisesD.getD 0 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"amount\":10000,\"quantity\":1000,\"abvBp\":500,\"date\":\"2025-08-19\"}]}")).map (·.due) == []
-- Second Schedule heading 4, 2203.00.90: 50 % from 19 Aug 2025 (Customs and Excise (Amendment) Act No. 11 of 2025, App. I (c)): dated 2025-08-19 (inside 2025-08-19-31 Dec): 2873
#guard (exciseRuleCharges [accisesD.getD 1 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"amount\":10000,\"quantity\":1000,\"abvBp\":500,\"date\":\"2025-08-19\"}]}")).map (·.due) == [2873]
-- undated 365 000 paid for 365 units: 135/365 of the year -> 135000 for 135 units -> 38793
#guard (exciseRuleCharges [accisesD.getD 1 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"amount\":365000,\"quantity\":365000,\"abvBp\":500}]}")).map (·.due) == [38793]
#guard (exciseRuleCharges [accisesD.getD 1 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"amount\":10000,\"quantity\":1000,\"abvBp\":500,\"date\":\"2025-01-01\"}]}")).map (·.due) == []
-- Second Schedule heading 5, 22.04: 60 % (to 18 Aug 2025): dated 2025-01-01 (inside 1 Jan-2025-08-19): 3232
#guard (exciseRuleCharges [accisesD.getD 2 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"wine\",\"amount\":10000,\"quantity\":1000,\"abvBp\":1200,\"date\":\"2025-01-01\"}]}")).map (·.due) == [3232]
-- undated 365 000 paid for 365 units: 230/365 of the year -> 230000 for 230 units -> 74352
#guard (exciseRuleCharges [accisesD.getD 2 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"wine\",\"amount\":365000,\"quantity\":365000,\"abvBp\":1200}]}")).map (·.due) == [74352]
#guard (exciseRuleCharges [accisesD.getD 2 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"wine\",\"amount\":10000,\"quantity\":1000,\"abvBp\":1200,\"date\":\"2025-08-19\"}]}")).map (·.due) == []
-- Second Schedule heading 5, 22.04: 80 % from 19 Aug 2025 (Customs and Excise (Amendment) Act No. 11 of 2025, App. I (d)): dated 2025-08-19 (inside 2025-08-19-31 Dec): 3830
#guard (exciseRuleCharges [accisesD.getD 3 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"wine\",\"amount\":10000,\"quantity\":1000,\"abvBp\":1200,\"date\":\"2025-08-19\"}]}")).map (·.due) == [3830]
-- undated 365 000 paid for 365 units: 135/365 of the year -> 135000 for 135 units -> 51724
#guard (exciseRuleCharges [accisesD.getD 3 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"wine\",\"amount\":365000,\"quantity\":365000,\"abvBp\":1200}]}")).map (·.due) == [51724]
#guard (exciseRuleCharges [accisesD.getD 3 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"wine\",\"amount\":10000,\"quantity\":1000,\"abvBp\":1200,\"date\":\"2025-01-01\"}]}")).map (·.due) == []
-- Second Schedule heading 6, Ex.22.08: 60 % (to 18 Aug 2025): dated 2025-01-01 (inside 1 Jan-2025-08-19): 3232
#guard (exciseRuleCharges [accisesD.getD 4 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":10000,\"quantity\":1000,\"abvBp\":4000,\"date\":\"2025-01-01\"}]}")).map (·.due) == [3232]
-- undated 365 000 paid for 365 units: 230/365 of the year -> 230000 for 230 units -> 74352
#guard (exciseRuleCharges [accisesD.getD 4 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":365000,\"quantity\":365000,\"abvBp\":4000}]}")).map (·.due) == [74352]
#guard (exciseRuleCharges [accisesD.getD 4 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":10000,\"quantity\":1000,\"abvBp\":4000,\"date\":\"2025-08-19\"}]}")).map (·.due) == []
-- Second Schedule heading 6, Ex.22.08: 80 % from 19 Aug 2025 (Customs and Excise (Amendment) Act No. 11 of 2025, App. I (e)): dated 2025-08-19 (inside 2025-08-19-31 Dec): 3830
#guard (exciseRuleCharges [accisesD.getD 5 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":10000,\"quantity\":1000,\"abvBp\":4000,\"date\":\"2025-08-19\"}]}")).map (·.due) == [3830]
-- undated 365 000 paid for 365 units: 135/365 of the year -> 135000 for 135 units -> 51724
#guard (exciseRuleCharges [accisesD.getD 5 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":365000,\"quantity\":365000,\"abvBp\":4000}]}")).map (·.due) == [51724]
#guard (exciseRuleCharges [accisesD.getD 5 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":10000,\"quantity\":1000,\"abvBp\":4000,\"date\":\"2025-01-01\"}]}")).map (·.due) == []
-- Second Schedule heading 9 (3) (a) (Act No. 24 of 2024): K2.34 per litre: dated 2025-01-01 (inside 1 Jan-31 Dec): 2
#guard (exciseRuleCharges [accisesD.getD 6 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":10000,\"quantity\":1000,\"abvBp\":0,\"date\":\"2025-01-01\"}]}")).map (·.due) == [2]
-- Second Schedule heading 4, 2203.00.90: 60 % (to 18 Aug 2025): 10000 paid for 1 unit(s) at 5 % vol → 3232
#guard (R4.exciseCharges [{ good := .beer, name := "Excise clear beer (2203.00.90)", advBp := 6000, vatBp := 1600, statute := "Second Schedule heading 4, 2203.00.90: 60 % (to 18 Aug 2025)" }] [{ good := .beer, amount := 10000, quantity := 1000, abvBp := 500 }] []).map (·.due) == [3232]
-- Second Schedule heading 4, 2203.00.90: 50 % from 19 Aug 2025 (Customs and Excise (Amendment) Act No. 11 of 2025, App. I (c)): 10000 paid for 1 unit(s) at 5 % vol → 2873
#guard (R4.exciseCharges [{ good := .beer, name := "Excise clear beer (2203.00.90)", advBp := 5000, vatBp := 1600, statute := "Second Schedule heading 4, 2203.00.90: 50 % from 19 Aug 2025 (Customs and Excise (Amendment) Act No. 11 of 2025, App. I (c))" }] [{ good := .beer, amount := 10000, quantity := 1000, abvBp := 500 }] []).map (·.due) == [2873]
-- Second Schedule heading 5, 22.04: 60 % (to 18 Aug 2025): 10000 paid for 1 unit(s) at 12 % vol → 3232
#guard (R4.exciseCharges [{ good := .wine, name := "Excise wine (22.04)", advBp := 6000, vatBp := 1600, statute := "Second Schedule heading 5, 22.04: 60 % (to 18 Aug 2025)" }] [{ good := .wine, amount := 10000, quantity := 1000, abvBp := 1200 }] []).map (·.due) == [3232]
-- Second Schedule heading 5, 22.04: 80 % from 19 Aug 2025 (Customs and Excise (Amendment) Act No. 11 of 2025, App. I (d)): 10000 paid for 1 unit(s) at 12 % vol → 3830
#guard (R4.exciseCharges [{ good := .wine, name := "Excise wine (22.04)", advBp := 8000, vatBp := 1600, statute := "Second Schedule heading 5, 22.04: 80 % from 19 Aug 2025 (Customs and Excise (Amendment) Act No. 11 of 2025, App. I (d))" }] [{ good := .wine, amount := 10000, quantity := 1000, abvBp := 1200 }] []).map (·.due) == [3830]
-- Second Schedule heading 6, Ex.22.08: 60 % (to 18 Aug 2025): 10000 paid for 1 unit(s) at 40 % vol → 3232
#guard (R4.exciseCharges [{ good := .spirits, name := "Excise spirits (Ex.22.08)", advBp := 6000, vatBp := 1600, statute := "Second Schedule heading 6, Ex.22.08: 60 % (to 18 Aug 2025)" }] [{ good := .spirits, amount := 10000, quantity := 1000, abvBp := 4000 }] []).map (·.due) == [3232]
-- Second Schedule heading 6, Ex.22.08: 80 % from 19 Aug 2025 (Customs and Excise (Amendment) Act No. 11 of 2025, App. I (e)): 10000 paid for 1 unit(s) at 40 % vol → 3830
#guard (R4.exciseCharges [{ good := .spirits, name := "Excise spirits (Ex.22.08)", advBp := 8000, vatBp := 1600, statute := "Second Schedule heading 6, Ex.22.08: 80 % from 19 Aug 2025 (Customs and Excise (Amendment) Act No. 11 of 2025, App. I (e))" }] [{ good := .spirits, amount := 10000, quantity := 1000, abvBp := 4000 }] []).map (·.due) == [3830]
-- Second Schedule heading 9 (3) (a) (Act No. 24 of 2024): K2.34 per litre: 10000 paid for 1 unit(s) at 0 % vol → 2
#guard (R4.exciseCharges [{ good := .petrol, name := "Excise petroleum spirit (2710.12.10)", perUnitNum := 2340, perUnitDen := 1000, vatBp := 1600, statute := "Second Schedule heading 9 (3) (a) (Act No. 24 of 2024): K2.34 per litre" }] [{ good := .petrol, amount := 10000, quantity := 1000, abvBp := 0 }] []).map (·.due) == [2]

def consumptionNotes (g : CanonGlobal) : List String :=
  if g.consumption.isEmpty then [] else
  ["zero-rated and exempt supplies are not listed in the guide: not applied", "alcohol rates by date: 1 Jan-18 Aug 2025 the Second Schedule as amended to 1 Jan 2025 (60 %); from 19 Aug 2025 Act No. 11 of 2025 App. I (c)-(e): clear beer 50 %, wine and spirits 80 % (an undated line is taken for each window's share of the year); its tobacco K750 and non-alcoholic drinks K2.00 are not modelled (units not read)", "cigarettes (24.02: K452 from 1 Jan 2025), non-alcoholic drinks (2202.10.20: K1.00) and diesel (2710.19.10: K0.75) are not modelled: the amending Acts print the figure but not the unit it is charged per (the consolidated Second Schedule is not held); opaque beer 2203.00.10 not modelled"]

end ZmGlobal
