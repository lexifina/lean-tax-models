import CaGlobal.Y2026.Pit.Household

/- O7C pins, 2026 federal rates in the ITA (law/ita_fulltext_20261211.txt, sha d2763632..., from
laws-lois.justice.gc.ca/eng/acts/I-3.3/FullText.html, read 2026-12-11). Amounts in cents; pct rounds half up.
Expected values by hand from the statute, not the model's output. -/

/- provenance: statute (ITA s.82(1)(b)(ii)(D), l.14229: "for taxation years that end after 2011, 38%").
Eligible dividends $12,345.67: 1 234 567 x 38 % = 469 135.46 -> 469 135 cents. -/
#guard (CaTax26.income { age := 45, wages := 0, se := 0, pension := 0, interest := 0, dividends := 1234567, capitalGains := 0, rent := 0, rrsp := 0 } CaTax26.y2026).grossUp == 469135

/- provenance: statute (ITA s.146(1) "RRSP deduction limit": "18% of the individual's earned income"; 2026 dollar
limit $33,810 per anchor). Wages $98,765.43, contribution $50,000: 9 876 543 x 18 % = 1 777 777.74 -> 1 777 778. -/
#guard (CaTax26.income { age := 45, wages := 9876543, se := 0, pension := 0, interest := 0, dividends := 0, capitalGains := 0, rent := 0, rrsp := 5000000 } CaTax26.y2026).rrspDeducted == 1777778

/- provenance: statute (ITA s.122.7(2) A(a), l.25874: "27% of the amount, if any, by which the individual's working
income ... exceeds $3,000"; B(a), l.25876: "15% of the amount, if any, by which the adjusted net income ... exceeds"
the threshold, indexed for 2026 to $27,392 as in y2026). Single, working income $6,123.45, net income $28,765.43:
A = 27 % x 312 345 = 84 333.15 -> 84 333 (below the $1,665 cap); B = 15 % x (2 876 543 - 2 739 200 = 137 343)
= 20 601.45 -> 20 601; CWB = 63 732 cents. -/
#guard CaTax26.cwb false [612345] [2876543] CaTax26.y2026 == 63732
