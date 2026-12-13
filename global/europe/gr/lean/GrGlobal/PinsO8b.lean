import GrGlobal.Y2026.Pit.Params
/-! Exact-value pins (reviewer O8b, ltm-o8b) for literal sites of `Y2026/Pit/Params.lean` that the +1 probe
(`the build tools`) did not break. Expected values are worked out by hand from the quoted texts
in the docstrings of `Params.lean`; amounts in cents. -/
namespace GRTax26.PinsO8b
open TaxKernel GRTax26

-- provenance: statute (ΚΦΕ art. 15 par. 1(α), ν. 5246/2025 art. 3, tax year 2026: 9/20/26/34/39/44 %)
-- 0 children, age 40, 50,000 €: 900 + 2,000 + 2,600 + 3,400 + 3,900 = 12,800 €
#guard (scale2026 0 40).tax Rule.unitHalfUp (eur 50000) = 1280000
-- provenance: statute (same; 70,000 €: 12,800 + 10,000×39% + 10,000×44% = 12,800 + 3,900 + 4,400 = 21,100 €)
#guard (scale2026 0 40).tax Rule.unitHalfUp (eur 70000) = 2110000
-- provenance: statute (ΚΦΕ art. 15 par. 1(β)-(ε) 2026: 1 child 18 %/24 %: 900+1,800+2,400+3,400+3,900 = 12,400 €)
#guard (scale2026 1 40).tax Rule.unitHalfUp (eur 50000) = 1240000
-- provenance: statute (2 children 16 %/22 %: 900+1,600+2,200+3,400+3,900 = 12,000 €)
#guard (scale2026 2 40).tax Rule.unitHalfUp (eur 50000) = 1200000
-- provenance: statute (3 children 9 %/20 %: 900+900+2,000+3,400+3,900 = 11,100 €)
#guard (scale2026 3 40).tax Rule.unitHalfUp (eur 50000) = 1110000
-- provenance: statute (4 children 0 %/0 %/18 %: 0+0+1,800+3,400+3,900 = 9,100 €)
#guard (scale2026 4 40).tax Rule.unitHalfUp (eur 50000) = 910000
-- provenance: statute ("μειώνεται περαιτέρω κατά δύο ποσοστιαίες μονάδες (2%) για κάθε επιπλέον εξαρτώμενο τέκνο άνω των τεσσάρων": 5 children 16 %: 0+0+1,600+3,400+3,900 = 8,900 €)
#guard (scale2026 5 40).tax Rule.unitHalfUp (eur 50000) = 890000
-- provenance: statute (6 children 14 %: 0+0+1,400+3,400+3,900 = 8,700 €)
#guard (scale2026 6 40).tax Rule.unitHalfUp (eur 50000) = 870000
-- provenance: statute (ΚΦΕ art. 15 par. 1 2026, up to age 25: 0 % on the first two bands: 0+0+2,600+3,400+3,900 = 9,900 €)
#guard (scale2026 0 25).tax Rule.unitHalfUp (eur 50000) = 990000
-- provenance: statute (ages 26-30: 9 % on the first two bands: 900+900+2,600+3,400+3,900 = 11,700 €)
#guard (scale2026 0 26).tax Rule.unitHalfUp (eur 50000) = 1170000
-- provenance: statute (age 30 still 9 %: 11,700 €)
#guard (scale2026 0 30).tax Rule.unitHalfUp (eur 50000) = 1170000
-- provenance: statute (age 31: ordinary scale, 12,800 €)
#guard (scale2026 0 31).tax Rule.unitHalfUp (eur 50000) = 1280000

-- provenance: statute (ΚΦΕ art. 16 par. 1, ν. 4646/2019 art. 9, tax years 2020-2023: 777/810/900/1,120/1,340 € + 220 € per child after the fourth)
#guard creditFull 2022 0 = 77700
#guard creditFull 2022 1 = 81000
#guard creditFull 2022 2 = 90000
#guard creditFull 2022 3 = 112000
#guard creditFull 2022 4 = 134000
-- provenance: statute (5 children 2022: 1,340 + 220 = 1,560 €)
#guard creditFull 2022 5 = 156000
-- provenance: statute (ΚΦΕ art. 16 par. 1 third sentence as written, literal reading GR-1: 1,580 + 220×(5−4) = 1,800 €; 6 children 1,580 + 440 = 2,020 €)
#guard credit2024literal 5 = 180000
#guard credit2024literal 6 = 202000
-- provenance: statute (ΚΦΕ art. 16 par. 2: above 12,000 € reduced by 20 € per 1,000 €; 2026, 0 children, 20,000 €: 777 − 8×20 = 617 €)
#guard Taper.amount (creditTaper 2026 0) (eur 20000) = 61700

-- provenance: statute (ΚΦΕ art. 40 par. 1: "Τα μερίσματα φορολογούνται με συντελεστή πέντε τοις εκατό (5%)")
#guard dividendRate = 500
-- provenance: statute (ΚΦΕ art. 15 par. 6(β): "τριάντα τοις εκατό (30%) του πραγματικού εισοδήματος")
#guard cardShare = 3000
-- provenance: statute (ΚΦΕ art. 40 par. 4 2020-2025: 15/35/45 %; 40,000 €: 12,000×15% + 23,000×35% + 5,000×45% = 1,800 + 8,050 + 2,250 = 12,100 €)
#guard rentScale2020.tax Rule.unitHalfUp (eur 40000) = 1210000

-- provenance: statute (employee EFKA 13.87 % in 2024; 30,000 € × 13.87 % = 4,161 €, under the ceiling 12 × 7,373.53)
#guard (efka 2024).amount (eur 30000) = 416100
-- provenance: statute (ν. 4387/2016 art. 38 par. 2, 2025 ceiling 7,572.62 €/month, rate 13.37 %: 12 × 757,262 = 9,087,144 cents × 0.1337 = 1,214,951.15 -> 1,214,951)
#guard (efka 2025).amount (eur 200000) = 1214951
-- provenance: statute (ν. 4387/2016 art. 97, 2022: Jan-May 14.12 %, Jun-Dec 13.87 %; 12,000 €: 5/12 = 5,000 € × 14.12 % = 706 €, 7,000 € × 13.87 % = 970.90 €; total 1,676.90 €)
#guard efkaAmount 2022 (eur 12000) = 167690
-- provenance: independent (OECD 5/12 convention, same split: 1,676.90 €)
#guard efkaAmount 2022 (eur 12000) (oecd := true) = 167690
-- provenance: independent (EUROMOD 30-June convention: 12,000 € × 13.87 % = 1,664.40 €)
#guard efkaAmount 2022 (eur 12000) (em := true) = 166440
-- provenance: independent (Eurostat 1-January convention: 12,000 € × 14.12 % = 1,694.40 €)
#guard efkaAmount 2022 (eur 12000) (es := true) = 169440

-- provenance: statute (ν. 5078/2023 art. 114: 7.7 % + 2.3 % of insured wages, capped at 12 × national pension 446.87 € in 2026; 20,000 € × 10 % = 2,000 €)
#guard pensionResource 2026 (eur 20000) 1 false false = 200000
-- provenance: statute (main insurance only, 7.7 %: 20,000 € × 7.7 % = 1,540 €)
#guard pensionResource 2026 (eur 20000) 1 false true = 154000
-- provenance: statute (cap: 60,000 € × 10 % = 6,000 € > 12 × 446.87 = 5,362.44 €)
#guard pensionResource 2026 (eur 60000) 1 false false = 536244

-- provenance: statute (ΚΦΕ art. 43Α par. 3, 2022 only; 50,000 €: 8,000×2.2% + 10,000×5% + 10,000×6.5% + 10,000×7.5% = 176+500+650+750 = 2,076 €)
#guard solidarity 2022 (eur 50000) = 207600
-- provenance: statute (300,000 €: 176+500+650 + 25,000×7.5% + 155,000×9% + 80,000×10% = 176+500+650+1,875+13,950+8,000 = 25,151 €)
#guard solidarity 2022 (eur 300000) = 2515100

-- provenance: statute (ν. 4512/2018 art. 214 par. 5-6: equivalised income up to 6,000 €: 70 € per child for two, 140 € from the third; 3 children: 12 × (70×2 + 140) = 3,360 €)
#guard childBenefitAnnual (eur 6000) 3 = 336000
-- provenance: statute (6,000.01-10,000 €: 42/84 €; 3 children 12 × (84 + 84) = 2,016 €)
#guard childBenefitAnnual (eur 6000 + 1) 3 = 201600
#guard childBenefitAnnual (eur 10000) 3 = 201600
-- provenance: statute (10,000.01-15,000 €: 28/56 €; 3 children 12 × (56 + 56) = 1,344 €)
#guard childBenefitAnnual (eur 10000 + 1) 3 = 134400
#guard childBenefitAnnual (eur 15000) 3 = 134400
-- provenance: statute (above 15,000 €: no benefit)
#guard childBenefitAnnual (eur 15000 + 1) 3 = 0
-- provenance: statute (ν. 4512/2018 art. 214 par. 8: "δεν υπερβαίνουν το 18ο έτος")
#guard benefitAgeLimit = 18

end GRTax26.PinsO8b
