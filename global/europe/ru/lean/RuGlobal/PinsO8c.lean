import RuGlobal.CfcFixed
import RuGlobal.Npd
import RuGlobal.ShareAnnualLimit
import RuGlobal.LossLimit
import RuGlobal.SocialIt
import RuGlobal.Injury
import RuTax.Basic

/-! # RU pins (O8C): exact-value tests of 2026 literal sites; expected values from the statute and hand arithmetic
(roubles). Law texts held in global/owners/RU/law/ (sha256 first 8 hex): fz176_print.txt 60f64b01,
fz422_2018.txt ad08aad6, capital_persons_provisions.txt 2a9778b7, loss_284p1.txt 76b4cad5,
sme425_427_amendments.txt 7878d7d2, fns_insprem.txt bedc69b9, injury_179_2005.txt 585a0343,
injury_434_2025.txt 7b96950f. -/

namespace RuGlobal.PinsO8c
open TaxKernel

-- provenance: statute (176-FZ, НК РФ ст.227.2 п.2, fz176_print.txt 60f64b01 l.587-590: «одной ... - 27 990 000 рублей»; «двух ... - 52 718 000 рублей»; «увеличивается на 22 727 300 рублей за каждую последующую»; «пяти и более ... - 120 899 900 рублей»: 3 = 52 718 000 + 22 727 300 = 75 445 300; 4 = 98 172 600)
#guard (List.range 6).map (fun i => RuGlobal.CfcFixed.fixedBase (i + 1)) = [27990000, 52718000, 75445300, 98172600, 120899900, 120899900]

-- provenance: statute (422-FZ ст.10 п.1-2 «4 процента» / «6 процентов», ст.12 «1 процента» / «2 процентов», «10 000 рублей», fz422_2018.txt ad08aad6 l.111-126: receipts 1 234 567, business 234 567: private 1 000 000 x 4 % = 40 000; 234 567 x 6 % = 14 074,02; gross 54 074 (whole roubles, truncated as booked); deduction accrual 10 000 + 4 691,34 = 14 691; remaining balance 10 000 caps it: 54 074 - 10 000 = 44 074)
#guard RuGlobal.Npd.tax 1234567 234567 10000 = 44074
-- provenance: statute (same; remaining balance 1 000 000 does not cap: 54 074 - 14 691 = 39 383)
#guard RuGlobal.Npd.tax 1234567 234567 1000000 = 39383

-- provenance: statute (НК РФ ст.224 п.1.1, capital_persons_provisions.txt 2a9778b7 l.29-30: «13 процентов» up to «2,4 миллиона рублей», above «312 тысяч рублей и 15 процентов»: base 3 456 789: 312 000 + 15 % x 1 056 789 = 158 518,35 -> 470 518,35 -> 470 518 (ст.52 п.6 full roubles))
#guard RuGlobal.ShareAnnualLimit.tax 3456789 = 470518

-- provenance: statute (НК РФ ст.284 п.1, loss_284p1.txt 76b4cad5 l.3-4: «8 процентов в 2025 - 2030 годах» federal, «17 процентов в 2017 - 2030 годах» regional, ст.52 п.6 rounding each: base 1 234 567: 98 765,36 -> 98 765; 209 876,39 -> 209 876; total 308 641)
#guard RuGlobal.LossLimit.budgetTax 1234567 = 308641
-- provenance: statute (same, with ст.283 п.2.1 «не более чем на 50 процентов» on the base: 1 234 567 / 2 = 617 283,5: 8 % = 49 382,68 -> 49 383; 17 % = 104 938,195 -> 104 938; total 154 321)
#guard RuGlobal.LossLimit.cappedTax 1234567 = 154321

-- provenance: statute (НК РФ ст.427 п.2.2-2 as amended by 425-FZ ст.2 п.140, sme425_427_amendments.txt 7878d7d2: «15,0 процента в пределах» / «7,6 процента» above; ПП1705 base «2979000 рублей» (fns_insprem.txt bedc69b9): payments 3 456 789: 2 979 000 x 15 % = 446 850 + 477 789 x 7,6 % = 36 311,964 -> 483 161,964 = 4 831 619 640 basis-point ticks)
#guard (RuGlobal.SocialIt.tariff 2026).sched.ticks 3456789 = 4831619640

-- provenance: statute (179-FZ ст.1, injury_179_2005.txt 585a0343 l.11: 32 classes «0,2 0,3 0,4 0,5 0,6 0,7 0,8 0,9 1,0 1,1 1,2 1,3 1,4 1,5 1,7 1,9 2,1 2,3 2,5 2,8 3,1 3,4 3,7 4,1 4,5 5,0 5,5 6,1 6,7 7,4 8,1 8,5» per cent; applied in 2026 by 434-FZ ст.1, injury_434_2025.txt 7b96950f l.21 «Установить, что в 2026 году ...»; in basis points)
#guard RuGlobal.Injury.rates = [20, 30, 40, 50, 60, 70, 80, 90, 100, 110, 120, 130, 140, 150, 170, 190, 210, 230, 250, 280, 310, 340, 370, 410, 450, 500, 550, 610, 670, 740, 810, 850]

-- provenance: statute (НК РФ ст.224 п.1, exchange_code15925_art224.txt 70052962 l.7: «9402 тысячи рублей и 22 процента суммы налоговых баз ... превышающей 50 миллионов рублей»: base 63 456 789: 9 402 000 + 22 % x 13 456 789 = 9 402 000 + 2 960 493,58 = 12 362 493,58; in ticks 9 402 000 x BP + 13 456 789 x 2200 bp)
#guard RuTax.sched.ticks 63456789 = 9402000 * BP + 13456789 * 2200
-- provenance: statute (НК РФ ст.224 п.1.1, exchange_code15925_art224.txt 70052962 l.12: «312 тысяч рублей и 15 процентов суммы налоговых баз ... превышающей 2,4 миллиона рублей»: base 3 456 789: 312 000 + 15 % x 1 056 789 = 470 518,35; ticks 312 000 x BP + 1 056 789 x 1500 bp)
#guard RuTax.schedInv.ticks 3456789 = 312000 * BP + 1056789 * 1500

end RuGlobal.PinsO8c
