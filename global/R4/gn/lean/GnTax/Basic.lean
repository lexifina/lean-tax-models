import GnTax.Params

/-!
# Guinea 2025: impôt sur les traitements et salaires (ITS), impôt sur les pensions, IRCM

The 2021 code levies the ITS by a final monthly withholding (arts. 61-64) on gross pay less the employee's compulsory
social-insurance and pension contributions (art. 58); pensions bear the same monthly rates (arts. 66-69). There is no
family allowance of any kind and no zero-rated amount besides the first band. W5 pattern A (2026-11-20): the employee CNSS
contribution is 5 % of the monthly wage up to the plafond, deducted under art. 58. Source: the CNSS page "Cotisations
sociales employeurs" (cnss.gov.gn, fetched 2026-11-20; official secondary: the décrets fixing the rates and the
plafond under the Code de sécurité sociale 1994 arts. 32-33, which the CNSS also publishes, were not reached): "Le
plafond est de 2 500 000 GNF Le plancher est de 550 000 GNF ... Il représente 23% du salaire soumis à cotisation ...
Employeur 18% Salarié 5%". The plancher (a positive wage below 550 000 assessed on 550 000) is not applied (the
model's annual wage need not be 12 full months). `"w5Contrib": false` restores the pre-W5 model. The year is twelve
equal months.
-/

namespace GnTax
open TaxKernel

def months : List Int := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
def monthOf (annual : Int) (m : Int) : Int := annual * m / 12 - annual * (m - 1) / 12

def monthTax (g : Int) : Int := divR .down (monthly.ticks (pos g)) BP
def yearTax (x : Int) : Int := sumInts (months.map fun m => monthTax (monthOf x m))

/-- W5 pattern A: CNSS employee 5 % of the month's wage up to the plafond 2 500 000 GNF (CNSS page). -/
def cnssEmpBp : Int := 500
def cnssPlafond : Int := 2500000
def cnssMonth (g : Int) : Int := divR .down (min (pos g) cnssPlafond * cnssEmpBp) BP
def cnssYear (x : Int) : Int := sumInts (months.map fun m => cnssMonth (monthOf x m))
/-- Art. 58: the ITS base is the month's pay less the employee's compulsory contributions. -/
def yearTaxNet (x : Int) : Int := sumInts (months.map fun m => monthTax (monthOf x m - cnssMonth (monthOf x m)))
/- CNSS page: 23 % = 18 % + 5 %; at or above the plafond the employee pays 125 000 a month. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard 1800 + cnssEmpBp = 2300 ∧ cnssMonth 2500000 = 125000 ∧ cnssMonth 9000000 = 125000 ∧ cnssMonth 1000000 = 50000

def out (c : HouseholdLine) : Out :=
  let w5 := (c.bool? "w5Contrib").getD true
  let its := sumInts (c.adults.map fun a => if w5 then yearTaxNet a.wages else yearTax a.wages)
  let es := if w5 then sumInts (c.adults.map fun a => cnssYear a.wages) else 0
  let ipr := sumInts (c.adults.map fun a => yearTax a.pension)
  let ircm := divR .down (pos c.dividends * dividendRate + pos c.interest * interestRate) BP
  let unsup :=
    ["ITS rates use the 2021 CGI schedule; later amendments not fully verified",
     (if w5 then "employeeSocial: CNSS employee 5 % up to the 2 500 000 plafond (CNSS page, official secondary), deducted (art. 58); the 550 000 plancher not applied" else "employeeSocial: CNSS employee contributions not modelled (rate not read); the art. 58 deduction is therefore not taken"),
     "interest: taxed at 15 %; interest on savings accounts and term deposits over 3 months is exempt (art. 190 II), not distinguishable"] ++
    (if c.rentalIncome != 0 then ["rentalIncome: impôt sur les revenus fonciers not modelled"] else []) ++
    (if c.capitalGains != 0 then ["capitalGains: not modelled"] else []) ++
    (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: impôt sur les bénéfices 25 % of the net profit (CGI arts. 107 bis, 150); the taxe professionnelle unique of small businesses, the CGA allowance (art. 107 ter) and the minimum tax are not modelled"] else [])
  /- CGI (Loi L/2021/032/AN, held exchange/law/GN/Loi-2021-32.pdf) art. 107 bis: « Le taux de l'Impôt sur les Bénéfices
  Industriels et Commerciaux est de vingt-cinq pourcent (25%). Pour le calcul de l'impôt, toute fraction du bénéfice
  imposable inférieure à 1000 FG est négligée »; art. 150: the same 25 % for the Bénéfices Non Commerciaux. Each
  adult's `selfEmployment` is the net taxable profit under the real regime. -/
  let bic := sumInts (c.adults.map fun a => (pos a.selfEmployment / 1000) * 1000 * 25 / 100)
  Out.make c "GN" "GNF" (its + ipr + ircm + bic) (employeeSocial := es)
    (detail := [Out.d "businessProfitsTax" bic, Out.d "cnssEmployee" es, Out.d "its" its, Out.d "pensionTax" ipr, Out.d "ircm" ircm,
                Out.d "taxableIncome" (sumInts (c.adults.map fun a => pos a.wages + pos a.pension)),
                Out.dStr "note" "CGI L/2021/032/AN arts. 57-69: final monthly ITS 0/5/8/10/15/20 % (also pensions); IRCM 15 % final (arts. 189-191)"])
    (unsupported := unsup)

def country : Country :=
  { code := "GN", name := "Guinea (ITS, pensions tax, IRCM)", currency := "GNF", year := "2025", compute := out }

end GnTax

-- O3b literal pins: begin (expected values by hand from the law; arithmetic in comments)
-- provenance: statute (CGI art. 107 bis: "Le taux de l'Impôt sur les Bénéfices Industriels et Commerciaux est de vingt-cinq pourcent (25%) ... toute fraction du bénéfice imposable inférieure à 1000 FG est négligée")
-- self-employment 12345678 -> 12345000 x 25 % = 3086250
#guard (GnTax.out { id := "h", adults := [{ selfEmployment := 12345678 }] }).incomeTax == 3086250
-- provenance: statute (CGI art. 189 II: dividends "au taux de quinze pourcent (15%)"; art. 190 III interest 15 %)
-- dividends 1234567 x 15 % = 185185.05 -> 185185; interest 7654321 x 15 % = 1148148.15 -> 1148148
#guard (GnTax.out { id := "h", dividends := 1234567 }).incomeTax == 185185
#guard (GnTax.out { id := "h", interest := 7654321 }).incomeTax == 1148148
-- provenance: statute (CGI art. 63 monthly ITS: 0 to 1 000 000 0 %; to 3 000 000 5 %; to 5 000 000 8 %; to 10 000 000 10 %; to 20 000 000 15 %; above 20 %; art. 68 pensions at the same rates)
-- month 23456789: 2000000x5% 100000 + 2000000x8% 160000 + 5000000x10% 500000 + 10000000x15% 1500000 + 3456789x20% 691357.8 = 2951357.8 -> 2951357
#guard GnTax.monthTax 23456789 == 2951357
-- pension 281481468 a year = 12 x 23456789: 12 x 2951357 = 35416284
#guard (GnTax.out { id := "h", adults := [{ pension := 281481468 }] }).incomeTax == 35416284
-- O3b literal pins: end
-- O3C literal pins: begin (hand arithmetic from the law; not model output)
-- provenance: statute (CGI L/2021/032/AN art. 57-69, ITS/IPR charged on each month's pay; annual figure split in 12 months)
-- pension 281481474 = 12 x 23456789 + 6: months 2,4,6,8,10,12 get 23456790, odd months 23456789;
-- monthTax 23456790 = 2951357.8 + 0.2 = 2951358, monthTax 23456789 = 2951357; year 6 x 2951358 + 6 x 2951357 = 35416290
#guard (GnTax.out { id := "h", adults := [{ pension := 281481474 }] }).incomeTax == 35416290
-- O3C literal pins: end
