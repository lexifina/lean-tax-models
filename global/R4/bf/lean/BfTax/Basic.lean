import BfTax.Params

/-!
# Burkina Faso 2025: impôt unique sur les traitements et salaires (IUTS), IRF, IRCM, CNSS

The IUTS is "calculé et retenu mensuellement" (art. 112) on the month's net taxable pay (art. 111); the year is twelve
equal months, with the annual regularisation of art. 119 on the same basis. Spouses are taxed separately (art. 113 3)):
the family charges go to the husband unless retained by the employed wife; reading: to the higher earner; a spouse
without pay is one charge (art. 113 2) c)). Pensions are exempt (art. 106 3)). The IRF and IRCM are schedular taxes
withheld at source; no global income tax applies to individuals' wages.

Reading: the household's wage is the "salaire de base" of art. 111 (the contract has no indemnities), so the 25 %
abattement applies to the whole wage; the option `"bfCategory": "superior"` gives the 20 % rate of the higher
categories.
-/

namespace BfTax
open TaxKernel

def months : List Int := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
def monthOf (annual : Int) (m : Int) : Int := annual * m / 12 - annual * (m - 1) / 12

def cnssMonth (g : Int) : Int := if g ≤ 0 then 0 else divR .down (min g cnssMonthlyCeiling * cnssEmployee) BP

/-- Art. 111: net taxable monthly pay. -/
def netMonth (abat g : Int) : Int :=
  if g ≤ 0 then 0 else
  pos (g - min (cnssMonth g) (g * pensionDedCap / BP) - g * abat / BP)

/-- Art. 112-113: one month's IUTS with `n` family charges. -/
def iutsMonth (abat n g : Int) : Int :=
  let t := divR .down (monthly.ticks (netMonth abat g)) BP
  t - divR .down (t * chargeRate n) BP

def iutsYear (abat n w : Int) : Int := sumInts (months.map fun m => iutsMonth abat n (monthOf w m))

def irfYear (rent : Int) : Int :=
  sumInts (months.map fun m =>
    let r := monthOf (pos rent) m
    if r ≤ rentMonthlyExemption then 0 else
    divR .down (irfMonthly.ticks (r - r * rentAbat / BP)) BP)

/-! Ordinary IBICA: CGI 2026 arts. 1, 2 and 13, national Burkina Faso.
Official October 2026 v2: https://dgi.bf/wp-content/uploads/2026/10/CGI-2026-v2.pdf
Held owners/BF/bf-cgi2026.pdf, SHA256 a8acc390c74bc605540ad493c09e6f9381b5a20148b8804810a164256f7f8c5c.
Input bfIbicaTaxableProfit is the verified ordinary IBICA taxable profit after income,
territorial, person, regime and exemption qualification; generic selfEmployment is not
such a qualification. Gross annual IBICA only: credits, MFP settlement and special reductions
remain outside this calculation. The CME gate uses turnover plus the art. 534 exclusions
and art. 535 effective RSI option. Ordinary IBICA qualification remains an input fact in
its separately supplied taxable base. Both year keys share the routine; 2026 read,
2025 fixed figures carried from 2026 and scored unread for independent 2025 evidence.
-/
def ibicaYear (profit : Int) : Int :=
  -- Art. 13: "bénéfice imposable, arrondi aux mille (1.000) francs CFA inférieurs".
  let base := pos profit / 1000 * 1000
  divR .down
    (min base 500000 * 1000 + -- "de 0 à 500.000 francs CFA : 10 %".
     min (pos (base - 500000)) 500000 * 2000 + -- "de 501.000 à 1.000.000 ... : 20 %".
     pos (base - 1000000) * 2750) BP -- "plus de 1.000.000 ... : 27,5 %".

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ibicaYear 1816406 == 374400 -- Sent ordinary taxable-profit case; CGI art. 13.

private def ibicaPerson (a : Lean.Json) : Int :=
  let profit := ((a.getObjValAs? Int "bfIbicaTaxableProfit").toOption).getD 0
  let turnover := (a.getObjValAs? Int "bfCmeAnnualTurnover").toOption
  -- Art. 533: "inférieur à 15 000 000 de francs CFA"; art. 535 effective RSI option.
  let withinCmeTurnover : Bool := match turnover with
    | some t => t >= 0 && t < 15000000
    | none => false
  let rsi := ((a.getObjValAs? Bool "bfCmeRsiOption").toOption).getD false
  -- Art. 534: "La contribution ne s'applique pas" to CSE taxpayers or those exercising a liberal profession.
  -- These statuses exclude CME; the separate supplied ordinary IBICA tax base still establishes its qualification.
  let excludedFromCme := ["bfCmeLiberalProfession", "bfCmeLivestockSector"].any fun key =>
    ((a.getObjValAs? Bool key).toOption).getD false
  if withinCmeTurnover && !rsi && !excludedFromCme then 0 else ibicaYear profit

private def ibicaHousehold (c : HouseholdLine) : Int :=
  let people := ((c.raw.getObjValAs? (Array Lean.Json) "adults").toOption.getD #[]).toList
  sumInts ((people.take c.adults.length).map ibicaPerson)

def out (c : HouseholdLine) : Out :=
  let kids : Int := c.childrenUnder childAgeLimit
  let abat := if (c.str? "bfCategory").getD "" == "superior" then abatSuperior else abatOrdinary
  let married := c.married && c.adults.length == 2
  let ws := c.adults.map (·.wages)
  let top := ws.foldl max 0
  let idxTop := (ws.findIdx? (· == top)).getD 0
  let spouseCharge : Int := if married && ws.any (· ≤ 0) then 1 else 0
  let iuts := sumInts ((ws.zipIdx).map fun (w, i) =>
    if w ≤ 0 then 0 else iutsYear abat (min 4 (if i == idxTop then kids + spouseCharge else 0)) w)
  let irf := irfYear c.rentalIncome
  let ircm := divR .down (pos c.interest * bankInterestRate + pos c.dividends * dividendRate) BP
  let ibica := ibicaHousehold c
  let soc := sumInts (ws.map fun w => sumInts (months.map fun m => cnssMonth (monthOf w m)))
  let unsup :=
    ["IUTS/IRF: CGI 2024/2026 arts. 111-113, 122(4), 125-126 read; LF 2025/LFR 2025 tax-amendment sections reviewed; other regimes and exceptions remain incomplete",
     "employeeSocial: CNSS 5,5 % (décret 2023-0129 art. 3), ceiling 800 000 F per insured per month (arrêté 2022-067 art. 2); later revisions for 2025/2026 not verified",
     -- Décret 2024-0345 du 3 avril 2024 art. 5: «cinq pour cent (5 %) dont deux virgule cinq pour cent (2,5%) à la charge de l’employeur privé et deux virgule cinq pour cent (2,5%) à la charge du travailleur salarié».
     -- Held official PDF: owners/BF/bf-ramu2024-0345.pdf; SHA256 41c89528c6f2e92570afcf6be6098b3c457cc9d4ab8914d198637eefcbbb3c75.
     -- https://legiburkina.gov.bf/documents/9c8f3ba2-d13f-4854-a4d3-5f4eccbe067c/visualiser
     -- National salaried-worker RAMU, art. 4: gross remuneration excluding expense reimbursements; target-year commencement and insured scope unread for 2025/2026, so no charge is wired.
     "employeeSocial: RAMU employee component not modelled; décret 2024-0345 art. 5 allocates 2,5 % to the employee and 2,5 % to the employer; commencement, collection and insured scope for 2025/2026 not verified"] ++
    (if c.capitalGains != 0 then ["capitalGains: not modelled"] else []) ++
    (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: global CME forfait zone A requires explicit per-person receipts and legal qualification (CGI arts. 533-2/534/535/536); ordinary IBICA uses per-person bfIbicaTaxableProfit (verified ordinary taxable base); BNC and other CME regimes not modelled"] else []) ++
    (if c.adults.any (·.pension != 0) then ["pension: civil and military pensions exempt (art. 106 3)); other pensions treated the same (reading)"] else [])
  Out.make c "BF" "XOF" (iuts + irf + ircm + ibica) (employeeSocial := soc)
    (detail := [Out.d "iuts" iuts, Out.d "irf" irf, Out.d "ircm" ircm, Out.d "ibica" ibica,
                Out.d "taxableIncome" (sumInts (ws.map fun w => sumInts (months.map fun m => netMonth abat (monthOf w m)))),
                Out.dStr "note" "CGI 2024/2026 arts. 111-113 IUTS, 122(4)/125-126 IRF; art. 140 IRCM (bank-deposit reading); CNSS decree 2023-0129/order 2022-067, later target-year revisions unverified"])
    (unsupported := unsup)

def country : Country :=
  { code := "BF", name := "Burkina Faso (IUTS, IRF, IRCM, CNSS)", currency := "XOF", year := "2025", compute := out }

end BfTax

-- B6 statute tests: begin (F CFA, 2026 lines; expected values by arithmetic from the anchored rates (BfTax/Anchors.lean) and the quoted CGI articles; not the model's output)
/- CGI art. 111: net taxable monthly pay = base pay less pension contributions "dans la limite de 8 % du salaire de base"
   less the 25 % (20 % for categories P, A, B) professional abatement. CNSS employee pension 5,5 % up to 800 000 a month
   stays below the 8 % limit, so the whole contribution is deducted:
   1 000 000: 1 000 000 - 5,5 % x 800 000 (44 000; limit 80 000) - 250 000 = 706 000
   500 000: 500 000 - 27 500 (limit 40 000) - 125 000 = 347 500
   1 000 000 at 20 %: 1 000 000 - 44 000 - 200 000 = 756 000 -/
-- provenance: statute (CGI art. 111 "dans la limite de 8 % du salaire de base", via anchor anchor_BfTax_pensionDedCap; 25 % abatement, via anchor anchor_BfTax_abatOrdinary; décret 2023-0129 art. 3 5,5 %, arrêté 2022-067 art. 2 800 000)
#guard BfTax.netMonth 2500 1000000 == 706000
#guard BfTax.netMonth 2500 500000 == 347500
#guard BfTax.netMonth 2000 1000000 == 756000
/- CGI art. 122 4): rent of at most 20 000 a month exempt; art. 125: 50 % abatement; art. 126: 18 % to 100 000, 25 % above
   (monthly). Rent 240 000 a year (20 000 a month): 0. 240 012 (20 001 a month): 18 % x (20 001 - 10 000) = 1 800,18 ->
   1 800 a month, 21 600 a year. 2 400 000 (200 000 a month): 18 % x 100 000 = 18 000, 216 000 a year. 3 600 000
   (300 000 a month): 18 % x 100 000 + 25 % x 50 000 = 30 500, 366 000 a year. -/
-- provenance: statute (CGI art. 125 1) "un abattement forfaitaire de 50 %", via anchor anchor_BfTax_rentAbat; art. 126, via anchor anchor_BfTax_irfMonthly; art. 122 4))
#guard BfTax.irfYear 240000 == 0
#guard BfTax.irfYear 240012 == 21600
#guard BfTax.irfYear 2400000 == 216000
#guard BfTax.irfYear 3600000 == 366000
/- CGI art. 140: IRCM 12,5 % on bank deposit interest and 12,5 % on dividends. Household without pay: interest 1 000 000
   -> 125 000; interest 1 000 000 + dividends 1 000 000 -> 250 000. -/
-- provenance: statute (CGI art. 140, via anchors anchor_BfTax_bankInterestRate / anchor_BfTax_dividendRate)
#guard (BfTax.out { id := "b6", year := 2026, interest := 1000000 }).incomeTax == 125000
#guard (BfTax.out { id := "b6", year := 2026, interest := 1000000, dividends := 1000000 }).incomeTax == 250000
-- B6 statute tests: end
