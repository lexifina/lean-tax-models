import R4Common

/-!
# Zambia 2025: corporate income tax (1200) and withholding (generated from `R4/specs/zm.json`)

Zambia Revenue Authority, 'Tax information' page (live copy of 2026-11-21 and copy of 2025-05-16); Income Tax (Amendment) Acts 2023-2025. The consolidated Income Tax, VAT and Customs and Excise Acts are not held. amendment Acts from parliament.gov.zm (/acts-of-parliament → /node/<n> → sites/default/files/documents/acts/*.pdf): Customs and Excise (Amendment) Acts No. 25 of 2022, No. 25 of 2023, No. 24 of 2024 (in operation 1 Jan 2025) and No. 11 of 2025 (published 19 Aug 2025); Income Tax (Amendment) Acts No. 17 of 2018, No. 15 of 2019, No. 43 of 2021, No. 24 of 2022, No. 22 of 2023, No. 22 of 2024 (1 Jan 2025) and No. 10 of 2025 (published 19 Aug 2025). Texts(pdftotext -layout). The consolidated Acts (Cap. 322, Cap. 323) are not held: only rates whose figure and unit are printed in an amending Act are modelled.

ZRA, Tax information, Income Tax (worked example): a taxable income of K1 250 000 at the 30 % rate gives K375 000; the page adds that some sectors have other rates set in the Charging Schedule (agriculture 10 %). The Income Tax (Amendment) Act 2024 s. 15 amends paragraph 5 of the Charging Schedule for sector items (e.g. copper-cathode products 20 %), not the general rate. guide, not the Act; the sentence is on the live page (2026), not in the 2025-05-16 capture.

Act No. 17 of 2018 s. 17 (c): "in paragraph 6 (1) ... by the deletion of item (b) and the substitution therefor of the following: (b) the rate of twenty percent for— (i) dividends payable to non-residents; and (ii) payments to non-resident contractors"; Act No. 15 of 2019 s. 11: "(x) tax required to be deducted from the payment of interest, except interest on Treasury Bills and Government bonds to a non-resident, shall be at the rate of twenty percent."; Act No. 43 of 2021: "(iii) by the renumbering of item (x) as item (ix)"; Act No. 10 of 2025 s. 4: "(ix) tax required to be deducted from the payment of interest to a non resident, shall be at the rate of twenty percent." (kernel 2.3.0 incomplete withholding): royalty 20 %: ITA Cap. 323 Charging Schedule para 7 (royalties to non-residents 20 %, final), per the ZRA leaflet 'Withholding Taxes' (2023, copy of 2023-08-04,: royalties 15 % for residents, 20 % for non-residents, final for non-residents); amending Acts 2023-2025 held do not touch the item (official secondary)
-/

namespace ZmGlobal
open TaxKernel TaxKernel.Global

/-- Corporate income tax (2025 & 2026):
* Standard rate 30 % (ITA Cap. 323 Charging Schedule para 3).
* Loss offset capped at 50 % of same-source income (lossFull := 0, lossExcessBp := 5000): Income Tax (Amendment) Act No. 22 of 2024
  s. 3 (in operation 1 Jan 2025; sha256
  `9f0b2709b915ee4883871c1d63ded9208fc0ca81cef12910d8835065650126a2`), substituting ITA Cap. 323 s. 30 (1)-(2):
  "(1) A loss incurred by a person in a charge year from a source shall be deducted from fifty percent of the income of the person
  from the same source on which the loss was incurred." Unchanged for general companies in 2026 (Act No. 17 of 2025 s. 4 adds 70 %
  railway PPP SPV exception only).
* Interest limitation capped at 30 % of tax EBITDA (interestCapBp := 3000, interestSafe := 0): Income Tax (Amendment) Act No. 17 of 2018
  s. 2 (in operation 1 Jan 2019; sha256
  `cb11fb104992954ca0d74a9b029c2fedea3b944218ab4885536c9ee228f72f73`), substituting ITA Cap. 323 s. 29 (1) (a):
  "except that a deduction shall not be allowed on gross interest expense that exceeds thirty percent of the tax earnings before interest,
  tax, depreciation and amortisation;" (s. 29 (6) excludes Banking/Pension/Insurance institutions; Act No. 43 of 2021 s. 5 & Act No. 17
  of 2025 s. 3 amend carry-forward & add 2026 railway PPP SPV 70 % exception; general 30 % cap unchanged in 2025 & 2026). -/
def citR : CorpRegime :=
  { name := "Corporate income tax", sched := Schedule.flat 3000, lossFull := 0, lossExcessBp := 5000, interestCapBp := 3000, interestSafe := 0 }

def minT : R4.MinTax := { bp := 0, fixed := 0, floor := 0, cap := -1, onAssets := false }
#guard R4.corpTax citR minT { profit := 10000999, turnover := 100000000, lossesForward := 0 } 1 == 3000299
#guard R4.corpTax citR minT { profit := 0, turnover := 1000000000, lossesForward := 0 } 1 == 0
#guard R4.corpTax citR minT { profit := 5000000, turnover := 20000000, lossesForward := 30000000 } 1 == 750000
#guard R4.corpTax citR minT { profit := 5000000, turnover := 20000000, lossesForward := 1000000 } 1 == 1200000
#guard R4.corpTax citR minT { profit := 1000000, turnover := 400000000, lossesForward := 0 } 1 == 300000
#guard R4.corpTax citR minT { profit := 1000000, interestExpense := 500000, ebitda := 1500000 } 1 == 315000
#guard R4.corpTax citR minT { profit := 1000000, interestExpense := 300000, ebitda := 1500000 } 1 == 300000
def whtR : Wht :=
  { name := "Withholding tax on payments to non-residents",
    rules := [{ kind := .dividend, rateBp := 2000, statute := "Charging Schedule para 6 (1) (b) (i) (Act 17/2018): 20 %" },
              { kind := .services, rateBp := 2000, statute := "Charging Schedule para 6 (1) (b) (ii) (Act 17/2018): non-resident contractors 20 %" },
              { kind := .interest, rateBp := 2000, statute := "Charging Schedule para 7 item (ix) (Acts 15/2019, 43/2021, 10/2025): 20 %" },
              { kind := .royalty, rateBp := 2000, statute := "ITA Cap. 323 Charging Schedule para 7 item (v) as inserted by Income Tax (Amendment) Act No. 10 of 2012 p. 7 (sha256 0b4beba7...): royalties to non-residents 20 % final (unchanged 2013-2026; corroborated by ZRA WHT leaflet 2023)" }] }
#guard whtR.amount { kind := .dividend, amount := 1000000 } == 200000
#guard whtR.amount { kind := .services, amount := 1000000 } == 200000
#guard whtR.amount { kind := .interest, amount := 1000000 } == 200000
#guard whtR.amount { kind := .royalty, amount := 1000000 } == 200000
/-- Small-business Turnover Tax (ITA Cap. 323 s. 64A & Ninth Schedule Part II) when `company.turnoverRegime = true`
and annual turnover does not exceed K5,000,000:
* 2025 (Act No. 22 of 2024 ss. 8, 14 (b), lines 266-270): 0 % on first K12,000,
  5 % on excess up to K5,000,000.
* 2026 (Act No. 17 of 2025 ss. 7 (b), 16 (b), lines 228-232; corroborated by
  ZRA June 2026 `Turnover-Tax.pdf` p. 3 worked example `K6,000 - K2,500 = K3,500 x 5% = K175`): 0 % on first K30,000,
  5 % on excess up to K5,000,000.
* Companies with turnover > K5,000,000 (or `turnoverRegime` absent/false) are assessed under ordinary 30 % CIT. -/
def isTurnoverEligible (g : CanonGlobal) : Bool :=
  boolField (g.raw.getObjValD "company") "turnoverRegime" false &&
  0 ≤ g.company.turnover && g.company.turnover ≤ 5000000

def turnoverTaxCharge (exemptThr : Int) (yrStatute : String) (g : CanonGlobal) : Charge :=
  let base := pos (g.company.turnover - exemptThr)
  let due := divR .down (500 * base) 10000
  flatCharge .cit "Turnover Tax (5 % on gross turnover above exempt threshold, up to K5 000 000)" due
    (base := g.company.turnover) (bearer := .entity) (statute := yrStatute)

/-- Corporate charitable donations to approved/Government-owned Public Benefit Organisations (ITA Cap. 323 s. 41 (1) & (4),
Act No. 1 of 2009 s. 6): allowed before s. 30 loss carry-forward,
capped at 15 % of assessable income (`company.charitableDonations`, neutral 0). Unchanged in 2025 & 2026. 
* Foreign-source business profit exclusion (ITA Cap. 323 s. 14 (1) (a), lines 1183-1193):
Zambia taxes business profit only from a source within or deemed within the Republic (only foreign interest and dividends
are taxed on residents under s. 14 (1) (b)). `company.foreignSourceProfit` (neutral 0) is excluded before charitable cap & CIT. -/
def foreignProfitExcl (g : CanonGlobal) : Int :=
  pos (intField (g.raw.getObjValD "company") "foreignSourceProfit" 0)

def charitableDed (g : CanonGlobal) (zmProfit : Int) : Int :=
  let don := pos (intField (g.raw.getObjValD "company") "charitableDonations" 0)
  if don ≤ 0 then 0 else min don (divR .down (1500 * pos zmProfit) 10000)

def corporateFor (exemptThr : Int) (totStatute : String) : Family :=
  { name := "1200 Corporate income tax", covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let mainCh :=
        if isTurnoverEligible g then turnoverTaxCharge exemptThr totStatute g
        else
          let fsp := foreignProfitExcl g
          let p1 := g.company.profit - fsp
          let cd := charitableDed g p1
          let co' := if fsp > 0 || cd > 0 then { g.company with profit := p1 - cd } else g.company
          R4.citCharge citR minT co' "Income Tax Act Cap. 323 s. 14 (1) (a) (territorial source rule), s. 41 (Act 1/2009 s. 6: PBO donations <=15 %) & Charging Schedule para 3 (company rate 30 %); unchanged 2025 & 2026" (step := 1)
      [mainCh] ++ whtR.charges g.company }

def corporate : Family :=
  corporateFor 12000 "Income Tax Act Cap. 323 s. 64A & Ninth Schedule Part II (Act No. 22 of 2024 ss. 8, 14 (b), in operation 1 Jan 2025): 0 % up to K12 000, 5 % above K12 000 up to K5 000 000 (excludes consultancy & mining)"

def corporate26 : Family :=
  corporateFor 30000 "Income Tax Act Cap. 323 s. 64A & Ninth Schedule Part II (Act No. 17 of 2025 ss. 7 (b), 16 (b), in operation 1 Jan 2026; ZRA Turnover Tax Guide June 2026 p. 3): 0 % up to K30 000, 5 % above K30 000 up to K5 000 000 (excludes consultancy & mining)"

#guard ((corporate.run [] { id := "tt25", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("turnoverRegime", Lean.Json.bool true)])], company := { profit := 100000, turnover := 1000000 } } []).map (·.due)) == [49400]
#guard ((corporate26.run [] { id := "tt26", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("turnoverRegime", Lean.Json.bool true)])], company := { profit := 100000, turnover := 1000000 } } []).map (·.due)) == [48500]
#guard ((corporate26.run [] { id := "tt26_ex", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("turnoverRegime", Lean.Json.bool true)])], company := { profit := 100000, turnover := 30000 } } []).map (·.due)) == [0]
#guard ((corporate26.run [] { id := "tt26_hi", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("turnoverRegime", Lean.Json.bool true)])], company := { profit := 1000000, turnover := 5000001 } } []).map (·.due)) == [300000]
#guard ((corporate.run [] { id := "ch_co1", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("charitableDonations", Lean.Json.num 100000)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [270000]
#guard ((corporate26.run [] { id := "ch_co2", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("charitableDonations", Lean.Json.num 250000)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [255000]
#guard ((corporate26.run [] { id := "ch_coloss", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("charitableDonations", Lean.Json.num 100000)])], company := { profit := 1000000, turnover := 10000000, lossesForward := 1000000 } } []).map (·.due)) == [135000]
#guard ((corporate.run [] { id := "fsp25", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("foreignSourceProfit", Lean.Json.num 400000)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [180000]
#guard ((corporate26.run [] { id := "fsp26", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("foreignSourceProfit", Lean.Json.num 1000000)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [0]

def corporateNotes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["sector rates (agriculture 10 %, mining, manufacturing of copper products, banks) not modelled; small-business Turnover Tax (Ninth Schedule Part II: 0 % to K12 000 in 2025 / K30 000 in 2026, 5 % up to K5 000 000) modelled when company.turnoverRegime = true (consultancy & mining exclusions not separately flagged)",
   "Income Tax (Amendment) Act No. 10 of 2025 (published 19 Aug 2025) adds s. 14A, a minimum alternative tax of 1 % of turnover (Charging Schedule para 8) credited against income tax for five years; not modelled (regulations under s. 14A (6), application to the 2025 charge year not established)",
   "30 % tax EBITDA interest limitation (ITA Cap. 323 s. 29 (1) (a), Act 17/2018 s. 2, Act 43/2021 s. 5, Act 17/2025 s. 3): Banking/Pension/Insurance exclusions (s. 29 (6)), 2026 railway PPP SPV 70 % cap (s. 29 (1C)), and disallowed-interest carry-forward (s. 29 (4)) not modelled",
   "50 % loss carry-forward cap (ITA Cap. 323 s. 30 (1)-(2), Act 22/2024 s. 3; unchanged for general companies in 2026): same-source restriction, 5/10-year horizon, and 2026 railway PPP SPV 70 % cap (s. 30 (1A)) not modelled",
   "royalties (para 7 (v)) and management/consultancy fees (para 7 (iv)) to non-residents 20 % final (Act No. 10 of 2012 p. 7); non-resident contractors 20 % (para 6 (1) (b) (ii), Act 17/2018)"]

end ZmGlobal
