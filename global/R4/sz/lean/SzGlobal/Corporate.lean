import R4Common
import TaxKernel.WellFormed

/-!
# Eswatini 2025: corporate income tax (1200) and withholding (generated from `R4/specs/sz.json`)

No usable 2025 text for these headings: the Income Tax Order 1975 extraction shows only individual tables; the company rate and the VAT Act 2011 text were not located. Fetched from ers.org.sz (`global/R4/fetch/sz8/`, SHA256SUMS): VAT Act 2011, VAT Regulations, VAT (Rates) (Amendment) Regulations 2018 (OCR), VAT (Amendment) Act 2022 (OCR), LN 130 of 2025 (OCR), ERS pages 'Rates and thresholds', 'Withholding', 'VAT'. Pass 9 (excise): the Eswatini Revenue Service's Excise page (ers.org.sz/CustomExcise/Excisepage, saved in `R4/fetch/sz8/CustomExcise_Excisepage.html`) states that excise is charged at the rates of the SACU tariff schedule and links to SARS's 'Schedules to the Customs and Excise Act'; the 2025/2026 SACU rates are those read for ZA (Act 3 of 2026 Sch. II, `R4/fetch/za8/`).

ERS 'Rates and thresholds' (live 2026-11-21; facts restated): companies pay 27,5 % of taxable income, since 1 July 2013 (superseded by the 25 % of the Income Tax Act 2023 from 1 July 2024, PwC Eswatini reviewed 17.11.2026: 2025 fix X3). The Income Tax Order 1975 held prints only individual tables; the Income Tax (Amendment) Act 2023 (scanned) was not read. Grade B.

ERS 'Withholding' (live 2026-11-21): "Every person who makes any payment of royalty or management fee or both to a person not ordinarily resident in Swaziland is required to withhold tax. The rate of tax is fifteen percent of the gross amount of any management charge. The tax is final"; "The non-resident person is liable to withholding tax at the rate of fifteen percent on the gross amount of any payment derived by the non-resident under a Swaziland source services contract"; "The debtor ... shall withhold and remit to ERS tax equal to ten per cent of the interest that accrues to or in favour of the non-resident." Twelfth pass (kernel 2.3.0 grade-C withholding): dividend 15 %: Income Tax Order 1975 s. 21 (2) (non-resident shareholders tax 15 %; the 12,5 % SACU proviso deleted by the Income Tax (Amendment) Act 2023 s. 10)

O7B 13 Dec 2026 (law/sz_IncomeTaxAmendmentAct2023.ocr.txt, OCR of the ERS scan): s. 11 "Section 27 of the Order is amended after paragraph (c) by deleting the word \"ten\" ... and replacing it with \"fifteen\"": non-residents tax on interest 15 % (the ERS Withholding page quoted above predates the Act; ERS Rates and thresholds: "Non-resident tax on interest I Outside SACU 15%"). The Act s. 1 (2) commences by Minister's Gazette notice (not held); the model already applies the same Act's 25 % company rate.
-/

namespace SzGlobal
open TaxKernel TaxKernel.Global

def citR : CorpRegime :=
  { name := "Corporate income tax", sched := Schedule.flat 2500, lossFull := -1, lossExcessBp := 10000 }

-- provenance: property (well-formedness of the parameter record)
theorem citR_valid : TaxKernel.Global.CorpRegime.wf citR = true := by decide

def minT : R4.MinTax := { bp := 0, fixed := 0, floor := 0, cap := -1, onAssets := false }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard R4.corpTax citR minT { profit := 10000999, turnover := 100000000, lossesForward := 0 } 1 == 2500249
#guard R4.corpTax citR minT { profit := 0, turnover := 1000000000, lossesForward := 0 } 1 == 0
#guard R4.corpTax citR minT { profit := 5000000, turnover := 20000000, lossesForward := 30000000 } 1 == 0
#guard R4.corpTax citR minT { profit := 1000000, turnover := 400000000, lossesForward := 0 } 1 == 250000
def whtR : Wht :=
  { name := "Withholding on payments to non-residents",
    rules := [{ kind := .royalty, rateBp := 1500, statute := "ITO 1975 (ERS guide): royalties 15 %" },
              { kind := .services, rateBp := 1500, statute := "ITO 1975 (ERS guide): management fees and services contracts 15 %" },
              { kind := .interest, rateBp := 1500, statute := "Income Tax Order 1975 s. 27 as amended by the Income Tax (Amendment) Act 20 of 2023 s. 11 (\"deleting the word ten ... and replacing it with fifteen\"): non-residents tax on interest 15 %" },
              { kind := .dividend, rateBp := 1500, statute := "Income Tax Order 1975 s. 21 (2) (non-resident shareholders tax 15 %; the 12,5 % SACU proviso deleted by the Income Tax (Amendment) Act 2023 s. 10)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem whtR_valid : TaxKernel.Global.Wht.wf whtR = true := by decide
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard whtR.amount { kind := .royalty, amount := 1000000 } == 150000
#guard whtR.amount { kind := .services, amount := 1000000 } == 150000
#guard whtR.amount { kind := .dividend, amount := 1000000 } == 150000
-- provenance: statute (ITO 1975 s. 27 as amended by Act 20 of 2023 s. 11: "fifteen" per centum of the interest; 15 % x 1 234 567 = 185 185,05 -> 185 185)
#guard whtR.amount { kind := .interest, amount := 1234567 } == 185185
def corporate : Family :=
  { name := "1200 Corporate income tax", covers := [.cit],
    run := fun _ g _ => if g.entity != .company then [] else [R4.citCharge citR minT g.company "Income Tax Act 2023 (in force 1 July 2024): company rate 25 %, down from 27,5 %, per PwC Eswatini (reviewed 17.11.2026, secondary; 2025 fix X3)" (step := 1)] ++ whtR.charges g.company }

def corporateNotes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["the 25 % company rate (in force 1 July 2024) is PwC Eswatini's statement of the Income Tax Act 2023; the Act's text was not read (grade B); the ERS page still prints 27,5 %"]

end SzGlobal
