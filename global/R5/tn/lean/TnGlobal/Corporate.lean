import TaxKernel.Global
import R5Common
import TaxKernel.WellFormed

/-!
# Tunisia 2025 & 2026: impôt sur les sociétés (1200)

Source: Code de l'IRPP et de l'IS, DGELF edition 2025 (`law/code2025fr.txt`, SHA-256 edec027a…) and DGELF edition
2026 (`owners/TN/sources/Code_IRPP_IS_2026_fr.pdf`, SHA-256 49f6e72c…, untouched by LF 2026 Loi 2025-17):
* art. 49-I (LF 2020-46, LF 2024-48 art. 37): "Le taux de l'impôt sur les sociétés … est fixé à 20%" (profits from 1 January
  2024); art. 49-I-4: 40 % for banks and insurers (flag `rate40`); art. 49-I-3: 35 % for telecoms, hydrocarbons, large
  retail, car dealers, payment institutions, investment/collection companies and foreign-brand franchisees <30 % integration
  (flag `rate35`); art. 49-I-1: 10 % for agriculture, fishing, handicrafts, regional development and cooperatives (flag `rate10`).
* intercompany dividends (art. 48 III): "En outre, sont déductibles pour la détermination du bénéfice imposable, les
  revenus distribués au sens des dispositions de l'alinéa « a » du paragraphe II et du paragraphe II bis de l'article 29
  et de l'article 31 du présent code." 100 % deduction (`participationBp := 10000`, no minimum stake or holding period)
  for distributed profits of Tunisian IS-liable entities; non-established foreign payers are not separately distinguished.
* loss carry-forward (art. 48 IX): "Le déficit enregistré au titre d'un exercice et dégagé par une comptabilité conforme
  à la législation comptable des entreprises est déduit successivement des résultats des exercices suivants et ce jusqu'à
  la cinquième année inclusivement." 100 % annual offset against current-year profit (`lossFull := -1`, `lossExcessBp := 10000`);
  the 5-year expiry window (10 years against art. 48 VII terdecies debt-abandonment gains) and deduction ordering are assumed
  verified on the supplied `lossesForward` balance.
* minimum tax (art. 49-II): 0,2 % of gross turnover (0,1 % for 10 %-rate companies); fixed floor amounts (500 / 300 TND)
  are not modelled so zero-turnover neutral lines remain 0.
* temporary corporate CSS (Loi 2017-66 art. 53, DL 2022-79 art. 22, LF 2026 art. 87(1), DGI NC 1/2026): 3 % (min 400/200 TND)
  or 4 % for 35 %/40 % sectors (min 500 TND) in 2023-2026: noted in `corporateUnsupported`, excluded from 1200 central CIT.
* non-residents: withholding at 15 % of gross amounts (royalties and fees), 10 % dividends (art. 52-I-c bis), 20 % interest (art. 52-I-c).
-/

namespace TnGlobal
open TaxKernel TaxKernel.Global R5Common

def isRate (co : Company) : Int :=
  if co.flags.contains "rate40" then 4000
  else if co.flags.contains "rate35" then 3500
  else if co.flags.contains "rate10" then 1000
  else 2000

def isMinBp (co : Company) : Int := if isRate co == 1000 then 10 else 20

def is (co : Company) : CorpRegime :=
  { name := "Impôt sur les sociétés",
    sched := Schedule.flat (isRate co),
    minBp := isMinBp co,
    participationBp := 10000,
    participationMinBp := 0 }

def ras : Wht :=
  { name := "Retenue à la source (non-résidents)",
    rules := [.royalty, .services].map (fun k => { kind := k, rateBp := 1500, statute := "Code IRPP-IS art. 52-I-b (15 % of gross amounts to non-residents)" })
      ++ [{ kind := .dividend, rateBp := 1000, statute := "Code IRPP-IS art. 52-I-c bis (10 %, distributed income, art. 29), 52-II (final)" },
          { kind := .interest, rateBp := 2000, statute := "Code IRPP-IS art. 52-I-c (20 %, revenus de capitaux mobiliers), 52-II (final)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem ras_valid : TaxKernel.Global.Wht.wf ras = true := by decide

def corporate : Family :=
  corpFamily "1200 impôt sur les sociétés" is
    (fun co => s!"Code IRPP-IS art. 49-I ({isRate co / 100} %), art. 48 III (100 % dividend deduction), art. 48 IX (loss carry-forward), art. 49-II minimum {if isMinBp co == 10 then "0,1 %" else "0,2 %"} of turnover") ras

def corporateUnsupported (g : CanonGlobal) : List String :=
  corpInputsUnread g false true false false
  ++ (if g.entity == .company && g.company.dividendsReceived ≠ 0 then
      ["dividends received: 100 % deducted under Code IRPP-IS art. 48 III (distributions from IS-liable Tunisian entities under arts. 29 I-II(a)/II bis and 31, no minimum stake/holding); non-established foreign payers not separately distinguished"] else [])
  ++ (if g.entity == .company && g.company.lossesForward ≠ 0 then
      ["losses brought forward: 100 % offset under Code IRPP-IS art. 48 IX; 5-year carry-forward expiry (10 years for art. 48 VII terdecies debt-abandonment gains), regular-accounting requirement, and loss/depreciation ordering assumed verified on supplied lossesForward"] else [])
  ++ (if g.entity == .company then ["corporate minimum tax floors (art. 49-II: 500 TND / 300 TND) and temporary corporate CSS (Loi 2017-66 art. 53, DL 2022-79 art. 22, LF 2026 art. 87(1), DGI NC 1/2026: 3 % min 400/200 TND; 4 % min 500 TND on 35 %/40 % sectors) not charged in 1200 central CIT"] else [])
  ++ (if g.entity == .company && g.company.paymentsAbroad.any (fun p => p.kind == .interest) then ["withholding on interest: 20 % (art. 52-I-c); loans from banks not established in Tunisia 10 % (52-I-e) and currency deposits exempt not distinguished"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (is {}).citTax { profit := 1000000, turnover := 2000000 } == 200000
#guard (is {}).citTax { profit := 0, turnover := 2000000 } == 4000
#guard (is { flags := ["rate35"] }).citTax { profit := 1000000, turnover := 2000000 } == 350000
#guard (is { flags := ["rate10"] }).citTax { profit := 0, turnover := 2000000 } == 2000
-- Art. 48 III: 100 % deduction of distributed profits regardless of stake; art. 49-II minimum tax still applies
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (is {}).citTax { profit := 1000000, turnover := 2000000, dividendsReceived := 300000, participationBp := 500 } == 140000
#guard (is {}).citTax { profit := 300000, turnover := 2000000, dividendsReceived := 300000, participationBp := 10000 } == 4000
-- Art. 48 IX: 100 % offset of eligible losses brought forward against current-year profit
#guard (is {}).citTax { profit := 1000000, turnover := 2000000, lossesForward := 400000 } == 120000

-- O3C literal pins: begin
-- provenance: statute (Code IRPP-IS art. 52-I-b 15 % royalties/services; 52-I-c bis 10 % dividends; 52-I-c 20 % interest)
#guard ras.rules.map (·.rateBp) == [1500, 1500, 1000, 2000]
-- O3C literal pins: end

end TnGlobal
