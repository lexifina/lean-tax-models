import TaxKernel.Global
import R5Common

/-!
# Tunisia 2025: impôt sur les sociétés (1200)

Source: Code de l'IRPP et de l'IS, DGELF edition 2025 (the 1.x model's source):
* art. 49-I (LF 2020-46, LF 2024-48 art. 37): "Le taux de l'impôt sur les sociétés … est fixé à 20%" (profits from 1 January
  2024); art. 49-I-4: 40 % for banks and insurers (flag `rate40`); art. 49-I-3: 35 % for telecoms, hydrocarbons, large
  retail, car dealers, payment institutions, investment/collection companies and foreign-brand franchisees <30 % integration
  (flag `rate35`); art. 49-I-1: 10 % for agriculture, fishing, handicrafts, regional development and cooperatives (flag `rate10`).
* minimum tax (art. 49-II): 0,2 % of gross turnover (0,1 % for 10 %-rate companies); fixed floor amounts (500 / 300 TND)
  are not modelled so zero-turnover neutral lines remain 0.
* temporary corporate CSS (Loi 2017-66 art. 53, DL 2022-79 art. 22, LF 2026 art. 87(1), DGI NC 1/2026): 3 % (min 400/200 TND)
  or 4 % for 35 %/40 % sectors (min 500 TND) in 2023-2026: noted in `corporateUnsupported`, excluded from 1200 central CIT.
* non-residents: withholding at 15 % of gross amounts (royalties and fees).
-/

namespace TnGlobal
open TaxKernel TaxKernel.Global R5Common

def isRate (co : Company) : Int :=
  if co.flags.contains "rate40" then 4000
  else if co.flags.contains "rate35" then 3500
  else if co.flags.contains "rate10" then 1000
  else 2000

def isMinBp (co : Company) : Int := if isRate co == 1000 then 10 else 20

def is (co : Company) : CorpRegime := { name := "Impôt sur les sociétés", sched := Schedule.flat (isRate co), minBp := isMinBp co }

def ras : Wht :=
  { name := "Retenue à la source (non-résidents)",
    rules := [.royalty, .services].map (fun k => { kind := k, rateBp := 1500, statute := "Code IRPP-IS art. 52-I-b (15 % of gross amounts to non-residents)" })
      ++ [{ kind := .dividend, rateBp := 1000, statute := "Code IRPP-IS art. 52-I-c bis (10 %, distributed income, art. 29), 52-II (final)" },
          { kind := .interest, rateBp := 2000, statute := "Code IRPP-IS art. 52-I-c (20 %, revenus de capitaux mobiliers), 52-II (final)" }] }

def corporate : Family := corpFamily "1200 impôt sur les sociétés" is (fun co => s!"Code IRPP-IS art. 49-I ({isRate co / 100} %), art. 49-II minimum {if isMinBp co == 10 then "0,1 %" else "0,2 %"} of turnover") ras

def corporateUnsupported (g : CanonGlobal) : List String :=
  corpInputsUnread g true true false true
  ++ (if g.entity == .company then ["corporate minimum tax floors (art. 49-II: 500 TND / 300 TND) and temporary corporate CSS (Loi 2017-66 art. 53, DL 2022-79 art. 22, LF 2026 art. 87(1), DGI NC 1/2026: 3 % min 400/200 TND; 4 % min 500 TND on 35 %/40 % sectors) not charged in 1200 central CIT"] else [])
  ++ (if g.entity == .company && g.company.paymentsAbroad.any (fun p => p.kind == .interest) then ["withholding on interest: 20 % (art. 52-I-c); loans from banks not established in Tunisia 10 % (52-I-e) and currency deposits exempt not distinguished"] else [])

#guard (is {}).citTax { profit := 1000000, turnover := 2000000 } == 200000
#guard (is {}).citTax { profit := 0, turnover := 2000000 } == 4000
#guard (is { flags := ["rate35"] }).citTax { profit := 1000000, turnover := 2000000 } == 350000
#guard (is { flags := ["rate10"] }).citTax { profit := 0, turnover := 2000000 } == 2000

end TnGlobal
