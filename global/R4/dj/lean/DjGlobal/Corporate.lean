import R4Common

/-!
# Djibouti 2025: corporate income tax (1200) and withholding (generated from `R4/specs/dj.json`)

LF2025 (Loi150/AN/24) and the historic CGI2008 are held. LF2015 art.26 gave the historical general VAT rate; the 2022 rewrite and 2024 reference leave current CGI187 unresolved. The intervening amendment chain is not completely consolidated.

Historical CGI2008 art.56: «est fixé à 25 % du bénéfice net imposable»; art.59: «le chiffre d’affaire hors TVA de l’exercice précédent»; art.60: «Le taux d’imposition applicable est fixé à 1 %», «le montant de l’impôt ne peut être inférieur à 120.000 FD»; art.61: «s’il est supérieur au montant de l’impôt sur les bénéfices ou dans l’hypothèse d’un résultat déficitaire»; art.62(2): «dont la contribution des patentes est inférieure à 120.000 FD est égal au montant dù en matière de la contribution des patentes». LF2024 art.6: «Est imposable le chiffre d’affaires issus des ventes et des prestations à l’exportation». The 2025/2026 figures are carried and scored unread.

CGI arts.70 and 72 concern non-domiciled recipients and services supplied or used in Djibouti. LF2024 Loi64/AN/23 art.26 replaces CGI75(2): «Le taux d’imposition applicable sur la base est fixé à 25%». LF2024 art.17: «Le taux d’imposition applicable est fixé à 5%». Both rates are carried from 2024 and scored unread for 2025 and 2026 pending consolidation. LF2025 art.7 repeals CGI90G; LFR2025 art.7 restores distributed-dividend scope. Payment timing, exemptions and foreign-interest treatment need confirmation.
-/

namespace DjGlobal
open TaxKernel TaxKernel.Global

/-- DJ country-owner generator stage: CGI art. 23.
Les revenus mobiliers perçus par l’entreprise ne sont pas compris dans le bénéfice
soumis à l’impôt sur les bénéfices professionnels. Dividends received are included
in company.profit and excluded in full; no holding-size condition is added.
Generated from R4/specs/dj.json. -/
def citR : CorpRegime :=
  { name := "Impôt sur les bénéfices professionnels (sociétés)", sched := Schedule.flat 2500, lossFull := -1, lossExcessBp := 10000, participationBp := 10000 }

def minT : R4.MinTax := { bp := 100, fixed := 0, floor := 120000, cap := -1, onAssets := false }
#guard R4.corpTax citR minT { profit := 10000999, turnover := 100000000, lossesForward := 0 } 1000 == 2500000
#guard R4.corpTax citR minT { profit := 0, turnover := 1000000000, lossesForward := 0 } 1000 == 10000000
#guard R4.corpTax citR minT { profit := 5000000, turnover := 20000000, lossesForward := 30000000 } 1000 == 200000
#guard R4.corpTax citR minT { profit := 1000000, turnover := 400000000, lossesForward := 0 } 1000 == 4000000
def whtR : Wht :=
  { name := "Impôt sur les rémunérations versées à des personnes non domiciliées et IRVM",
    rules := [{ kind := .services, rateBp := 2500, statute := "CGI art. 72, 74, 75 (25 % from LF2024 Loi64/AN/23 art.26)" },
              { kind := .royalty, rateBp := 2500, statute := "CGI art. 72, 74, 75 (25 % from LF2024 Loi64/AN/23 art.26)" },
              { kind := .dividend, rateBp := 500, statute := "CGI art. 90L (LF 2024): 5 %" },
              { kind := .interest, rateBp := 0, statute := "CGI arts.70–72 historically describe nonresident services and royalties; the overall 2025/2026 tax treatment of interest paid abroad is not established" }] }
#guard whtR.amount { kind := .services, amount := 1000000 } == 250000
#guard whtR.amount { kind := .royalty, amount := 1000000 } == 250000
#guard whtR.amount { kind := .dividend, amount := 1000000 } == 50000
#guard whtR.amount { kind := .interest, amount := 1000000 } == 0
/-- CGI75(1),90K: disregard the fraction below1000FD before applying withholding.
LF2024 Loi64/AN/23 art26 replaces the non-domiciled payment rate with25%.
The IRVM scope was repealed in LF2025 Loi150/AN/24 art7, restored in
LFR2025 Loi189/AN/25 art7 (27November2025), and retained by LF2026.
The default annual model uses the restored scope; payment dates remain an input gap. -/
def withholdingPayments (co : Company) : Company :=
  { co with paymentsAbroad := co.paymentsAbroad.map fun p =>
      if p.kind == .services || p.kind == .royalty || p.kind == .dividend then
        { p with amount := toMultiple .down 1000 (pos p.amount) }
      else p }

#guard whtR.amount { kind := .royalty, amount := toMultiple .down 1000 1000999 } == 250000
#guard whtR.amount { kind := .dividend, amount := toMultiple .down 1000 1000999 } == 50000

def corporate : Family :=
  { name := "1200 Impôt sur les bénéfices professionnels (sociétés)", covers := [.cit],
    run := fun _ g _ => if g.entity != .company then [] else [R4.citCharge citR minT g.company "CGI Loi42/AN/08 arts.23,56,57–61: historical profit and minimum-tax figures; LF2024 Loi64/AN/23 art.6 addresses export turnover; 2025/2026 figures carried unread pending consolidation" (step := 1000)] ++ whtR.charges (withholdingPayments g.company) }

def corporateNotes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["2008 profit and minimum-tax figures are carried; the 2025/2026 amendment chain is not fully consolidated", "Historical CGI59 uses previous-year turnover; the model uses current turnover and current law needs confirmation", "Services and royalty rates are carried from 2024; dividend payment dates and withholding exceptions need confirmation"] ++
  (if g.company.paymentsAbroad.any (fun p => p.kind == .interest) then ["1200: tax treatment of interest paid abroad not established"] else [])

end DjGlobal
