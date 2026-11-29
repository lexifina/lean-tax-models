import LtGlobal.Pit

/-!
# LT 2025: Pelno mokestis (1200) and withholding on payments abroad

Source: Pelno mokesčio įstatymas, e-seimas consolidated edition "nuo 2025-01-01" (TAIS.157066) as captured by copy of 2025-06-16.
* 5 str. 1 d. 1 p.: "Lietuvos vieneto, nuolatinių buveinių apmokestinamasis pelnas apmokestinamas taikant 16 procentų mokesčio tarifą, jeigu šis Įstatymas nenustato ko kita"
* 5 str. 2 d.: entities with at most 10 employees and revenue up to 300 000 eurų: "pirmojo mokestinio laikotarpio apmokestinamasis pelnas apmokestinamas taikant 0 procentų ..., kitų mokestinių laikotarpių ... 6 procentų mokesčio tarifą"


## 1200 withholding on payments abroad
Source: PwC Worldwide Tax Summaries, Lithuania, Corporate - Withholding taxes, accessed 2025-06-17 (archived copy).
* WHT on a foreign entity without PE: interest 10 %; dividends 16 % (from 1.1.2025); royalties 10 %; 0 % under domestic exemptions (participation, EU interest)


## 1200 Pelno mokestis prie šaltinio (paslaugos): services
Source: Pelno mokesčio įstatymas, e-TAR redakcija nuo 2025-01-01.
* 4 str. 4 d.: the Lithuanian-source income of a foreign entity not through a PE is listed in items 1-7 (interest; distributed profit; royalties; real estate; copyright compensation; performers and sport; supervisory board fees)
* 5 str. 2 d. 2 p.: items 3 and 5 at 10 %, items 4, 6 and 7 at 16 %
-/

namespace LtGlobal.Corporate
open TaxKernel TaxKernel.Global

/-- OWN3 2026-11-29. PMĮ 30 str. 4 d. (redakcija nuo 2025-01-01, as amended by XIV-2774): «Šioje dalyje nurodytų perkeliamų
atskaitomų mokestinių nuostolių, išskyrus mokestinius nuostolius vienetų, kurių apmokestinamasis pelnas pagal šio Įstatymo 5 straipsnio
2 dalies nuostatas apmokestinamas taikant 6 procentų mokesčio tarifą, suma negali būti didesnė kaip 70 procentų mokesčio mokėtojo
mokestinio laikotarpio pajamų, apskaičiuotų iš pajamų atėmus neapmokestinamąsias pajamas, leidžiamus atskaitymus ir ribojamų dydžių
leidžiamus atskaitymus, išskyrus ankstesnių metų mokestinių laikotarpių nuostolius.» The small-rate units (`smallCit`) keep the full
deduction. The 2026 key inherits this; its 2026 edition was not read (403). -/
def cit : CorpRegime :=
  { name := "Pelno mokestis",   sched := Schedule.flat 1600, lossFull := 0, lossExcessBp := 7000 }

/-- PMĮ 5 str. 2-3 d.: established independent small unit; related-unit exclusion is explicit. -/
def smallCit : CorpRegime := { cit with sched := Schedule.flat 600, lossFull := -1 } -- PMĮ 30 str. 4 d.: the 6 % units are outside the 70 % limit

def smallEligible (co : Company) : Bool :=
  co.turnover > 0 && co.turnover ≤ 300000 && co.employees ≤ 10 && !co.flags.contains "smallRateExcluded"

def citStatute : String := "Pelno mokesčio įstatymas (IX-675) 5 str. 1 d. 1 p. (16 %), as amended by XIV-2774 (in force 1.1.2025, for 2025 profit only: 17 % from 2026)"

/-- Pelno mokesčio įstatymas 37 str. (distributed profits 16 % from 1.1.2025; interest and royalties 10 %) -/
def p6wht : Wht :=
  { name := "withholding tax on payments abroad", rules := [
    { kind := .dividend, toCompany := none, minStakeBp := 0, rateBp := 1600, statute := "Pelno mokesčio įstatymas 37 str. (distributed profits 16 % from 1.1.2025; interest and royalties 10 %)" },   { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "Pelno mokesčio įstatymas 37 str. (distributed profits 16 % from 1.1.2025; interest and royalties 10 %)" },   { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "Pelno mokesčio įstatymas 37 str. (distributed profits 16 % from 1.1.2025; interest and royalties 10 %)" }] }

/-- Pelno mokesčio įstatymas 4 str. 4 d., 5 str. 2 d. 2 p. -/
def p8wht2 : Wht :=
  { name := "Pelno mokestis prie šaltinio (paslaugos)", rules := [
    { kind := .services, toCompany := some true, minStakeBp := 0, rateBp := 0, statute := "PMĮ 4 str. 4 d. (Lithuanian-source income of foreign entities without a PE: interest, distributed profit, royalties, real estate, copyright compensation, performers and sport, supervisory board): service fees not listed, none" }] }

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1200 Pelno mokestis", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then [(if smallEligible g.company then smallCit.citCharge g.company (citStatute ++ "; PMĮ 5 str. 2-3 d.: independent established small units 6 %, revenue ≤ EUR 300000, employees ≤ 10; first-period exemption not inferred") else cit.citCharge g.company citStatute)] else []) },
   { name := "1200 withholding on payments abroad (6)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then p6wht.charges g.company else []) },
   { name := "1200 Pelno mokestis prie šaltinio (paslaugos) (8)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then p8wht2.charges g.company else []) }]

def absent : List Absent :=
  []

def notes : List String := ["LT 1200: e-seimas edition from 2025-01-01", "LT 1200 withholding: PwC WWTS Corporate - Withholding taxes, 2025-06-17 (archived copy)", "LT 1200 withholding (services): redakcija nuo 2025-01-01"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company && g.company.interestExpense > 0 then ["interest limitation (ATAD art. 4 transposition) not modelled"] else [])
  ++ (if g.entity == .company then ["group regimes, CFC, transfer pricing and treaties out of scope"] else [])
  ++ (if g.entity == .company then ["1200 withholding: EU parent-subsidiary / interest-royalty exemptions and the higher tax-haven rates not modelled"] else [])

#guard cit.citTax { profit := 100000, turnover := 10000000 } == 16000
#guard cit.citTax { profit := 1000000, turnover := 10000000 } == 160000
#guard p6wht.amount { kind := .dividend, amount := 100000, toCompany := true, stakeBp := 0 } == 16000
#guard p6wht.amount { kind := .interest, amount := 100000, toCompany := true, stakeBp := 0 } == 10000
#guard p6wht.amount { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 0 } == 10000
#guard p8wht2.amount { kind := .services, amount := 100000, toCompany := true, stakeBp := 0 } == 0

end LtGlobal.Corporate
