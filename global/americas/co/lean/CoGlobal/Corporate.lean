import CoGlobal.Pit

/-!
# Colombia 2025: impuesto sobre la renta de personas jurídicas (1200)

Source: Estatuto Tributario (Secretaría del Senado).
* **art. 240** (Ley 2277 de 2022 art. 10): "La tarifa general del impuesto sobre la renta aplicable a las sociedades
  … será del treinta y cinco por ciento (35%)". The surcharges for financial institutions (par. 2) and the minimum
  tax (par. 6, tasa mínima de tributación 15 %).
* **art. 408** (Ley 2010 de 2019 art. 98): payments abroad of interest, commissions, fees, royalties, rents, personal
  services, technical services and assistance: "la tarifa de retención será del veinte por ciento (20%)"; **art. 245**
  (Ley 2277 de 2022 art. 4): dividends to foreign companies and non-residents 20 % (
  `pr010.txt`; Senado consolidation updated 15 Nov 2026). The 33 % on management fees (art. 408 inc. 7), the 1 % on
  reinsurance and the reduced rates for long-term loans are not modelled.
-/

namespace CoGlobal.Corporate
open TaxKernel TaxKernel.Global AmerCommon CoGlobal

def regime : CorpRegime :=
  { name := "Impuesto sobre la renta (personas jurídicas)", sched := Schedule.flat 3500 }

def citStatute : String := "Estatuto Tributario art. 240 (35 %)"

def wht : Wht :=
  { name := "Withholding tax (non-residents)", rules := [{ kind := .interest, rateBp := 2000, statute := "ET art. 408 inc. 1 (20 %)" }, { kind := .royalty, rateBp := 2000, statute := "ET art. 408 inc. 1 (20 %)" }, { kind := .services, rateBp := 2000, statute := "ET art. 408 incs. 1-2 (20 %)" }, { kind := .dividend, rateBp := 2000, statute := "ET art. 245 (Ley 2277 de 2022 art. 4: 20 %)" }] }

/- G-gft2-CO (30 Nov 2026). Régimen simple de tributación (SIMPLE), Estatuto Tributario arts. 903-916 (Senado
consolidation). Art. 905 num. 2: a person whose gross income of the
previous year was below 100.000 UVT may be a SIMPLE taxpayer (a legal person whose shareholders are natural persons,
num. 1); registration is an option (art. 909). Art. 908 (Ley 2277 de 2022 art. 44): "La tarifa del impuesto unificado
bajo el régimen simple de Tributación ... depende de los ingresos brutos anuales y de la actividad empresarial", the
consolidated rate applying to the year's gross income: numeral 2 ("Actividades comerciales al por mayor y detal;
servicios técnicos y mecánicos ..."): 1,6 % below 6.000 UVT, 2,0 % to 15.000, 3,5 % to 30.000, 4,5 % to 100.000;
numeral 1 (shops, minimarkets, hairdressers) 1,2 / 2,8 / 4,4 / 5,6 %; numeral 3 (food and drink, transport) 3,1 /
3,4 / 4,0 / 4,5 %; professional services (numeral revived by Sentencia C-540-23) 5,9 / 7,3 / 12 / 14,5 %.
Applied in place of the income tax when `company.flags` holds "smallBusinessElected" (the art. 909 registration), with
the activity by flag "coSimpleShop", "coSimpleFood" or "coSimpleProfessional" (else numeral 2); the previous year's
gross income is `company.priorYearRevenue` (else this year's turnover). UVT 49.799 (2025, CoTax.uvt) and 52.374
(2026, DIAN Resolución 000238 de 2025 art. 1, as `CompanyWealth`). The consolidated rate includes the municipal
industry and commerce tax (ICA), which the general regime here does not charge; the numeral 6 recycling rates, the
8 % consumption tax of par. 1, the pension credit (art. 903 par. 4) and the excluded activities (art. 906) are not
applied. -/
def simpleUvt (y : Nat) : Int := if y == 2026 then 52374 else CoTax.uvt

def simpleRates (co : Company) : List Int :=
  if co.flags.contains "coSimpleShop" then [120, 280, 440, 560]
  else if co.flags.contains "coSimpleFood" then [310, 340, 400, 450]
  else if co.flags.contains "coSimpleProfessional" then [590, 730, 1200, 1450]
  else [160, 200, 350, 450]

def simpleRate (g : CanonGlobal) : Int :=
  let u := simpleUvt g.year
  let t := g.company.turnover
  let r := simpleRates g.company
  if t < 6000 * u then r.getD 0 0 else if t < 15000 * u then r.getD 1 0
  else if t < 30000 * u then r.getD 2 0 else r.getD 3 0

def simpleApplies (g : CanonGlobal) : Bool :=
  let u := simpleUvt g.year
  g.company.flags.contains "smallBusinessElected" && decide (0 < g.company.turnover)
    && decide (g.company.turnover < 100000 * u)
    && decide (intField (g.raw.getObjValD "company") "priorYearRevenue" g.company.turnover < 100000 * u)

def simpleCharge (g : CanonGlobal) : Charge :=
  charge .cit "Impuesto unificado bajo el régimen simple de tributación (SIMPLE)" g.company.turnover id
    (fun x => divR .down (simpleRate g * pos x) BP)
    (statute := "Estatuto Tributario arts. 905, 908 (Ley 2277 de 2022 art. 44), 909: SIMPLE consolidated rate on gross income (elected)")

#guard simpleRates {} == [160, 200, 350, 450] && simpleUvt 2026 == 52374 && simpleUvt 2025 == 49799

def citF : Family :=
  { name := "1200 Impuesto sobre la renta (personas jurídicas)", covers := [.cit, .incomeOther],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      (if simpleApplies g then [simpleCharge g] else [regime.citCharge g.company citStatute])
      ++ wht.charges g.company }

def families : List Family := [citF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.entity == .company) "losses brought forward, interest limitation and participation exemptions not modelled: taxable profit = profit + add-backs − exempt income"
  ++ when (g.entity == .company && simpleApplies g) "SIMPLE (ET arts. 903-916, elected by flag smallBusinessElected): the consolidated rate includes the municipal ICA; activity numeral by flag (coSimpleShop, coSimpleFood, coSimpleProfessional, else numeral 2); recycling rates, the 8 % consumption tax, the pension credit and the art. 906 exclusions not applied"
  ++ when (g.entity == .company) "tasa mínima de tributación (art. 240 par. 6) and sector surcharges not modelled; payments abroad: 33 % on management fees (art. 408), 1 % reinsurance, reduced long-term-loan rates not modelled"

#guard regime.citTax { profit := 1000000 } == 350000
#guard wht.amount { kind := .interest, amount := 1000000 } == 200000
#guard wht.amount { kind := .royalty, amount := 1000000 } == 200000
#guard wht.amount { kind := .services, amount := 1000000 } == 200000
#guard wht.amount { kind := .dividend, amount := 1000000 } == 200000

end CoGlobal.Corporate
