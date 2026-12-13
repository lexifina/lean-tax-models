import PtGlobal.Y2026.Pit.Household
import PtGlobal.Y2026.Pit.Withholding
import PtGlobal.HomeLoan
import PtGlobal.ActivePension
import PtGlobal.ParallelEmployment
import TaxKernel.Keys
import TaxKernel.KeyRead

-- Copied from the vendored 1.x `PTTax/Country.lean` by y2026/tools/pit_copy.py (namespace PTTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-! # The contract: canonical household in, one output line out -/

namespace PTTax26
open TaxKernel Lean

def housingRentRateBp (c : HouseholdLine) : Int :=
  let lease := c.raw.getObjValD TaxKernel.K.«pt_rentalLease».name
  let exclusiveHousing := (lease.getObjValAs? Bool "exclusiveHousing").toOption.getD true
  let mainland := (lease.getObjValAs? Bool "mainland").toOption.getD true
  let months := (lease.getObjValAs? Int "months").toOption.getD 12
  let combined := (lease.getObjValAs? Int "combinedAnnualRentCents").toOption.getD (eur (max 0 c.rentalIncome))
  let monthlyLimit := 5 * eur 920 / 2  -- DL 97/2026 art. 2(2)(a): “2,5 vezes”; DL 139/2025 art. 3: “€ 920,00”.
  if c.year == 2026 && exclusiveHousing && mainland &&
      decide (0 < months ∧ months ≤ 12 ∧ 0 < combined ∧ eur c.rentalIncome ≤ combined ∧
        combined ≤ monthlyLimit * months) then
    min rateRentHousing 1000  -- EBF art. 45-C(1): “é de 10 %, salvo quando seja aplicável uma taxa mais favorável”.
  else rateRentHousing

def toPersons (c : HouseholdLine) : List Person :=
  let n := c.adults.length
  let rawAdults := TaxKernel.K.«adults».arr c.raw
  let rentRateBp := housingRentRateBp c
  let share (x : Int) (i : Nat) : Int := if n = 2 then (if i = 0 then half1 x else half2 x) else x
  c.adults.zipIdx.map fun (a, i) =>
    let rawAdult := rawAdults[i]?.getD Json.null
    let cashWages := (c.int? (if i = 0 then "pt_wagesCents1" else "pt_wagesCents2")).getD (eur a.wages)
    let shareDiscount := eur (pos (TaxKernel.K.«pt_taxableShareDiscount».int rawAdult))
    let dated := c.year == 2025 || c.year == 2026
    let pensionAssessment := if dated then PtGlobal.ActivePension.assess rawAdult cashWages else none
    let valuedCar := if dated then PtGlobal.VehicleUse.incomeCents? rawAdult else none
    let taxableCar := valuedCar.getD (eur (pos (TaxKernel.K.«pt_taxableCarBenefit».int rawAdult)))
    let wages := cashWages + shareDiscount + taxableCar
    let nonresident := dated && PtGlobal.NonresidentIncome.isNonresident rawAdult
    let wageSource := PtGlobal.NonresidentIncome.domestic rawAdult "pt_wageSourceCountry"
    let pensionSource := PtGlobal.NonresidentIncome.domestic rawAdult "pt_pensionSourceCountry"
    let monthly := if nonresident && wageSource then PtGlobal.NonresidentIncome.monthlyWageTax c.year c.raw rawAdult wages else none
    let finalWageTax := if nonresident then some (if wageSource then monthly.getD (PtGlobal.NonresidentIncome.quarter wages) else 0) else none
    { wages, shareDiscount, finalWageTax, monthlyWageApplied := monthly.isSome,
      finalServiceTax := if nonresident then (PtGlobal.NonresidentIncome.serviceTax c.year c.raw rawAdult).getD 0 else 0,
      finalPensionGross := if nonresident && pensionSource then eur (pos a.pension) else 0,
      pensionEmployeeDue := (pensionAssessment.map (·.worker)).orElse fun _ =>
        valuedCar.map fun _ => ssEmployee (cashWages + PtGlobal.ActivePension.carCents rawAdult),
      parallelServicesDue := PtGlobal.ParallelEmployment.serviceDue? rawAdult c.year cashWages (eur a.selfEmployment) independentBasePct tsuIndependent,
      exemptIndependent := dated && PtGlobal.ActivePension.independentExempt rawAdult, selfEmp := eur a.selfEmployment, pension := if nonresident then 0 else eur a.pension, age := a.age,
      otherServiceReceipts := eur (TaxKernel.K.«pt_otherServiceReceipts».int rawAdult),
      accountingProfit := eur (TaxKernel.K.«pt_accountingProfit».int rawAdult),
      accountingAssessmentPriorProfit := ((rawAdult.getObjVal? TaxKernel.K.«pt_accountingAssessmentPriorProfit».name).bind Json.getInt?).toOption.map eur,
      independentFullYearDue := TaxKernel.K.«pt_independentFullYearDue».bool rawAdult,
      jovemYear := (c.int? (if i = 0 then "pt_jovemYear1" else "pt_jovemYear2")).getD 0,
      interest := share (eur c.interest) i, dividends := share (eur c.dividends) i,
      -- 2 Dec 2026: EBF art. 43.º-C n.º 1 (Lei n.º 21/2023, Lei n.º 82/2023): gains from option plans granted by a
      -- startup or other qualifying entity «são apenas tributados ... ao abrigo do presente regime e considerados em
      -- 50 % do seu valor»; CIRS art. 72.º n.º 1 alínea f) puts them at the autonomous rate. `ptStartupOptionGains`
      -- is the part of `capitalGains` under that regime (conditions of n.os 1, 2, 4 and 9 taken as met): half of it
      -- is left out.
      gains := share (eur (c.capitalGains - min (pos c.capitalGains) (pos ((c.int? "ptStartupOptionGains").getD 0)) / 2)) i,
      rent := share (eur c.rentalIncome) i, rentRateBp }

/-- The cheapest of the household's legal choices (units × englobamento options), first one on ties. -/
def bestOf (l : List HouseCalc) : HouseCalc :=
  let known := l.filter (·.complete)
  -- An uncomputed regular tax cannot establish the cheapest election. Preserve
  -- the first requested assessment/election and its known autonomous charges.
  if known.isEmpty then l.headD default else
    known.foldl (fun b h => if h.irs < b.irs then h else b) (known.headD default)

def units (c : HouseholdLine) (args : List String) : List String :=
  let forced := (c.str? "pt_unit").orElse fun _ =>
    if args.contains "--joint" then some "joint" else if args.contains "--separate" then some "separate" else none
  if c.isCouple && c.married then (match forced with | some u => [u] | none => ["joint", "separate"])
  else if c.isCouple then ["unmarried"] else ["single"]

def englobFrom (args : List String) (c : HouseholdLine) : List Englob :=
  if args.contains "--no-englobamento" then [{}] else
    let capital := TaxKernel.K.«pt_englobCapital».bool c.raw  -- CIRS art. 71.º n.º 9: “por opção dos respetivos titulares”.
    let gains := TaxKernel.K.«pt_englobGains».bool c.raw  -- CIRS art. 72.º n.º 13: “podem ser englobados por opção”.
    let rent := TaxKernel.K.«pt_englobRent».bool c.raw  -- CIRS art. 72.º n.º 13: “podem ser englobados por opção dos respetivos titulares”.
    let explicitElections := c.year == 2025 || c.year == 2026
    englobOptions.filter fun election => election.capital == capital &&
      (!explicitElections || (election.gains == gains && election.rent == rent))

/-! (30 Nov 2026): DLR n.º 2/99/A (Açores) art. 4.º n.º 3 "Relativamente ao rendimento das categorias referidas
nos artigos 4.º e 5.º do CIRS, aplica-se o disposto no artigo 6.º"; art. 6.º n.º 1 "podem deduzir à colecta, até ao limite
da mesma, os lucros comerciais, industriais e agrícolas reinvestidos na importância correspondente a: a) 20 % ... São
Miguel e Terceira, que terão ainda uma majoração de 25 % nos ... concelhos de Nordeste, Povoação e Praia da Vitória; b) 30%
... São Jorge, Faial e Pico; c) 40% ... Santa Maria, Graciosa, Flores e Corvo"; n.º 4 the sectors are set each year in the
regional budget (input `sectorListed`; the 2026 budget's list is not held). Input (household): `ptAzoresReinvestment`
{`amount` (€), `island`, `municipality`, `sectorListed`}; for a resident with categoria B income (`selfEmployment`). -/
def azoresReinvestPct (island municipality : String) : Int :=
  let i := island.toLower; let m := municipality.toLower
  if ["são miguel", "sao miguel", "saomiguel", "terceira"].contains i then
    (if ["nordeste", "povoação", "povoacao", "praia da vitória", "praia da vitoria"].contains m then 2500 else 2000)
  else if ["são jorge", "sao jorge", "saojorge", "faial", "pico"].contains i then 3000
  else if ["santa maria", "santamaria", "graciosa", "flores", "corvo"].contains i then 4000
  else 0

def azoresReinvestDeduction (c : HouseholdLine) (y : YP) (decls : List DeclCalc) : Int :=
  if y.year != 2026 || regionKey (c.str? "region") != "azores" || !c.adults.any (·.selfEmployment > 0) then 0 else
  match c.raw.getObjVal? TaxKernel.K.«ptAzoresReinvestment».name with
  | .ok j =>
    if !TaxKernel.K.«sectorListed».bool j then 0 else
    let pct := azoresReinvestPct ((j.getObjValAs? String "island").toOption.getD "")
      ((j.getObjValAs? String "municipality").toOption.getD "")
    let d := divR .down (eur (max 0 (TaxKernel.K.«amount».int j)) * pct) 10000
    let lim := (decls.map fun x => max 0 (x.coleta68 + x.solidarity - x.deductions)).foldl (· + ·) 0
    min d lim
  | .error _ => 0

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard azoresReinvestPct "Terceira" "Praia da Vitória" == 2500 && azoresReinvestPct "Pico" "" == 3000

/-- The unsupported line on regions (unchanged for the mainland and other years). -/
def regionNote (c : HouseholdLine) (y : YP) : String :=
  let k := regionKey (c.str? "region")
  if y.year != 2026 || k == "" then "Azores/Madeira regional rates"
  else if k == "madeira" then "Madeira 2026: DLR 3/2001/M art. 2.º table (DLR 8/2025/M) and art. 2.º-A applied; art. 4.º (30 % off the art. 71.º taxas liberatórias) not applied"
  else "Açores 2026: DLR 2/99/A art. 4.º n.º 1 (national art. 68.º and 68.º-A rates less 30 %) applied; the autonomous rates of arts. 71.º-72.º are not reduced in this model; art. 6.º reinvestment deduction only on ptAzoresReinvestment with sectorListed (art. 6.º n.º 4 list for 2026 not held)"

def out (args : List String) (c : HouseholdLine) : Out :=
  -- `--start-of-year` (Eurostat earn_net ESMS 3.4): the tax parameters in force on 1 January; for 2025 the art. 68
  -- table before Lei 55-A/2025 (the only mid-year change to a 2025 tax or contribution parameter in this model)
  let y := if args.contains "--start-of-year" && c.year = 2025 then y2025start else regionalYP (regionKey (c.str? "region")) (ypFor c.year)
  let persons := toPersons c
  let ages := c.children.map (·.age)
  -- `--taxben-despesas-gerais` (convention, round 2): TaxBEN assumes every taxpayer has enough e-fatura general
  -- expenses for the full art. 78-B n.º 1 deduction (35 % up to 250 € each; 45 % up to 335 € single parents); the
  -- statute grants it only on invoices, so the default is none unless `pt_despesasGerais` is given.
  -- `--despesas-gerais-max` (EUROMOD convention, round 14): every taxpayer (each adult of an unmarried couple too) is
  -- given the full art. 78-B deduction, as EUROMOD's tin00_pt does with no expense condition ("Other expenses (despesas
  -- gerais)": $tintcox_amt1 250 per partner / single, $tintcox_amt2 335 per lone parent; EUROMOD policy parameters
  -- J2.0+.xlsx, sheet PT, "Tax credit: household general expenses").
  let gMax := args.contains "--despesas-gerais-max"
  let despGer := eur ((c.int? "pt_despesasGerais").getD
    (if gMax then 1000000 else if args.contains "--taxben-despesas-gerais" then 2000 else 0))
  let despGer2 := if gMax then eur 1000000 else 0
  -- Existing invoice conventions establish per-spouse expenses. An explicit
  -- aggregate overrides the convention default and supplies no attribution.
  let separateInvoiceConvention := (gMax || args.contains "--taxben-despesas-gerais") &&
    (c.int? "pt_despesasGerais").isNone
  let availableUnits := units c args
  let homeLoanInterest := if (c.year == 2025 || c.year == 2026) && (persons.length == 1 || availableUnits == ["joint"] || availableUnits == ["unmarried"]) then
    eur (PtGlobal.HomeLoan.eligibleInterest c.raw) else 0
  let unmarriedInterest := PtGlobal.HomeLoan.unmarriedPayments c.raw homeLoanInterest
  let cands := availableUnits.flatMap fun u => (englobFrom args c).map fun e =>
    houseCalc persons ages despGer u e (args.contains "--bandsum") y despGer2 separateInvoiceConvention homeLoanInterest unmarriedInterest
  let h0 := bestOf cands
  -- DLR 2/99/A art. 4.º n.º 3, art. 6.º n.º 1 (Açores, reinvested profits of categoria B)
  let azD := azoresReinvestDeduction c y h0.decls
  let h := if azD == 0 then h0 else { h0 with irs := h0.irs - azD }
  let bestOfUnit (u : String) : Option HouseCalc :=
    let l := cands.filter (·.unit == u); if l.isEmpty then none else some (bestOf l)
  let mono := persons.length == 1 && !ages.isEmpty
  let income := eur c.gross + (persons.map (·.wages)).foldl (· + ·) 0 - eur ((c.adults.map (·.wages)).foldl (· + ·) 0)
  -- DL 176/2003 art. 14: the reference income is the household's income of the year before (abonoReferenceIncome,
  -- euros); without it this year's income stands in for it.
  let abonoIncome := match (c.raw.getObjValAs? Int "abonoReferenceIncome").toOption with
    | some v => eur v
    | none => income
  -- DL 70/2010 art. 8.º n.º 2: "Sempre que os rendimentos referidos no número anterior sejam inferiores a 5 % do valor
  -- dos créditos depositados em contas bancárias e de outros valores mobiliários ... em 31 de Dezembro do ano
  -- relevante, considera-se como rendimento o montante resultante da aplicação daquela percentagem"; art. 2.º n.º 4:
  -- no entitlement where the movable wealth of the household is "superior a 240 vezes o valor do indexante dos
  -- apoios sociais". Input: `financialAssetsValue` (euros, deposits and securities of the household at 31 December);
  -- absent = not stated, nothing imputed. The imputation is made on this year's income standing in for the reference
  -- income; a stated abonoReferenceIncome is taken as already holding it.
  let fav : Option Int := (c.raw.getObjValAs? Int "financialAssetsValue").toOption
  let capInc := eur (c.interest + c.dividends)
  let abonoIncome := match fav, (c.raw.getObjValAs? Int "abonoReferenceIncome").toOption with
    | some v, none => abonoIncome + max 0 (5 * v - capInc)
    | _, _ => abonoIncome
  let wealthBar := match fav with
    | some v => decide (eur v > 240 * y.ias)
    | none => false
  let (ab, esc) := if y.abono && !wealthBar then abono abonoIncome ages mono (args.contains "--abono-annual") y else (0, 0)
  let d0 := h.decls.headD default
  let sumD (f : DeclCalc → Int) := (h.decls.map f).foldl (· + ·) 0
  let serviceKnown := !PtGlobal.NonresidentIncome.serviceIncomplete c
  let detail : List (String × Json) :=
    [Out.dStr "unit" h.unit,
     Out.dBool "englobCapital" h.englob.capital, Out.dBool "englobGains" h.englob.gains,
     Out.dBool "englobRent" h.englob.rent,
     Out.d "rendimentoColetavel_cents" (sumD (·.coletavel)),
     Out.d "minimoExistenciaAbate_cents" (sumD (·.meAbate)),
     Out.d "coletaArt68_cents" (sumD (·.coleta68)),
     Out.d "deducoesColeta_cents" (sumD (·.deductions)),
     Out.d "autonomousTax_cents" (sumD (·.autonomous)),
     Out.d "irsJovemExempt_cents" ((h.ps.map (·.exempt)).foldl (· + ·) 0),
     Out.d "dependentsDeduction_cents" (dependentsDeduction ages y),
     Out.d "taxYear" (y.year : Int), Out.dBool "abonoModelled" y.abono,
     Out.d "abonoEscalao" esc,
     Out.d "firstDeclColetavel_cents" d0.coletavel]
    ++ (if azD == 0 then [] else [Out.d "azoresReinvestmentDeduction_cents" azD])
    -- withholding mode (2026, mainland): an adult who states `ptMonthlyPay` (monthly remuneration, euros) or
    -- `ptMonthlyPayCents` gets the month's withholding of Circular 1/2026 (Despacho 233-A/2026), Tabela I, II or III
    -- by the household (married; single holder = the other adult states no wages; dependants = the children)
    ++ (if y.year != 2026 then [] else
        let rawAdults := (TaxKernel.K.«adults».arr c.raw).toList
        (rawAdults.zipIdx.filterMap fun (a, i) =>
          let r := if TaxKernel.K.«ptMonthlyPayCents».int a > 0 then TaxKernel.K.«ptMonthlyPayCents».int a else 100 * TaxKernel.K.«ptMonthlyPay».int a
          if r ≤ 0 then none else
          let other := (rawAdults.zipIdx.filter fun (_, k) => k != i).map (·.1)
          let singleHolder := other.all fun o => TaxKernel.K.«wages».int o ≤ 0 && TaxKernel.K.«ptMonthlyPay».int o ≤ 0 && TaxKernel.K.«ptMonthlyPayCents».int o ≤ 0 && TaxKernel.K.«pension».int o ≤ 0
          some (Out.d s!"monthlyWithholdingAdult{i + 1}_cents" (wh26 r c.married singleHolder (ages.length : Int)))))
    ++ (if persons.any (·.finalWageTax.isSome) then
        [Out.d "nonresidentWageWithholding_cents" ((persons.map fun person => person.finalWageTax.getD 0).sum),
         Out.d (if serviceKnown then "nonresidentServiceWithholding_cents" else "knownNonresidentServiceWithholding_cents") ((persons.map (·.finalServiceTax)).sum),
         Out.d "nonresidentPensionWithholding_cents" ((persons.map fun person => PtGlobal.NonresidentIncome.pensionTax person.finalPensionGross y.dedEsp).sum),
         ("ptMonthlyWageThresholdApplied", toJson (persons.map (·.monthlyWageApplied)))] else [])
    ++ (if y.year == 2025 || y.year == 2026 then PtGlobal.ActivePension.details c else [])
    ++ (if homeLoanInterest > 0 then [Out.d "homeLoanInterestDeduction_cents" (sumD (·.homeLoanInterestDeduction))] else [])
    ++ (if homeLoanInterest > 0 && availableUnits == ["unmarried"] then [Out.dBool "homeLoanInterestAllocationValid" (!unmarriedInterest.isEmpty)] else [])
    ++ (if h.complete && serviceKnown then [] else [Out.dBool "irsModelled" false])
    ++ (match bestOfUnit "joint", bestOfUnit "separate" with
        | some j, some s =>
          (if j.complete && serviceKnown then [Out.d "irsJoint_cents" j.irs] else [Out.dBool "irsJointModelled" false])
          ++ (if s.complete && serviceKnown then [Out.d "irsSeparate_cents" s.irs] else [Out.dBool "irsSeparateModelled" false])
        | _, _ => [])
  Out.make c "PT" "EUR" (h.irs - h.solidarity) (surtaxes := [("taxaAdicionalSolidariedade", h.solidarity)])
    (employeeSocial := h.ss) (benefits := ab) (detail := detail)
    (unsupported := ["deduções à coleta that need invoices (saúde, educação, habitação, lares, IVA) and despesas "
      ++ "gerais unless pt_despesasGerais is given", "PPR and other EBF benefits (pensionContributions, charitable)",
      "municipal IRS participation (RFALEI art. 26: 0-5 % returned by the município)",
      regionNote c y, "categoria B other than art. 151 professional services; organised accounts",
      "abono: garantia para a infância complement, bonificação por deficiência"]
      ++ PtGlobal.NonresidentIncome.residenceNotes c
      ++ PtGlobal.NonresidentIncome.serviceNotes c
      ++ (if !h.complete then ["regular IRS uncomputed: aggregate general expenses do not establish per-holder deductions for this assessment; autonomous taxes and social contributions remain computed"] else [])
      ++ (if cands.any (fun v => !v.complete) && h.complete then ["separate-assessment comparison uncomputed for aggregate household invoice totals; the reported joint assessment is computed"] else [])
      ++ (if yearSupported c.year then [] else [s!"tax year {c.year} not implemented: 2025 rules applied"])
      -- Y2026 (builder 2)
      ++ (if c.year = 2026 then ["rendimentos 2026: art. 68.º rates and limits of DL 212/2026 / OE 2026; IAS, dedução específica, mínimo de existência, dependants, abono and IRS Jovem amounts are the 2025 values (2026 not read)"] else [])
      ++ (if y.abono then [] else ["abono de família amounts for this year not modelled (benefits 0)"])
      ++ (if c.year = 2023 then ["2023 extraordinary family and child support (DL 21-A/2023 arts. 2-3) not modelled"] else [])
      ++ (if c.year = 2022 then ["2022 abono: within-year changes of household entitlement or age band and separate extraordinary supports not modelled"] else [])
      ++ (if y.jovem || persons.all (·.jovemYear == 0) then [] else ["IRS Jovem before 2025 not modelled"]))

def country : Country :=
  { code := "PT", name := "Portugal (mainland)", currency := "EUR", year := "2022-2025",
    compute := out [], computeWith := out }

end PTTax26
