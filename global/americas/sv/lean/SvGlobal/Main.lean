import SvGlobal.Model
import SvGlobal.CxxConcepts
import SvGlobal.Y2026.Model
import SvGlobal.HouseholdConcepts
import SvGlobal.MF
import SvGlobal.CxeConcepts
-- statutory corrections (cover/MF): SvGlobal.MF.dated wraps SvGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (SvGlobal.HouseholdConcepts.dated (SvGlobal.CxxConcepts.wrap SvGlobal.MF.dated)); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

private def tobaccoScopeNotices (scenario : TaxKernel.Global.CanonGlobal) : List String :=
  let nonzeroTobacco := scenario.consumption.filter (fun spend => spend.amount != 0 || spend.quantity != 0)
  (if nonzeroTobacco.any (·.good == .cigarettes) then
    ["Cigarette excise uses the basket price rather than the declared suggested retail price."] else []) ++
  (if nonzeroTobacco.any (·.good == .tobaccoOther) then
    ["The model does not calculate excise on tobacco products outside the cigarette category."] else [])

private def beverageScopeNotices (scenario : TaxKernel.Global.CanonGlobal) : List String :=
  let drinks := scenario.consumption.filter (fun spend => spend.amount != 0 || spend.quantity != 0)
  let nonAlcoholic := drinks.any (·.good == .nonAlcoholic)
  let spirits := drinks.any (·.good == .spirits)
  (if nonAlcoholic || spirits || drinks.any (fun spend => spend.good == .beer || spend.good == .wine) then
    ["Beverage excise uses basket prices instead of declared suggested retail prices."] else []) ++
  (if nonAlcoholic then
    ["Nonalcoholic beverage excise uses the carbonated-drink category for all nonalcoholic basket lines."] else []) ++
  (if spirits then
    ["Spirits excise uses one specific rate rather than choosing a rate by product and strength band."] else [])

private def clarifyFuelScope (notice : String) : String :=
  if notice == "Contribución de Conservación Vial (FOVIAL): 2026 not modelled (grade C)" then
    "FOVIAL uses a calculation carried forward without verification for 2026. The model does not include COTRANS or the separate fuel excise under D.L. 225/2009."
  else notice

private def householdIncomeScopeNotices (scenario : TaxKernel.Global.CanonGlobal) : List String :=
  if scenario.entity != .company && scenario.incomes.any (fun income =>
      income.amount != 0 && income.kind != .interest && income.kind != .dividend && income.kind != .rent) then
    ["The household calculation does not use wages, self-employment, pensions, royalties, services or unclassified amounts supplied in incomes[]."]
  else []

private def companyWithholdingScopeNotices (scenario : TaxKernel.Global.CanonGlobal) : List String :=
  if scenario.entity == .company && scenario.company.paymentsAbroad.any (fun payment =>
      payment.amount > 0 && (payment.kind == .interest || payment.kind == .royalty || payment.kind == .services)) then
    ["The withholding calculation does not distinguish qualifying foreign financing, international transport, insurance or audiovisual payments, or recipients subject to special jurisdiction rules."]
  else []

private def shortDisposalScopeNotices (scenario : TaxKernel.Global.CanonGlobal) : List String :=
  if scenario.entity != .company && scenario.disposals.any (fun disposal =>
      !SvGlobal.Capital.other3 disposal && !SvGlobal.Capital.isSec disposal && decide (disposal.heldMonths ≤ 12)) then
    ["Ordinary income tax does not assess short-held non-security disposals in this model. A missing charge does not establish an exemption."]
  else []

private def with2026ScopeNotices (dated : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { dated with years := dated.years.map fun model =>
      if (toString model.year) == "2026" then
        { model with unsupported := fun args scenario =>
            (model.unsupported args scenario).map clarifyFuelScope ++
              (if scenario.entity == .company && scenario.company.interestExpense != 0 then
                ["Reported company interest expense is not used to calculate a deduction; taxable profit uses reported profit and tax adjustments."]
              else []) ++
              (if scenario.vehicles.any (·.newReg) then
                ["Vehicle registration coverage is limited to domestic new cars and motorcycles; car drivetrain, import value and duties, and previously exempt registrations are not assessed."]
              else []) ++ SvGlobal.Consumption.svMatInputNotes scenario ++
              tobaccoScopeNotices scenario ++ beverageScopeNotices scenario ++
              householdIncomeScopeNotices scenario ++ companyWithholdingScopeNotices scenario ++
              shortDisposalScopeNotices scenario ++ SvGlobal.Social.trainingScopeNotices scenario ++
              SvGlobal.Capital.unassessedCapitalInputs scenario ++ SvGlobal.Capital.mainHomeScopeNotes scenario ++
              SvGlobal.Corporate.lossForwardScopeNotes scenario }
      else model }

private def withMunicipalPropertyScope (model : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { model with
    absent := model.absent.filter (·.oecd != .propertyRecurrent)
    unsupported := fun args scenario => model.unsupported args scenario ++
      ["Municipal recurrent taxes on immovable property are outside this model. A missing charge does not mean no local tax is due."] }

private def withPitScopeYear (model : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { model with pit := fun args household =>
      model.pit args { household with year := (some model.year).getD household.year } }

private def withCompanyVatScope (model : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { model with unsupported := fun args scenario => model.unsupported args scenario ++
      (if scenario.entity != .company then []
      else if let some issue := SvGlobal.Consumption.businessVatInputIssue scenario then [issue]
      else if scenario.company.sales.isEmpty &&
          scenario.company.inputs.any (·.net != 0) then
        ["Business VAT is not calculated when no sales are supplied. Listed purchases alone do not establish zero VAT payable or an eligible credit to carry forward."]
      else if !scenario.company.sales.isEmpty then
        let (sales, inputs) := SvGlobal.Consumption.vatCompany scenario
        if (SvGlobal.Consumption.vatPeriodBalance sales inputs).isNone then
          ["Business VAT is not calculated: the supplied sales imply an invalid input-credit proportion. Provide eligible turnover and handle invoice adjustments separately."]
        else []
      else []) }

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain SvGlobal.model args
def main (args : List String) : IO UInt32 :=
  let dated := with2026ScopeNotices (SvGlobal.HouseholdConcepts.dated
    (SvGlobal.CxxConcepts.wrap (SvGlobal.CxeConcepts.wrapD SvGlobal.MF.dated)))
  let withScope := withCompanyVatScope ∘ withPitScopeYear ∘ withMunicipalPropertyScope
  TaxKernel.Global.datedMain legacyMain
    { dated with base := withScope dated.base, years := dated.years.map withScope } args
