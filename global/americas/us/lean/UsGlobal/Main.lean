import UsGlobal.Residence
import UsGlobal.SharedWiring
import UsGlobal.IncomeComponents
import UsGlobal.Model
import UsGlobal.CxxConcepts
import UsGlobal.Y2026.Model
import UsGlobal.HouseholdConcepts
import UsGlobal.CxeConcepts
import UsGlobal.MF
import UsGlobal.ExciseConcepts
import UsGlobal.AssetTreatmentConcepts
import UsGlobal.OwnerLoans
-- statutory corrections (cover/MF): UsGlobal.MF.dated wraps UsGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (UsGlobal.HouseholdConcepts.dated (UsGlobal.CxxConcepts.wrap (UsGlobal.CxeConcepts.wrapD UsGlobal.MF.dated))); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- residence (G-gfr2-US, 2026-11-30): UsGlobal.Residence.dated is the outermost layer (nonresident alien, 26 U.S.C. 871)
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain UsGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (UsGlobal.OwnerLoans.wrapDated UsGlobal.OwnerLoans.params UsGlobal.OwnerLoans.params26 (UsGlobal.Residence.dated (UsGlobal.AssetTreatmentConcepts.dated (UsGlobal.ExciseConcepts.dated (UsGlobal.SharedWiring.dated (UsGlobal.IncomeComponents.dated (UsGlobal.HouseholdConcepts.dated (UsGlobal.CxxConcepts.wrap (UsGlobal.CxeConcepts.wrapD UsGlobal.MF.dated))))))))) args

section L057D16
open TaxKernel TaxKernel.Global

/-- L057 (reviewer D16 2026-12-12): household lines of 2025 and 2026 resident in the eight states whose resident income tax
`StateCredits` / `Usb9gTaxes` read, at two wage levels. -/
private def d16Probe : List CanonGlobal :=
  ([2025, 2026].flatMap fun y => ["VA", "MD", "ND", "OR", "DE", "IA", "IL", "MT"].flatMap fun st => [40000, 250000].map fun w =>
    s!"\{\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":{y},\"id\":\"p\",\"household\":\{\"id\":\"h\",\"usState\":\"{st}\",\"adults\":[\{\"age\":40,\"wages\":{w}}],\"children\":[\{\"age\":6}]}}")
  |>.filterMap fun l =>
    match (Lean.Json.parse l).bind parseGlobal with
    | .ok g => some g
    | .error _ => none

/-- the former text tests, kept for the `#guard`s only (one per state, as the picking rules wrote them) -/
private def d16Text (st : UsGlobal.UsState) (c : Charge) : Bool :=
  match st with
  | .VA => c.tax == "Virginia income tax"
  | .MD => c.tax == "Maryland income tax"
  | .ND => c.tax == "North Dakota income tax"
  | .OR => c.tax == "Oregon income tax"
  | .DE => c.tax == "Delaware resident single regular income tax" || c.tax == "Delaware income tax"
  | .IA => c.tax == "Iowa resident single regular income tax" || c.tax == "Iowa income tax"
  | .IL => c.tax == "Illinois income tax"
  | .MT => c.tax == "Montana income tax"
  | _ => false

private def d16States : List UsGlobal.UsState := [.VA, .MD, .ND, .OR, .DE, .IA, .IL, .MT]

private def d16Models : List GlobalModel :=
  let inner := UsGlobal.MF.dated
  let full := UsGlobal.OwnerLoans.wrapDated UsGlobal.OwnerLoans.params UsGlobal.OwnerLoans.params26 (UsGlobal.Residence.dated (UsGlobal.AssetTreatmentConcepts.dated (UsGlobal.ExciseConcepts.dated (UsGlobal.SharedWiring.dated (UsGlobal.IncomeComponents.dated (UsGlobal.HouseholdConcepts.dated (UsGlobal.CxxConcepts.wrap (UsGlobal.CxeConcepts.wrapD UsGlobal.MF.dated))))))))
  [UsGlobal.model, UsGlobal.Y2026.model, inner.base] ++ inner.years ++ [full.base] ++ full.years

-- provenance: property (L057 reviewer D16: on d16Probe the typed state-PIT ids select the same charges as the former text tests, for each of the eight states, on every PIT (pitCharges) and family charge of the base, 2026, MF and full models, and each state's id occurs)
#guard d16Probe.length == 32 && d16Models.all fun m => d16Probe.all fun g =>
  (m.pitCharges (m.pit [] (m.route g)) ++ m.families.flatMap fun f => f.run [] g []).all fun c =>
    d16States.all fun st => c.isId (UsGlobal.ChargeIds.statePit st) == d16Text st c
#guard d16States.all fun st => d16Probe.any fun g => d16Models.any fun m =>
  (m.families.flatMap fun f => f.run [] g []).any (·.isId (UsGlobal.ChargeIds.statePit st))

/-- L057 (reviewer D16): household lines of 2025 and 2026 resident in California and New York (and a Nevada resident with
California-source wages), for the typed CA / NY PIT ids `States.interstatePit26`, `SharedWiring.isStatePitCharge` and
`LocalTaxes.yonkersCharges` read. -/
private def d16Probe2 : List CanonGlobal :=
  ([2025, 2026].flatMap fun y => ["\"usState\":\"CA\"", "\"usState\":\"NY\"", "\"usState\":\"NY\",\"city\":\"Yonkers\"", "\"usState\":\"NV\",\"caSourceIncome\":50000,\"caSourceWages\":50000"].flatMap fun st => [60000, 400000].map fun w =>
    s!"\{\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":{y},\"id\":\"p\",\"household\":\{\"id\":\"h\",{st},\"adults\":[\{\"age\":40,\"wages\":{w}}],\"children\":[]}}")
  |>.filterMap fun l =>
    match (Lean.Json.parse l).bind parseGlobal with
    | .ok g => some g
    | .error _ => none

private def d16ModelsAll : List GlobalModel :=
  let cxe := UsGlobal.CxeConcepts.wrapD UsGlobal.MF.dated
  d16Models ++ [cxe.base] ++ cxe.years

-- provenance: property (L057 reviewer D16: on d16Probe2 the typed CA / NY PIT ids select the same charges as the former text tests ("California personal income tax" exact and as a prefix; "New York State personal income tax") on every PIT and family charge of the base, 2026, MF, CxeConcepts and full models, and the resident ids occur)
#guard d16Probe2.length == 16 && d16ModelsAll.all fun m => d16Probe2.all fun g =>
  (m.pitCharges (m.pit [] (m.route g)) ++ m.families.flatMap fun f => f.run [] g []).all fun c =>
    c.isId (UsGlobal.ChargeIds.statePit .CA) == (c.tax == "California personal income tax") &&
    (c.isId (UsGlobal.ChargeIds.statePit .CA) || c.isId UsGlobal.ChargeIds.caPitNonresident) == c.tax.startsWith "California personal income tax" &&
    c.isId (UsGlobal.ChargeIds.statePit .NY) == (c.tax == "New York State personal income tax")
#guard [UsGlobal.UsState.CA, .NY].all fun st => d16Probe2.any fun g => d16ModelsAll.any fun m =>
  (m.families.flatMap fun f => f.run [] g []).any (·.isId (UsGlobal.ChargeIds.statePit st))

-- provenance: property (L057 reviewer D16: on every model level the typed family ids select exactly the families the former name tests did (CA franchise, LA property, federal estate), and each family occurs in the base and 2026 models)
#guard d16ModelsAll.all fun m => m.families.all fun f =>
  (f.id == some UsGlobal.FamilyIds.caFranchise) == (f.name == "1200 California corporation franchise tax") &&
  (f.id == some UsGlobal.FamilyIds.laProperty) == (f.name == "4100 property tax (Los Angeles)") &&
  (f.id == some UsGlobal.FamilyIds.federalEstate) == (f.name == "4300 federal estate and gift tax")
#guard [UsGlobal.model, UsGlobal.Y2026.model].all fun m =>
  [UsGlobal.FamilyIds.caFranchise, UsGlobal.FamilyIds.laProperty, UsGlobal.FamilyIds.federalEstate].all fun i => m.families.any (·.id == some i)

/-- L057 (reviewer D16): company lines of 2025 and 2026, with and without a California region, with payments abroad. -/
private def d16CoProbe : List CanonGlobal :=
  ([2025, 2026].flatMap fun y => ["", ",\"region\":\"CA\"", ",\"region\":\"US-CA\""].flatMap fun r => [200000, 30000000].map fun pr =>
    s!"\{\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":{y},\"id\":\"c\",\"household\":\{\"id\":\"h\",\"adults\":[\{\"age\":40}],\"children\":[]},\"company\":\{\"turnover\":{pr * 10},\"profit\":{pr},\"payroll\":100000,\"employees\":3{r},\"paymentsAbroad\":[\{\"kind\":\"dividend\",\"amount\":10000},\{\"kind\":\"rent\",\"amount\":10000}]}}")
  |>.filterMap fun l =>
    match (Lean.Json.parse l).bind parseGlobal with
    | .ok g => some g
    | .error _ => none

-- provenance: property (L057 reviewer D16: on d16CoProbe, on every family charge of every model level, the federal CIT pick by corpCitId at central level selects exactly the former text pick; the California pick by corpCitId at state level selects only "California corporation franchise tax" charges and leaves out only zero-due ones (the no-rule placeholders), so every sum is the same; both occur)
#guard d16CoProbe.length == 12 && d16ModelsAll.all fun m => d16CoProbe.all fun g =>
  (m.families.flatMap fun f => f.run [] g []).all fun c =>
    (c.oecd == .cit && c.isId AmerCommon.corpCitId && c.level == .central) == (c.oecd == .cit && c.tax == "Federal corporate income tax") &&
    (!(c.isId AmerCommon.corpCitId && c.level == .state) || c.tax == "California corporation franchise tax") &&
    (!(c.tax == "California corporation franchise tax" && !(c.isId AmerCommon.corpCitId && c.level == .state)) || c.due == 0)
#guard let cs := d16CoProbe.flatMap fun g => UsGlobal.model.families.flatMap fun f => f.run [] g []
  cs.any (fun c => c.isId AmerCommon.corpCitId && c.level == .central) && cs.any (fun c => c.isId AmerCommon.corpCitId && c.level == .state)

-- provenance: property (L057 reviewer D16: the capital-income family pick by id selects exactly the families whose name begins "1100 capital", on every model level, and one occurs in the base and 2026 models)
#guard d16ModelsAll.all fun m => m.families.all fun f =>
  (f.id == some UsGlobal.FamilyIds.capitalGains || f.id == some AmerCommon.capitalStackId) == f.name.startsWith "1100 capital"
#guard [UsGlobal.model, UsGlobal.Y2026.model].all fun m => m.families.any (·.id == some UsGlobal.FamilyIds.capitalGains)

end L057D16
