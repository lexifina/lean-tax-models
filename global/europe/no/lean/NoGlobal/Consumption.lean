import NoGlobal.Sub
import NoGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# NO 2025: Merverdiavgift (5111); excises not modelled in this pass

Source: Stortingsvedtak om merverdiavgift for 2025, Lovtidend (LTI/forskrift/2024-12-13-3208, lovdata.no, `no/law/stv_mva2025.html`); merverdiavgiftsloven (lov 19. juni 2009 nr. 58, lovdata.no current text, `no/law/mval.html`); sha256 in `law/SHA256SUMS`.
* § 1: "Fra 1. januar 2025 beregnes merverdiavgift etter satsene i dette vedtaket"; § 2: "Merverdiavgift beregnes med 25 pst. av avgiftspliktig omsetning ..."
* § 3: "15 pst. av omsetning, uttak og innførsel av næringsmidler som nevnt i merverdiavgiftsloven § 5-2"; § 4: "12 pst. ... a. persontransport mv. ... c. utleie av rom i hotellvirksomhet mv. ..."; § 5: 11,11 pst. viltlevende marine ressurser
* merverdiavgiftsloven § 2-1 (1): registration when turnover "har oversteget 50.000 kroner i en periode på tolv måneder"
-/

namespace NoGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { proRataFullFromBp := 9500,  -- merverdiavgiftsloven § 8-2 (4): "er det full fradragsrett dersom den delen av en virksomhets omsetning som er unntatt fra loven, normalt ikke overstiger fem prosent av virksomhetens samlede omsetning" (OWN1, 2026-11-29)
    name := "Merverdiavgift", standard := 2500, reduced := 1500, reduced2 := 1200, threshold := 50000,
    classOf := fun gd => match gd with
      | .health | .education | .financial | .insurance | .rent => .exempt
      | .food | .nonAlcoholic => .reduced
      | .transport | .hotels => .reduced2
      -- merverdiavgiftsloven § 6-1: 'Omsetning av aviser, herunder elektroniske aviser, ... er fritatt'; § 6-4: 'Omsetning av
      -- bøker, herunder elektroniske bøker, ... er fritatt for merverdiavgift i siste omsetningsledd' (lovdata.no, 1 Dec 2026)
      | .books | .newspapers => .zero
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Stortingsvedtak om merverdiavgift for 2025 (FOR-2024-12-13-3208) §§ 2-5; merverdiavgiftsloven § 2-1 (1) (50 000 kroner), § 5-2, kap. 3 (unntak)"

/-- 2025 fix (builder 5, research reviewer I c2025/no.json entry 2): særavgifter on alcohol, cigarettes and road use, from
the Lovdata texts of the Stortingsvedtak for 2025 (no amendment listed; 'Ikrafttredelse Budsjettåret 2025'):
FOR-2024-12-13-3209 § 1 (alkohol: brennevinsbasert over 0,7 vol % 9,03 per volumprosent per liter; annen over 0,7
t.o.m. 2,7 3,64, over 2,7 t.o.m. 3,7 13,68, over 3,7 t.o.m. 4,7 23,68 per liter, over 4,7 t.o.m. 22 5,29 per
volumprosent per liter), FOR-2024-12-13-3210 § 1 (sigaretter 3,24 per stk.), FOR-2024-12-13-3215 § 1 a, b
(veibruksavgift: bensin 4,16, autodiesel 2,69 per liter). Per volumprosent per liter = per litre of pure alcohol x 100
(`onPureAlcohol`, 903 / 529); amounts rounded down to whole kroner. Beer and wine are "annen"; spirits "brennevinsbasert". -/
def alkStatute : String := "Stortingsvedtak om avgift på alkohol for 2025 (FOR-2024-12-13-3209) § 1"
def saerRules25 : List ExciseRule :=
  [{ good := .spirits, name := "Avgift på alkoholholdig drikk", perUnitNum := 903, onPureAlcohol := true, minAbvBp := 70, statute := alkStatute ++ ": brennevinsbasert over 0,7 vol %: 9,03 per volumprosent per liter" },
   { good := .beer, name := "Avgift på alkoholholdig drikk", perUnitNum := 364, perUnitDen := 100, minAbvBp := 70, maxAbvBp := 270, statute := alkStatute ++ ": annen over 0,7 t.o.m. 2,7 vol %: 3,64 per liter" },
   { good := .beer, name := "Avgift på alkoholholdig drikk", perUnitNum := 1368, perUnitDen := 100, minAbvBp := 270, maxAbvBp := 370, statute := alkStatute ++ ": annen over 2,7 t.o.m. 3,7 vol %: 13,68 per liter" },
   { good := .beer, name := "Avgift på alkoholholdig drikk", perUnitNum := 2368, perUnitDen := 100, minAbvBp := 370, maxAbvBp := 470, statute := alkStatute ++ ": annen over 3,7 t.o.m. 4,7 vol %: 23,68 per liter" },
   { good := .beer, name := "Avgift på alkoholholdig drikk", perUnitNum := 529, onPureAlcohol := true, minAbvBp := 470, maxAbvBp := 2200, statute := alkStatute ++ ": annen over 4,7 t.o.m. 22 vol %: 5,29 per volumprosent per liter" },
   { good := .wine, name := "Avgift på alkoholholdig drikk", perUnitNum := 364, perUnitDen := 100, minAbvBp := 70, maxAbvBp := 270, statute := alkStatute ++ ": annen over 0,7 t.o.m. 2,7 vol %: 3,64 per liter" },
   { good := .wine, name := "Avgift på alkoholholdig drikk", perUnitNum := 1368, perUnitDen := 100, minAbvBp := 270, maxAbvBp := 370, statute := alkStatute ++ ": annen over 2,7 t.o.m. 3,7 vol %: 13,68 per liter" },
   { good := .wine, name := "Avgift på alkoholholdig drikk", perUnitNum := 2368, perUnitDen := 100, minAbvBp := 370, maxAbvBp := 470, statute := alkStatute ++ ": annen over 3,7 t.o.m. 4,7 vol %: 23,68 per liter" },
   { good := .wine, name := "Avgift på alkoholholdig drikk", perUnitNum := 529, onPureAlcohol := true, minAbvBp := 470, maxAbvBp := 2200, statute := alkStatute ++ ": annen over 4,7 t.o.m. 22 vol %: 5,29 per volumprosent per liter" },
   { good := .cigarettes, name := "Avgift på tobakksvarer (sigaretter)", perUnitNum := 324, perUnitDen := 100, statute := "Stortingsvedtak om avgift på tobakksvarer mv. for 2025 (FOR-2024-12-13-3210) § 1: sigaretter 3,24 per stk." },
   { good := .petrol, name := "Veibruksavgift på drivstoff (bensin)", perUnitNum := 416, perUnitDen := 100, statute := "Stortingsvedtak om veibruksavgift på drivstoff for 2025 (FOR-2024-12-13-3215) § 1 a: bensin per liter kr 4,16" },
   { good := .diesel, name := "Veibruksavgift på drivstoff (autodiesel)", perUnitNum := 269, perUnitDen := 100, statute := "Stortingsvedtak om veibruksavgift på drivstoff for 2025 (FOR-2024-12-13-3215) § 1 b: autodiesel per liter kr 2,69" }]

def verifiedRoadFuelExciseDate (year : Nat) (spend : Spend) (raw : Lean.Json) : Option String := do
  let exciseDate ← (raw.getObjValAs? String "noFuelExciseDate").toOption
  if validDate exciseDate && dateYear? exciseDate == some year && spend.quantity > 0 &&
      TaxKernel.K.«sub».str raw "" == "fossilRoadFuel" then some exciseDate else none

private def carbonRules25 (january : Bool) : List ExciseRule :=
  let basis := if january then "January2025" else "særavgiftsforskriften § 3-6-2 første ledd (standardliter)"
  [{ good := .petrol, sub := NoGlobal.NoSub.«fossilRoadFuel».text, name := "CO2-avgift (bensin)", perUnitNum := 325, perUnitDen := 100,
     statute := s!"FOR-2024-12-13-3219 §1(b):ordinary fossil petrol3.25NOK/L; {basis}; https://lovdata.no/dokument/LTI/forskrift/2024-12-13-3219" },
   { good := .diesel, sub := NoGlobal.NoSub.«fossilRoadFuel».text, name := "CO2-avgift (mineralolje)", perUnitNum := 379, perUnitDen := 100,
     statute := s!"FOR-2024-12-13-3219 §1(a):ordinary fossil mineral oil3.79NOK/L; {basis}; https://lovdata.no/dokument/LTI/forskrift/2024-12-13-3219" }]

private def carbonFacts25 (spend : Spend) (facts : SpendX) (raw : Lean.Json) : Option SpendX :=
  match raw.getObjVal? TaxKernel.K.«noFuelExciseDate».name with
  | .ok _ => (verifiedRoadFuelExciseDate 2025 spend raw).map fun exciseDate => { facts with date := TaxKernel.Global.DateIn.ofString exciseDate }
  | .error _ =>
      let day := dateKey facts.date.text
      if 20250101 <= day && day < 20250201 then some facts else none

def carbonCharges25 (g : CanonGlobal) : List Charge :=
  if g.year != 2025 then [] else
    ((consumptionX g).zip (TaxKernel.K.«consumption».arr g.raw).toList).flatMap fun ((spend, facts), raw) =>
      match carbonFacts25 spend facts raw with
      | some selected =>
          ((carbonRules25 (decide (dateKey selected.date.text < 20250201))).filter (·.appliesTo g.year spend selected)).map
            (·.toCharge g.year spend selected)
      | none => []

private def mineralOilSulfurCharge (year : Nat) (rate : Int) (statute : String)
    (spend : Spend) (raw : Lean.Json) : Option Charge := do
  let facts ← (raw.getObjVal? TaxKernel.K.«noMineralOilSulfur».name).toOption
  let verified ← (facts.getObjValAs? Bool "verifiedOrdinaryLot").toOption
  let sulfurPpm ← (facts.getObjValAs? Nat "sulfurPpm").toOption
  let volume ← (raw.getObjValAs? Nat "quantity").toOption
  let exciseDate ← (raw.getObjValAs? String "noFuelExciseDate").toOption
  if spend.good != .heatingOil || !verified || sulfurPpm <= 500 || sulfurPpm > 1000000 ||
      volume == 0 || !validDate exciseDate || dateYear? exciseDate != some year then none else
    let bands := Int.ofNat ((sulfurPpm + 999) / 1000)
    some (charge .excise "Svovelavgift på mineralolje" (Int.ofNat volume) id
      (fun standardMl => divR .down (standardMl * bands * rate) 1000000)
      (event := "verifiedOrdinaryMineralOilLot") (bearer := .consumer) (statute := statute))

def mineralOilSulfurCharges (g : CanonGlobal) : List Charge :=
  let regulation := "; FOR-2001-12-11-1451 §§ 2-1 og 3-7-1 til 3-7-4"
  let lots := g.consumption.zip (TaxKernel.K.«consumption».arr g.raw).toList
  match g.year with
  | 2025 => lots.filterMap fun (spend, raw) => mineralOilSulfurCharge 2025 157
      ("FOR-2024-12-13-3223 §§ 1–2: over 0,05 pst., 15,70 øre per standardliter per påbegynt 0,1 pst." ++ regulation) spend raw
  | 2026 => lots.filterMap fun (spend, raw) => mineralOilSulfurCharge 2026 160
      ("FOR-2025-12-18-2767 §§ 1–2: over 0,05 pst., 16,00 øre per standardliter per påbegynt 0,1 pst." ++ regulation) spend raw
  | _ => []

private def taxableTobaccoMass (year : Nat) (line : Spend × SpendX) (raw : Lean.Json) : Option Int := do
  let (spend, facts) := line
  let mass ← (raw.getObjValAs? Int "massG").toOption
  if spend.good == .tobaccoOther && 0 < mass &&
      (facts.date == TaxKernel.Global.DateIn.absent || ((parseIsoDate facts.date.text).map Prod.fst == some year)) then some mass
  else none

private def tobaccoLines (g : CanonGlobal) : List ((Spend × SpendX) × Lean.Json) :=
  ((consumptionX g).zip (TaxKernel.K.«consumption».arr g.raw).toList).filter (·.1.1.good == .tobaccoOther)

private def tobaccoMassCharge (g : CanonGlobal) (classification name statute : String)
    (rate : Int) : List Charge :=
  let grams := isum ((tobaccoLines g).filterMap fun (line, raw) =>
    if line.2.sub == classification then taxableTobaccoMass g.year line raw else none)
  if grams == 0 then [] else
    [charge .excise name grams id (fun mass => divR .down (rate * mass) 100)
      (event := classification) (bearer := .consumer) (statute := statute)]

def tobaccoMassCharges (g : CanonGlobal) : List Charge :=
  let snus := tobaccoMassCharge g "noTaxableSnus" "Avgift på tobakksvarer (snus)"
  let smoking := tobaccoMassCharge g "noTaxableSmokingTobacco" "Avgift på tobakksvarer (røyketobakk)"
  let cigars := tobaccoMassCharge g "noTaxableCigar" "Avgift på tobakksvarer (sigarer)"
  let heated := tobaccoMassCharge g "noTaxableHeatedTobacco" "Avgift på tobakksvarer (tobakk til oppvarming)"
  let chewing := tobaccoMassCharge g "noTaxableChewingTobacco" "Avgift på tobakksvarer (skråtobakk)"
  match g.year with
  | 2025 => snus "FOR-2024-12-13-3210 § 1: snus 1,00 kr per gram av pakningens nettovekt" 100 ++
      smoking "FOR-2024-12-13-3210 § 1: røyketobakk 3,24 kr per gram av pakningens nettovekt" 324 ++
      cigars "FOR-2024-12-13-3210 § 1: sigarer 3,24 kr per gram av pakningens nettovekt" 324 ++
      heated "FOR-2024-12-13-3210 § 1: tobakk til oppvarming 3,24 kr per gram av pakningens nettovekt" 324 ++
      chewing "FOR-2024-12-13-3210 § 1: skråtobakk 1,32 kr per gram av pakningens nettovekt" 132
  | 2026 => snus "FOR-2025-12-18-2754 § 1: snus 1,02 kr per gram av pakningens nettovekt" 102 ++
      smoking "FOR-2025-12-18-2754 § 1: røyketobakk 3,31 kr per gram av pakningens nettovekt" 331 ++
      cigars "FOR-2025-12-18-2754 § 1: sigarer 3,31 kr per gram av pakningens nettovekt" 331 ++
      heated "FOR-2025-12-18-2754 § 1: tobakk til oppvarming 3,31 kr per gram av pakningens nettovekt" 331 ++
      chewing "FOR-2025-12-18-2754 § 1: skråtobakk 1,35 kr per gram av pakningens nettovekt" 135
  | _ => []

private def noxChargeOnMass (year : Nat) (source : Lean.Json) (emissions : Nat) (unitsPerKg : Int)
    (provision event : String)
    (additionalStatute : String := "") : Option Charge := do
  let covered ← (source.getObjValAs? Bool "coveredByStateNoxAgreement").toOption
  let start ← (source.getObjValAs? String "emissionPeriodStart").toOption
  let finish ← (source.getObjValAs? String "emissionPeriodEnd").toOption
  if covered || emissions == 0 || !validDate start || !validDate finish ||
      dateYear? start != some year || dateYear? finish != some year || dateKey start > dateKey finish then none else
    let (rate, statute) ← match year with
      | 2025 => some (2636, s!"FOR-2024-12-13-3224 §§ 1 {provision} og 2 d: 26,36 kr per kg NOx")
      | 2026 => some (2694, s!"FOR-2025-12-18-2768 §§ 1 {provision} og 2 d: 26,94 kr per kg NOx")
      | _ => none
    some (charge .excise "Avgift på utslipp av nitrogenoksider (NOx)" (Int.ofNat emissions) id
      (fun mass => divR .down (mass * rate) (100 * unitsPerKg)) (event := event)
      (statute := statute ++ "; FOR-2001-12-11-1451 §§ 3-19-1, 3-19-2, 3-19-4 til 3-19-6, 3-19-10 og 3-19-12" ++ additionalStatute))

private def documentedNoxCharge (year : Nat) (source : Lean.Json) (provision event : String)
    (additionalStatute : String := "") : Option Charge := do
  let emissions ← (source.getObjValAs? Nat "actualNoxAsNo2Grams").toOption
  noxChargeOnMass year source emissions 1000 provision event additionalStatute

private def actualNoxUnavailable (source : Lean.Json) : Bool :=
  match source.getObjVal? TaxKernel.K.«actualNoxAsNo2Grams».name with
  | .error _ | .ok .null => true
  | _ => false

private def documentedMassNoxFactorCharge (year : Nat) (source sourceFactor : Lean.Json)
    (fuelKg : Nat) (provision event scopeStatute : String)
    (authority : String := "miljodirektoratet") (registration : String := "f") : Option Charge := do
  let documentation ← (sourceFactor.getObjValAs? String "documentation").toOption
  let milligramsPerKg ← (sourceFactor.getObjValAs? Nat "noxMilligramsPerKgFuel").toOption
  if documentation == "norwegianOrEquivalentStandard" || documentation == authority then
    noxChargeOnMass year source (fuelKg * milligramsPerKg) 1000000 provision event
      ("; " ++ scopeStatute ++ ", § 3-19-6 (2), § 3-19-7, § 3-19-10 (2) og (4), § 5-1 " ++ registration)
  else none

private def noxEngineFactor (year maxRpm : Nat) (documentation : String) (buildYear : Option Nat) :
    Option (Nat × String × String) := do
  if (documentation != "certificate" && documentation != "equivalentVerifiedEvidence") || maxRpm == 0 then none
  else if maxRpm < 200 then
    some (100000, "below-200-rpm",
      "a: Turtall lavere enn 200 rpm, 100 kg NOx pr. tonn energivare")
  else if 1000 <= maxRpm && maxRpm < 1500 then
    some (50000, "1000-to-below-1500-rpm",
      "c: Turtall fra og med 1000 rpm til 1500 rpm, 50 kg NOx pr. tonn energivare")
  else
    let made ← buildYear
    if made == 0 || made > year then none
    else if maxRpm < 1000 then
      if made < 2000 then
        some (54000, "200-to-below-1000-rpm", "b: 54 kg NOx pr. tonn energivare for motorer bygget før år 2000")
      else some (53000, "200-to-below-1000-rpm", "b: 53 kg NOx pr. tonn energivare")
    else if made < 2000 then
      some (45000, "1500-rpm-and-above", "d: 45 kg NOx pr. tonn energivare for motorer bygget før år 2000")
    else some (44000, "1500-rpm-and-above", "d: 44 kg NOx pr. tonn energivare")

private def onshoreStatutoryFallbackNoxCharge (year : Nat) (source : Lean.Json) : Option Charge := do
  let engine := (source.getObjValAs? Bool "verifiedOnshoreEngineFallback").toOption.getD false
  let ordinaryGasTurbine := (source.getObjValAs? Bool "verifiedOnshoreOrdinaryGasTurbineFallback").toOption.getD false
  let lowNoxGasTurbine := (source.getObjValAs? Bool "verifiedOnshoreLowNoxGasTurbineFallback").toOption.getD false
  let liquidFuelTurbine := (source.getObjValAs? Bool "verifiedOnshoreLiquidFuelTurbineFallback").toOption.getD false
  let virginBiomass := (source.getObjValAs? Bool "verifiedOnshoreVirginBiomassBoilerFallback").toOption.getD false
  let recycledWood := (source.getObjValAs? Bool "verifiedOnshoreRecycledWoodBoilerFallback").toOption.getD false
  let hardCoal := (source.getObjValAs? Bool "verifiedOnshoreHardCoalBoilerFallback").toOption.getD false
  let heavyOil := (source.getObjValAs? Bool "verifiedOnshoreHeavyOilBoilerFallback").toOption.getD false
  let lightOil := (source.getObjValAs? Bool "verifiedOnshoreLightOilBoilerFallback").toOption.getD false
  let marineDiesel := (source.getObjValAs? Bool "verifiedOnshoreMarineGasoilDieselBoilerFallback").toOption.getD false
  let heavyDistillate := (source.getObjValAs? Bool "verifiedOnshoreHeavyDistillateBoilerFallback").toOption.getD false
  let naturalGas := (source.getObjValAs? Bool "verifiedOnshoreNativeNaturalGasBoilerFallback").toOption.getD false
  let convertedGas := (source.getObjValAs? Bool "verifiedOnshoreConvertedNaturalGasBoilerFallback").toOption.getD false
  let nativeLpg := (source.getObjValAs? Bool "verifiedOnshoreNativeLpgBoilerFallback").toOption.getD false
  let convertedLpg := (source.getObjValAs? Bool "verifiedOnshoreConvertedLpgBoilerFallback").toOption.getD false
  let lpg := nativeLpg || convertedLpg
  let fallbackClaims := [engine, ordinaryGasTurbine, lowNoxGasTurbine, liquidFuelTurbine, virginBiomass,
    recycledWood, hardCoal, heavyOil, lightOil, marineDiesel, heavyDistillate, naturalGas, convertedGas,
    nativeLpg, convertedLpg]
  if (fallbackClaims.filter id).length != 1 then none
  else if engine then
    let maxRpm ← (source.getObjValAs? Nat "onshoreEngineDocumentedMaxRpm").toOption
    let documentation ← (source.getObjValAs? String "onshoreEngineSpeedDocumentation").toOption
    let buildYear := (source.getObjValAs? Nat "onshoreEngineDocumentedBuildYear").toOption
    let (factor, band, operative) ← noxEngineFactor year maxRpm documentation buildYear
    let fuelKg ← (source.getObjValAs? Nat "onshoreEngineFuelKg").toOption
    noxChargeOnMass year source (fuelKg * factor) 1000000 "b"
      s!"onshore {band} engine NOx factor (mg NO2-equivalent)"
      s!"; § 3-19-2 (4), § 3-19-3 k, § 3-19-6 (3), § 3-19-9 (1) {operative}; § 3-19-10 (3) og (4), § 5-1 f"
  else if liquidFuelTurbine then
    let fuelKg ← (source.getObjValAs? Nat "onshoreTurbineLiquidFuelKg").toOption
    noxChargeOnMass year source (fuelKg * 25000) 1000000 "b"
      "onshore liquid-fuel turbine NOx factor (mg NO2-equivalent)"
      "; § 3-19-2 (4), § 3-19-6 (3), § 3-19-9 (3) a: 25 kg NOx pr. tonn flytende energivare; § 3-19-10 (4), § 5-1 f"
  else if ordinaryGasTurbine || lowNoxGasTurbine then
    let standardLitres ← (source.getObjValAs? Nat "onshoreTurbineGasStandardLitres").toOption
    if lowNoxGasTurbine then
      let documentation ← (source.getObjValAs? String "onshoreLowNoxTurbineDocumentation").toOption
      if documentation == "manufacturerCertificate" || documentation == "verifiedByCompetentAuthority" then
        noxChargeOnMass year source (standardLitres * 1800) 1000000000 "b"
          "onshore low-NOx gas turbine factor (ug NO2-equivalent)"
          "; § 3-19-2 (4), § 3-19-6 (3), § 3-19-9 (3) b: 1,8 g NOx pr. Sm³ gass; § 3-19-10 (5), § 5-1 f"
      else none
    else
      noxChargeOnMass year source (standardLitres * 16000) 1000000000 "b"
        "onshore ordinary gas turbine NOx factor (ug NO2-equivalent)"
        "; § 3-19-2 (4), § 3-19-6 (3), § 3-19-9 (3) a: 16 g NOx pr. Sm³ gass; § 5-1 f"
  else if lpg then
    let standardLitres ← (source.getObjValAs? Nat "onshoreLpgStandardLitres").toOption
    if convertedLpg then
      noxChargeOnMass year source (standardLitres * 3400) 1000000000 "b"
        "onshore converted LPG boiler NOx factor (ug NO2-equivalent)"
        "; § 3-19-2 (4), § 3-19-6 (3), § 3-19-9 (2) k: 3,4 g NOx per Sm³ LPG, konverterte kjeler; § 5-1 f"
    else
      noxChargeOnMass year source (standardLitres * 2000) 1000000000 "b"
        "onshore non-converted LPG boiler NOx factor (ug NO2-equivalent)"
        "; § 3-19-2 (4), § 3-19-6 (3), § 3-19-9 (2) j: 2,0 g NOx per Sm³ LPG, gasskjeler; § 5-1 f"
  else if naturalGas || convertedGas then
    let standardLitres ← (source.getObjValAs? Nat "onshoreNaturalGasStandardLitres").toOption
    if convertedGas then
      noxChargeOnMass year source (standardLitres * 2800) 1000000000 "b"
        "onshore converted natural-gas boiler NOx factor (ug NO2-equivalent)"
        "; § 3-19-2 (4), § 3-19-6 (3), § 3-19-9 (2) i: 2,8 g NOx per Sm³ naturgass, konverterte kjeler; § 5-1 f"
    else
      noxChargeOnMass year source (standardLitres * 1700) 1000000000 "b" "onshore natural-gas boiler NOx factor (ug NO2-equivalent)"
        "; § 3-19-2 (4), § 3-19-6 (3), § 3-19-9 (2) h: 1,7 g NOx per Sm³ naturgass, gasskjeler; § 5-1 f"
  else if virginBiomass || recycledWood then
    let dryKg ← (source.getObjValAs? Nat "onshoreBiomassDryKg").toOption
    if recycledWood then
      noxChargeOnMass year source (dryKg * 2400) 1000000 "b" "onshore recycled-wood boiler NOx factor (mg NO2-equivalent)"
        "; § 3-19-2 (4), § 3-19-6 (3), § 3-19-9 (2) g: 2,4 kg NOx pr. tonn biobrensel, returtrevirke (tørrstoff); § 5-1 f"
    else
      noxChargeOnMass year source (dryKg * 1800) 1000000 "b" "onshore virgin biomass boiler NOx factor (mg NO2-equivalent)"
        "; § 3-19-2 (4), § 3-19-6 (3), § 3-19-9 (2) f: 1,8 kg NOx per tonn biobrensel, jomfruelig brensel (tørrstoff); § 5-1 f"
  else if hardCoal then
    let fuelKg ← (source.getObjValAs? Nat "onshoreFuelKg").toOption
    noxChargeOnMass year source (fuelKg * 4500) 1000000 "b" "onshore hard-coal boiler NOx factor (mg NO2-equivalent)"
      "; § 3-19-2 (4), § 3-19-6 (3), § 3-19-9 (2) b: 4,5 kg NOx per tonn steinkull; § 5-1 f"
  else if heavyOil then
    let fuelKg ← (source.getObjValAs? Nat "onshoreFuelKg").toOption
    noxChargeOnMass year source (fuelKg * 9600) 1000000 "b" "onshore heavy-oil boiler NOx factor (mg NO2-equivalent)"
      "; § 3-19-2 (4), § 3-19-6 (3), § 3-19-9 (2) a: 9,6 kg NOx per tonn tungolje; § 5-1 f"
  else if marineDiesel then
    let fuelKg ← (source.getObjValAs? Nat "onshoreFuelKg").toOption
    noxChargeOnMass year source (fuelKg * 3600) 1000000 "b" "onshore marine gasoil/diesel boiler NOx factor (mg NO2-equivalent)"
      "; § 3-19-2 (4), § 3-19-6 (3), § 3-19-9 (2) d: 3,6 kg NOx per tonn marine gassolje/diesel; § 5-1 f"
  else if heavyDistillate then
    let fuelKg ← (source.getObjValAs? Nat "onshoreFuelKg").toOption
    noxChargeOnMass year source (fuelKg * 3600) 1000000 "b" "onshore heavy-distillate boiler NOx factor (mg NO2-equivalent)"
      "; § 3-19-2 (4), § 3-19-6 (3), § 3-19-9 (2) e: 3,6 kg NOx per tonn tungdestillat; § 5-1 f"
  else if lightOil then
    let fuelKg ← (source.getObjValAs? Nat "onshoreFuelKg").toOption
    noxChargeOnMass year source (fuelKg * 3600) 1000000 "b" "onshore light-oil boiler NOx factor (mg NO2-equivalent)"
      "; § 3-19-2 (4), § 3-19-6 (3), § 3-19-9 (2) c: 3,6 kg NOx per tonn lettolje; § 5-1 f"
  else none

private def landBasedNoxCharge (year : Nat) (company : Lean.Json) : Option Charge := do
  let source ← (company.getObjVal? TaxKernel.K.«noNoxLandBasedEnergy».name).toOption
  let verified ← (source.getObjValAs? Bool "verifiedLandBasedEnergyInstallation").toOption
  let capacity ← (source.getObjValAs? Nat "installedCombustionInputW").toOption
  if !verified || capacity <= 10000000 then none else
    if actualNoxUnavailable source then
      match source.getObjVal? TaxKernel.K.«documentedLandNoxSourceFactor».name with
      | .error _ | .ok .null => onshoreStatutoryFallbackNoxCharge year source
      | .ok sourceFactor => do
        let fuelKg ← (source.getObjValAs? Nat "onshoreFuelKg").toOption
        documentedMassNoxFactorCharge year source sourceFactor fuelKg "b"
          "documented onshore source-factor NOx (mg NO2-equivalent)" "§ 3-19-2 (4)"
    else documentedNoxCharge year source "b" "documented NOx (g NO2-equivalent)"

private def shelfEngineFallbackNoxCharge (year : Nat) (source : Lean.Json) : Option Charge := do
  let noTurbineClaim := ["verifiedShelfLiquidFuelTurbineFallback", "verifiedShelfOrdinaryGasTurbineFallback",
    "verifiedShelfLowNoxGasTurbineFallback"].all fun field =>
      match source.getObjVal? field with
      | .error _ | .ok .null | .ok (.bool false) => true
      | .ok _ => false
  if !noTurbineClaim then none else
    let maxRpm ← (source.getObjValAs? Nat "shelfEngineDocumentedMaxRpm").toOption
    let documentation ← (source.getObjValAs? String "shelfEngineSpeedDocumentation").toOption
    let buildYear := (source.getObjValAs? Nat "shelfEngineDocumentedBuildYear").toOption
    let (factor, band, operative) ← noxEngineFactor year maxRpm documentation buildYear
    let fuelKg ← (source.getObjValAs? Nat "shelfEngineFuelKg").toOption
    noxChargeOnMass year source (fuelKg * factor) 1000000 "b"
      s!"Norwegian shelf {band} engine NOx factor (mg NO2-equivalent)"
      (s!"; § 3-19-2 (4), § 3-19-3 d og k, § 3-19-6 (3), § 3-19-9 (1) {operative}" ++
        "; § 3-19-10 (3) og (4), § 5-1 g")

private def shelfCombustionNoxCharge (year : Nat) (company : Lean.Json) : Option Charge := do
  let source ← (company.getObjVal? TaxKernel.K.«noNoxShelfCombustion».name).toOption
  let verified ← (source.getObjValAs? Bool "verifiedNorwegianShelfCombustion").toOption
  let capacity ← (source.getObjValAs? Nat "assessedNonElectricCombustionInputW").toOption
  if !verified || capacity <= 10000000 then none
  else if actualNoxUnavailable source then
    match source.getObjVal? TaxKernel.K.«documentedShelfNoxSourceFactor».name with
    | .error _ | .ok .null =>
      if (source.getObjValAs? Bool "verifiedShelfEngineFallback").toOption == some true then
        shelfEngineFallbackNoxCharge year source
      else shelfTurbineFallbackNoxCharge year source
    | .ok factor => do
      let fuelKg ← (source.getObjValAs? Nat "shelfFuelKg").toOption
      documentedMassNoxFactorCharge year source factor fuelKg "b"
        "documented Norwegian shelf combustion source-factor NOx (mg NO2-equivalent)"
        "§ 3-19-2 (4), § 3-19-3 d" "sokkeldirektoratet" "g"
  else
    documentedNoxCharge year source "b" "documented Norwegian shelf combustion NOx (g NO2-equivalent)"
      "; § 3-19-2 (4), § 3-19-3 d, § 3-19-6 (1), § 3-19-10 (1) og § 5-1 g"
where
  shelfTurbineFallbackNoxCharge (year : Nat) (source : Lean.Json) : Option Charge := do
      match source.getObjVal? TaxKernel.K.«verifiedShelfLiquidFuelTurbineFallback».name with
      | .ok (.bool true) => do
        let fuelKg ← (source.getObjValAs? Nat "shelfFuelKg").toOption
        noxChargeOnMass year source (fuelKg * 25000) 1000000 "b"
          "Norwegian shelf liquid-fuel turbine NOx factor (mg NO2-equivalent)"
          ("; § 3-19-2 (4), § 3-19-3 d, § 3-19-6 (3), § 3-19-9 (3) a: " ++
            "25 kg NOx pr. tonn flytende energivare; § 3-19-10 (4) og § 5-1 g")
      | .error _ | .ok .null | .ok (.bool false) => do
        let gasLitres ← (source.getObjValAs? Nat "shelfTurbineGasStandardLitres").toOption
        match source.getObjVal? TaxKernel.K.«verifiedShelfOrdinaryGasTurbineFallback».name with
        | .ok (.bool true) =>
          noxChargeOnMass year source (gasLitres * 16000) 1000000000 "b"
            "Norwegian shelf ordinary gas turbine NOx factor (µg NO2-equivalent)"
            ("; § 3-19-2 (4), § 3-19-3 d, § 3-19-6 (3), § 3-19-9 (3) a: " ++
              "16 g NOx pr. Sm³ gass; § 3-19-10 (4) og § 5-1 g")
        | .error _ | .ok .null | .ok (.bool false) => do
          let lowNox ← (source.getObjValAs? Bool "verifiedShelfLowNoxGasTurbineFallback").toOption
          let documentation ← (source.getObjValAs? String "shelfLowNoxTurbineDocumentation").toOption
          if lowNox && (documentation == "manufacturerCertificate" || documentation == "sokkeldirektoratet") then
            noxChargeOnMass year source (gasLitres * 1800) 1000000000 "b"
              "Norwegian shelf low-NOx gas turbine factor (µg NO2-equivalent)"
              ("; § 3-19-2 (4), § 3-19-3 d, § 3-19-6 (3), § 3-19-7, § 3-19-9 (3) b: " ++
                "1,8 g NOx pr. Sm³ gass; § 3-19-10 (4) og (5), § 5-1 g")
          else none
        | .ok _ => none
      | .ok _ => none

private def documentedFlareFactorNoxCharge (year : Nat) (source factor : Lean.Json) (standardLitres : Nat)
    (authority event registration : String) : Option Charge := do
  let documentation ← (factor.getObjValAs? String "documentation").toOption
  let microgramsPerLitre ← (factor.getObjValAs? Nat "noxMicrogramsPerGasStandardLitre").toOption
  if documentation == "norwegianOrEquivalentStandard" || documentation == authority then
    noxChargeOnMass year source (standardLitres * microgramsPerLitre) 1000000000 "c" event
      ("; § 3-19-6 (2), § 3-19-7, § 3-19-10 (2) og (4)" ++ registration)
  else none

private def flareNoxCharge (year : Nat) (company : Lean.Json) : Option Charge := do
  let source ← (company.getObjVal? TaxKernel.K.«noNoxFlare».name).toOption
  let verified ← (source.getObjValAs? Bool "verifiedOrdinaryGasFlare").toOption
  let location ← (source.getObjValAs? String "location").toOption
  if !verified then none else
    let registration ← match location with
      | "norwegianOnshore" => some "; § 5-1 f"
      | "norwegianContinentalShelf" => some "; § 3-19-3 d og § 5-1 g"
      | _ => none
    if !actualNoxUnavailable source then
      documentedNoxCharge year source "c" "documented flare NOx (g NO2-equivalent)" registration
    else if location == "norwegianOnshore" then
      let standardLitres ← (source.getObjValAs? Nat "onshoreFlareGasStandardLitres").toOption
      match source.getObjVal? TaxKernel.K.«documentedOnshoreFlareNoxSourceFactor».name with
      | .error _ | .ok .null => do
        let flareClass ← (source.getObjValAs? String "verifiedOnshoreFlareFallbackClass").toOption
        if flareClass == "refinery" then
          noxChargeOnMass year source (standardLitres * 4) 1000000 "c"
            "onshore refinery flare NOx factor (mg NO2-equivalent)"
            ("; § 3-19-6 (3), § 3-19-9 (4) a: 4 g NOx pr. Sm³ gass" ++ registration)
        else if flareClass == "landfillGas" then
          noxChargeOnMass year source (standardLitres * 2) 1000000 "c"
            "onshore landfill-gas flare NOx factor (mg NO2-equivalent)"
            ("; § 3-19-6 (3), § 3-19-9 (4) b: 2 g NOx pr. Sm³ gass" ++ registration)
        else if flareClass == "other" then
          noxChargeOnMass year source (standardLitres * 12) 1000000 "c"
            "other onshore flare NOx factor (mg NO2-equivalent)"
            ("; § 3-19-6 (3), § 3-19-9 (4) c: 12 g NOx pr. Sm³ gass" ++ registration)
        else none
      | .ok factor =>
        documentedFlareFactorNoxCharge year source factor standardLitres "miljodirektoratet"
          "documented onshore flare source-factor NOx (ug NO2-equivalent)" registration
    else if location == "norwegianContinentalShelf" then
      let standardLitres ← (source.getObjValAs? Nat "offshoreFlareGasStandardLitres").toOption
      match source.getObjVal? TaxKernel.K.«documentedOffshoreFlareNoxSourceFactor».name with
      | .error _ | .ok .null => do
        let flareClass ← (source.getObjValAs? String "verifiedOffshoreFlareFallbackClass").toOption
        if flareClass == "other" then
          noxChargeOnMass year source (standardLitres * 12) 1000000 "c"
            "other Norwegian shelf flare NOx factor (mg NO2-equivalent)"
            ("; § 3-19-6 (3), § 3-19-9 (4) c: 12 g NOx pr. Sm³ gass" ++ registration)
        else none
      | .ok factor =>
        documentedFlareFactorNoxCharge year source factor standardLitres "sokkeldirektoratet"
          "documented Norwegian shelf flare source-factor NOx (ug NO2-equivalent)" registration
    else none

private def railNoxCharge (year : Nat) (company : Lean.Json) : Option Charge := do
  let source ← (company.getObjVal? TaxKernel.K.«noNoxRailVehicle».name).toOption
  let verified ← (source.getObjValAs? Bool "verifiedNorwegianRailVehicle").toOption
  let propulsion ← (source.getObjValAs? Nat "installedNonElectricPropulsionW").toOption
  if !verified || propulsion <= 750000 then none else
    if !actualNoxUnavailable source then
      documentedNoxCharge year source "a" "documented rail NOx (g NO2-equivalent)" "; § 3-19-3 a og § 5-1 f"
    else
      let fuelKg ← (source.getObjValAs? Nat "domesticRailFuelKg").toOption
      match source.getObjVal? TaxKernel.K.«documentedRailNoxSourceFactor».name with
      | .error _ | .ok .null => do
        let verifiedFallback ← (source.getObjValAs? Bool "verifiedRailFuelFactorFallback").toOption
        if verifiedFallback then
          noxChargeOnMass year source (fuelKg * 47) 1000 "a" "domestic rail NOx factor (g NO2-equivalent)"
            "; § 3-19-6 (3), § 3-19-9 (6): 47 kg NOx per tonn forbrukt energivare; § 3-19-3 a og § 5-1 f"
        else none
      | .ok sourceFactor =>
        documentedMassNoxFactorCharge year source sourceFactor fuelKg "a"
          "documented rail source-factor NOx (mg NO2-equivalent)" "§ 3-19-3 a"

private def vesselEngineFallbackNoxCharge (year : Nat) (source : Lean.Json) (fuelKg : Nat)
    (eventPrefix scopeStatute : String) : Option Charge := do
  let engine ← (source.getObjVal? TaxKernel.K.«documentedVesselEngineFallback».name).toOption
  let coversAll ← (engine.getObjValAs? Bool "coversAllTaxableEmissions").toOption
  let maxRpm ← (engine.getObjValAs? Nat "documentedMaxRpm").toOption
  let documentation ← (engine.getObjValAs? String "speedDocumentation").toOption
  let buildYear := (engine.getObjValAs? Nat "documentedBuildYear").toOption
  if !coversAll then none else
    let (factor, band, operative) ← noxEngineFactor year maxRpm documentation buildYear
    noxChargeOnMass year source (fuelKg * factor) 1000000 "a"
      s!"{eventPrefix} {band} engine NOx factor (mg NO2-equivalent)"
      (s!"; {scopeStatute}, § 3-19-6 (3), § 3-19-9 (1) {operative}" ++
        "; § 3-19-10 (3) og (4), § 3-19-11 og § 5-1 f")

private def domesticVesselNoxCharge (year : Nat) (company : Lean.Json) : Option Charge := do
  let source ← (company.getObjVal? TaxKernel.K.«noNoxDomesticVessel».name).toOption
  let verified ← (source.getObjValAs? Bool "verifiedDomesticNonFishingVessel").toOption
  let propulsion ← (source.getObjValAs? Nat "installedNonElectricPropulsionW").toOption
  if !verified || propulsion <= 750000 then none
  else if actualNoxUnavailable source then
    let fuelKg ← (source.getObjValAs? Nat "domesticVesselFuelKg").toOption
    match source.getObjVal? TaxKernel.K.«documentedVesselNoxSourceFactor».name with
    | .error _ | .ok .null =>
      vesselEngineFallbackNoxCharge year source fuelKg "domestic vessel" "§ 3-19-2 (1) b, § 3-19-3 c og k"
    | .ok factor => do
      let coversAll ← (factor.getObjValAs? Bool "coversAllTaxableEmissions").toOption
      if coversAll then
        documentedMassNoxFactorCharge year source factor fuelKg "a"
          "documented domestic vessel source-factor NOx (mg NO2-equivalent)"
          "§ 3-19-2 (1) b, § 3-19-3 c, § 3-19-11" "sjofartsdirektoratet"
      else none
  else
    documentedNoxCharge year source "a" "documented domestic vessel NOx (g NO2-equivalent)"
      "; § 3-19-2 (1) b, § 3-19-3 c, § 3-19-11 og § 5-1 f"

private def mainlandTerritorialVesselNoxCharge (year : Nat) (company : Lean.Json) : Option Charge := do
  let source ← (company.getObjVal? TaxKernel.K.«noNoxMainlandTerritorialVessel».name).toOption
  let verified ← (source.getObjValAs? Bool "verifiedMainlandTerritorialNonFishingVessel").toOption
  let nonExempt ← (source.getObjValAs? Bool "verifiedOutsideDirectInternationalVoyage").toOption
  let propulsion ← (source.getObjValAs? Nat "installedNonElectricPropulsionW").toOption
  if !verified || !nonExempt || propulsion <= 750000 then none else
    match company.getObjVal? TaxKernel.K.«noNoxDomesticVessel».name with
    | .error _ | .ok .null =>
      if actualNoxUnavailable source then do
        let fuelKg ← (source.getObjValAs? Nat "territorialVesselFuelKg").toOption
        match source.getObjVal? TaxKernel.K.«documentedVesselNoxSourceFactor».name with
        | .error _ | .ok .null =>
          vesselEngineFallbackNoxCharge year source fuelKg "mainland territorial vessel" "§ 3-19-2 (1) a, § 3-19-3 b og k"
        | .ok factor => do
          let coversAll ← (factor.getObjValAs? Bool "coversAllTaxableEmissions").toOption
          if coversAll then
            documentedMassNoxFactorCharge year source factor fuelKg "a"
              "documented mainland territorial vessel source-factor NOx (mg NO2-equivalent)"
              "§ 3-19-2 (1) a, § 3-19-3 b, § 3-19-11" "sjofartsdirektoratet"
          else none
      else
        documentedNoxCharge year source "a" "documented mainland territorial vessel NOx (g NO2-equivalent)"
          "; § 3-19-2 (1) a, § 3-19-3 b, § 3-19-6 (1), § 3-19-10 (1), § 3-19-11 og § 5-1 f"
    | .ok _ => none

private def nearWatersResearchVesselNoxCharge (year : Nat) (company : Lean.Json) : Option Charge := do
  let source ← (company.getObjVal? TaxKernel.K.«noNoxNearWatersResearchVessel».name).toOption
  let norwegian ← (source.getObjValAs? Bool "norwegianRegistered").toOption
  let researchVoyage ← (source.getObjValAs? Bool "verifiedMainlandForeignResearchVoyage").toOption
  let outsideTerritorial ← (source.getObjValAs? Bool "verifiedOutsideMainlandTerritorialWaters").toOption
  let distance ← (source.getObjValAs? Nat "maxNorwegianBaselineDistanceMilliNauticalMiles").toOption
  let propulsion ← (source.getObjValAs? Nat "installedNonElectricPropulsionW").toOption
  let absent (scope : String) := match company.getObjVal? scope with
    | .error _ | .ok .null => true
    | .ok _ => false
  if !norwegian || !researchVoyage || !outsideTerritorial || distance == 0 || distance >= 250000 ||
      propulsion <= 750000 || !absent "noNoxDomesticVessel" || !absent "noNoxMainlandTerritorialVessel" then none
  else if actualNoxUnavailable source then
    let fuelKg ← (source.getObjValAs? Nat "nearWatersResearchVesselFuelKg").toOption
    match source.getObjVal? TaxKernel.K.«documentedVesselNoxSourceFactor».name with
    | .error _ | .ok .null =>
      vesselEngineFallbackNoxCharge year source fuelKg "Norwegian near-waters research vessel"
        "§ 3-19-2 (1) c, § 3-19-3 e, g og k"
    | .ok factor => do
      let coversAll ← (factor.getObjValAs? Bool "coversAllTaxableEmissions").toOption
      if coversAll then
        documentedMassNoxFactorCharge year source factor fuelKg "a"
          "documented Norwegian near-waters research vessel source-factor NOx (mg NO2-equivalent)"
          "§ 3-19-2 (1) c, § 3-19-3 e og g, § 3-19-11" "sjofartsdirektoratet"
      else none
  else
    documentedNoxCharge year source "a" "documented Norwegian near-waters research vessel NOx (g NO2-equivalent)"
      "; § 3-19-2 (1) c, § 3-19-3 e og g, § 3-19-6 (1), § 3-19-10 (1), § 3-19-11 og § 5-1 f"

private def distantWatersFishingVesselNoxCharge (year : Nat) (company : Lean.Json) : Option Charge := do
  let source ← (company.getObjVal? TaxKernel.K.«noNoxDistantWatersFishingVessel».name).toOption
  let norwegian ← (source.getObjValAs? Bool "norwegianRegistered").toOption
  let domestic := (source.getObjValAs? Bool "verifiedDomesticDistantWatersFishingRoute").toOption.getD false
  let fishingVoyage ← (source.getObjValAs? Bool "verifiedMainlandDepartureDistantWatersFishingVoyage").toOption
  let allocation ← (source.getObjValAs? Bool "verifiedFishingVoyageLogAndNearWatersAllocation").toOption
  let propulsion ← (source.getObjValAs? Nat "installedNonElectricPropulsionW").toOption
  let absent (scope : String) := match company.getObjVal? scope with
    | .error _ | .ok .null => true
    | .ok _ => false
  if !(norwegian || domestic) || !fishingVoyage || !allocation || propulsion <= 750000 || !absent "noNoxDomesticVessel" ||
      !absent "noNoxMainlandTerritorialVessel" || !absent "noNoxNearWatersResearchVessel" then none
  else
    let scope := if norwegian then "§ 3-19-2 (1) a til c" else "§ 3-19-2 (1) b, § 3-19-3 c"
    match source.getObjVal? TaxKernel.K.«actualBelow250NmNoxAsNo2Grams».name with
    | .error _ | .ok .null => do
      if !actualNoxUnavailable source then none else
        let fuelKg ← (source.getObjValAs? Nat "below250NmFishingVoyageFuelKg").toOption
        match source.getObjVal? TaxKernel.K.«documentedVesselNoxSourceFactor».name with
        | .error _ | .ok .null =>
          vesselEngineFallbackNoxCharge year source fuelKg "fishing-voyage near-waters"
            (scope ++ ", § 3-19-3 e, f og k, § 3-19-11 (2) og (3)")
        | .ok factor => do
          let coversAll ← (factor.getObjValAs? Bool "coversAllTaxableEmissions").toOption
          if coversAll then
            documentedMassNoxFactorCharge year source factor fuelKg "a"
              "documented fishing-voyage near-waters source-factor NOx (mg NO2-equivalent)"
              (scope ++ ", § 3-19-3 e og f, § 3-19-11 (2) og (3)") "sjofartsdirektoratet"
          else none
    | .ok _ => do
      let mass ← (source.getObjValAs? Nat "actualBelow250NmNoxAsNo2Grams").toOption
      noxChargeOnMass year source mass 1000 "a" "documented fishing-voyage near-waters NOx (g NO2-equivalent)"
        ("; " ++ scope ++ ", § 3-19-3 e og f, § 3-19-6 (1), § 3-19-10 (1), " ++
          "§ 3-19-11 (2) og (3), § 5-1 f")

private def domesticHelicopterNoxCharge (year : Nat) (company : Lean.Json) : Option Charge := do
  let source ← (company.getObjVal? TaxKernel.K.«noNoxDomesticHelicopter».name).toOption
  let verified ← (source.getObjValAs? Bool "verifiedOrdinaryDomesticHelicopter").toOption
  let propulsion ← (source.getObjValAs? Nat "installedNonElectricPropulsionW").toOption
  let fuelKg ← (source.getObjValAs? Nat "domesticFlightFuelKg").toOption
  if verified && propulsion > 750000 then
    noxChargeOnMass year source (fuelKg * 6670) 1000000 "a" "domestic helicopter NOx factor (mg NO2-equivalent)"
      "; § 3-19-2 (2), § 3-19-9 (5): 6,67 kg NOx per tonn forbrukt energivare; § 3-19-11 og § 5-1 f"
  else none

private def airplaneLtoModeNoxNg (modes : Lean.Json) (name : String) : Option Nat := do
  let mode ← (modes.getObjVal? name).toOption
  let seconds ← (mode.getObjValAs? Nat "standardDurationSeconds").toOption
  let fuelRate ← (mode.getObjValAs? Nat "fuelMilligramsPerSecond").toOption
  let noxIndex ← (mode.getObjValAs? Nat "noxMilligramsPerKgFuel").toOption
  if seconds > 0 && fuelRate > 0 then some (seconds * fuelRate * noxIndex) else none

private def domesticAirplaneNoxCharge (year : Nat) (company : Lean.Json) : Option Charge := do
  let source ← (company.getObjVal? TaxKernel.K.«noNoxDomesticAirplaneLto».name).toOption
  let verified ← (source.getObjValAs? Bool "verifiedOrdinaryDomesticAirplaneLto").toOption
  let propulsion ← (source.getObjValAs? Nat "installedNonElectricPropulsionW").toOption
  let engineCount ← (source.getObjValAs? Nat "matchingEngineCount").toOption
  let cycleCount ← (source.getObjValAs? Nat "ltoCycleCount").toOption
  let averageHc ← (source.getObjValAs? Nat "averageHcMilligramsPerKn").toOption
  if !verified || propulsion <= 750000 || averageHc > 19600 || engineCount == 0 || cycleCount == 0 then none else
    let modes ← (source.getObjVal? TaxKernel.K.«ltoModes».name).toOption
    let modeMasses ← ["takeoff", "climb", "approach", "taxi"].mapM (airplaneLtoModeNoxNg modes)
    noxChargeOnMass year source (modeMasses.sum * engineCount * cycleCount) 1000000000000 "a"
      "domestic airplane LTO NOx (ng NO2-equivalent)" "; § 3-19-2 (2), § 3-19-8 (1): a = 1; § 3-19-11 og § 5-1 f"

def documentedNoxCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company then [] else
    let company := g.raw.getObjValD TaxKernel.K.«company».name
    (landBasedNoxCharge g.year company).toList ++ (shelfCombustionNoxCharge g.year company).toList ++
      (flareNoxCharge g.year company).toList ++
      (railNoxCharge g.year company).toList ++ (domesticVesselNoxCharge g.year company).toList ++
      (mainlandTerritorialVesselNoxCharge g.year company).toList ++ (nearWatersResearchVesselNoxCharge g.year company).toList ++
      (distantWatersFishingVesselNoxCharge g.year company).toList ++
      (domesticHelicopterNoxCharge g.year company).toList ++ (domesticAirplaneNoxCharge g.year company).toList

def saerF : Family :=
  { name := "5121 Særavgifter (alkohol, tobakk, veibruksavgift)", covers := [.excise],
    run := fun _ g _ => exciseRuleCharges saerRules25 g ++ carbonCharges25 g ++ tobaccoMassCharges g ++
      mineralOilSulfurCharges g ++ documentedNoxCharges g }

/-- Official 2025 rateorder and MVAL/VATReg selected provisions; URLs below.
Restaurant consumption on premises is 25%, retail food 15%; passenger/hotelroom
12%. Medical excludes nonmedically justified cosmetics. Books require final
retail stage, no bundled unrelated goods and no VATReg6-4-2 excluded publication.
Newspapers require editorial weekly-or-more news/currentaffairs primarily text
and stillimages. Residential rent has no voluntaryregistration. Financialleasing
is expressly outside the financial exemption. Status requires established facts;
charity is the statutory qualifying category, not inferred from a company name.
Water/sewage: actual delivery period wholly before/after 1July2025; period dates,
not invoice date, select 25/15. Optional equal-half transition election in
FOR2025-06-20-1148 II and straddling periods need separate allocation. -/
def noDate (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2025" && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

def noLineDate (raw : Lean.Json) (g : CanonGlobal) : String :=
  let date := TaxKernel.K.«date».str raw
  if date == "" then TaxKernel.K.«date».str g.raw else date

def noRate (good : Good) (sub : String) : Option Int :=
  match good, sub with
  | .other, "noOrdinaryDomestic" | .food, "noRestaurantMeal"
  | .health, "noNonMedicalCosmetic" | .financial, "noFinancialLeasing"
  | .rent, "noCommercialParking" | .transport, "noDomesticFreight" => some 2500
  | .food, "noFoodRetail" => some 1500
  | .transport, "noDomesticPassenger" | .hotels, "noHotelRoomOnly" => some 1200
  | .health, "noLicensedNonCosmeticMedical" | .financial, "noFinancialService"
  | .rent, "noUnregisteredResidentialLease" | .books, "noRetailQualifyingPrintedBook"
  | .newspapers, "noQualifyingNewspaper" => some 0
  | _, _ => none

private def noWaterSewageClass (good : Good) (sub : String) : Bool :=
  (good == .water && sub == "noWaterworksActualPeriod") ||
  (good == .other && sub == "noSanitarySewageActualPeriod")

private def noWaterSewageElectionClass (good : Good) (sub : String) : Bool :=
  (good == .water && sub == "noWaterworks2025HalfYearAllocation") ||
  (good == .other && sub == "noSanitarySewage2025HalfYearAllocation")

def noDue (good : Good) (raw : Lean.Json) (date : String) (value : Int) (inclusive : Bool) : Option Int :=
  if !noDate date || value < 0 then none else
  if noWaterSewageClass good (TaxKernel.K.«sub».str raw) then
    let start := TaxKernel.K.«periodStart».str raw
    let finish := TaxKernel.K.«periodEnd».str raw
    if !noDate start || !noDate finish || decide (start > finish)
        || (decide (start < "2025-07-01") != decide (finish < "2025-07-01")) then none else
    let bp := if decide (finish < "2025-07-01") then 2500 else 1500
    some (divR .down (value*bp) (if inclusive then BP+bp else BP))
  else
  do
    let bp ← noRate good (TaxKernel.K.«sub».str raw)
    some (divR .down (value*bp) (if inclusive then BP+bp else BP))

def noScopedStatute : String := "MVAL2-1/3-2/3-6/3-11/5-2/5-3/5-5/5-12/6-1/6-4;VATReg5-2/5-12/6-1/6-4;FOR2024-12-13-3208ss2-4;FOR2025-06-17-1036/1037;FOR2025-06-20-1148; https://lovdata.no/dokument/NL/lov/2009-06-19-58 ; https://lovdata.no/STVO/forskrift/2024-12-13-3208"

def noBasketActive (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (_,x) => NoGlobal.NoScope.ofText x.sub == .scoped

private def batteryElectricSaleClass : String := "noQualifiedBatteryElectricPassengerCarSale"
private def batteryElectricLeaseClass : String := "noQualifiedBatteryElectricPassengerCarLease"
private def batteryElectricLeaseTransferClass : String := "noQualifiedBatteryElectricPassengerCarLeaseTransfer"

private def isBatteryElectricLeaseClass (sub : String) : Bool :=
  sub == batteryElectricLeaseClass || sub == batteryElectricLeaseTransferClass

private def electricPassengerSaleDue (g : CanonGlobal) (spend : Spend) (line : Lean.Json) : Option Int := do
  if g.entity != .household || spend.good != .other || spend.amount <= 0 ||
      !TaxKernel.K.«verifiedOrdinaryDomesticNewPassengerCarSale».bool line ||
      (line.getObjValAs? Int "amount").toOption != some spend.amount then none else
  let (saleYear, _, _) ← isoYmd? (noLineDate line g)
  if saleYear != g.year then none else
  let allowance ← if saleYear == 2025 then some 500000 else if saleYear == 2026 then some 300000 else none
  some (divR .down (pos (spend.amount - allowance) * vat.standard) (BP + vat.standard))

private def electricPassengerLeaseDue (g : CanonGlobal) (spend : Spend) (line : Lean.Json) : Option Int := do
  let transferred := TaxKernel.K.«sub».str line == batteryElectricLeaseTransferClass
  let verified := if transferred then "verifiedOrdinaryDomesticTransferredPassengerCarLease"
    else "verifiedOrdinaryDomesticPassengerCarLease"
  if g.entity != .household || spend.good != .other || spend.amount <= 0 ||
      !boolField line verified ||
      (line.getObjValAs? Int "amount").toOption != some spend.amount then none else
  let date := noLineDate line g
  let delivery := TaxKernel.K.«firstDeliveredDate».str line
  let (chargeYear, chargeMonth, chargeDay) ← isoYmd? date
  let (deliveryYear, deliveryMonth, deliveryDay) ← isoYmd? delivery
  let cost ← (line.getObjValAs? Int "lessorCostBasis").toOption
  let days ← (line.getObjValAs? Nat "writtenLeaseDays").toOption
  let originalDelivery := dayOrd deliveryYear deliveryMonth deliveryDay
  let chargeDate := dayOrd chargeYear chargeMonth chargeDay
  if chargeYear != g.year || (chargeYear != 2025 && chargeYear != 2026) ||
      deliveryYear < 2025 || originalDelivery > chargeDate || cost <= 0 || days < 30 then none else
  if transferred then
    let (transferYear, transferMonth, transferDay) ← isoYmd? (TaxKernel.K.«transferEffectiveDate».str line)
    let transferDate := dayOrd transferYear transferMonth transferDay
    if chargeYear != 2026 || deliveryYear != 2025 || originalDelivery > transferDate || transferDate > chargeDate then
      none else pure ()
  let allowance := if deliveryYear == 2025 then 500000 else 300000
  let weightedRate := pos (cost - allowance) * vat.standard
  some (divR .down (spend.amount * weightedRate) (cost * BP + weightedRate))

private def noWaterSewageDue26 (g : CanonGlobal) (spend : Spend) (line : Lean.Json) : Option Int := do
  if g.entity != .household || spend.amount < 0 ||
      (line.getObjValAs? Int "amount").toOption != some spend.amount then none else
  let (lineYear, _, _) ← isoYmd? (noLineDate line g)
  let (startYear, startMonth, startDay) ← isoYmd? (TaxKernel.K.«periodStart».str line)
  let (endYear, endMonth, endDay) ← isoYmd? (TaxKernel.K.«periodEnd».str line)
  if lineYear != 2026 || startYear != 2026 || endYear != 2026 ||
      dayOrd startYear startMonth startDay > dayOrd endYear endMonth endDay then none else
  some (divR .down (spend.amount * vat.reduced) (BP + vat.reduced))

private def noWaterSewageElectionDue (g : CanonGlobal) (spend : Spend) (line : Lean.Json) : Option Int :=
  if g.year != 2025 || g.entity != .household || !noDate (noLineDate line g) || spend.amount < 0 ||
      !TaxKernel.K.«verified2025EqualHalfAllocation».bool line ||
      TaxKernel.K.«periodStart».str line != "2025-01-01" || TaxKernel.K.«periodEnd».str line != "2025-12-31" ||
      (line.getObjValAs? Int "amount").toOption != some spend.amount then none else
  let twoRates := vat.standard + vat.reduced
  some (divR .down (spend.amount * twoRates) (2 * BP + twoRates))

def noBasketAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.consumption.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    let sub := TaxKernel.K.«sub».str line
    if sub == batteryElectricSaleClass then electricPassengerSaleDue g s line
    else if isBatteryElectricLeaseClass sub then electricPassengerLeaseDue g s line
    else if noWaterSewageElectionClass s.good sub then noWaterSewageElectionDue g s line
    else if g.year == 2025 then noDue s.good line (noLineDate line g) s.amount true
    else if g.year == 2026 && noWaterSewageClass s.good sub then noWaterSewageDue26 g s line else none

def noBasketReady (g : CanonGlobal) : Bool :=
  let basketDate := TaxKernel.K.«date».str g.raw
  let dateReady := if g.year == 2025 then noDate basketDate
    else g.year == 2026 && ((isoYmd? basketDate).map Prod.fst).getD 0 == g.year
  dateReady
  && (consumptionX g).all (fun (s,x) => s.amount >= 0 && !x.imported)
  && (noBasketAmounts g).all (·.isSome)

private def noExistingBasketStatute (g : CanonGlobal) : String :=
  let items := consumptionX g
  let hasSale := items.any fun (_, extras) => extras.sub == batteryElectricSaleClass
  let hasLease := items.any fun (_, extras) => isBatteryElectricLeaseClass extras.sub
  if hasLease then
    let relief := if hasSale then "6-8(1) and 6-8(2)" else "6-8(2)"
    let scope := "Merverdiavgiftsloven §§ 4-1, 4-2 and " ++ relief ++ "; FOR-2009-12-15-1540 § 1-3-1(a)."
    if g.year == 2025 then noScopedStatute ++ "; " ++ scope ++ " LOV-2022-12-20-108 and LOV-2023-12-20-100."
    else
      let transition := (TaxKernel.K.«consumption».arr g.raw).any fun line =>
        isBatteryElectricLeaseClass (TaxKernel.K.«sub».str line) &&
          ((isoYmd? (TaxKernel.K.«firstDeliveredDate».str line)).map Prod.fst).getD 0 == 2025
      scope ++ " LOV-2025-12-22-121" ++ (if transition then " (III, overgangsregel)" else "") ++
        "; FOR-2025-12-18-2752 § 2."
  else if hasSale then
    let scope := "Merverdiavgiftsloven §§ 4-1, 4-2 and 6-8(1); FOR-2009-12-15-1540 § 1-3-1(a)."
    if g.year == 2025 then noScopedStatute ++ "; " ++ scope ++ " LOV-2022-12-20-108 and LOV-2023-12-20-100."
    else scope ++ " LOV-2025-12-22-121; FOR-2025-12-18-2752 § 2."
  else noScopedStatute

private def noBasketStatute (g : CanonGlobal) : String :=
  let existing := noExistingBasketStatute g
  let items := consumptionX g
  if g.year == 2025 && items.any (fun (spend, extras) => noWaterSewageElectionClass spend.good extras.sub) then
    existing ++ "; FOR-2025-06-20-1148 II (forholdsmessig fordeling); FOR-2024-12-13-3208 § 2 and II."
  else if g.year == 2026 && items.any (fun (spend, extras) => noWaterSewageClass spend.good extras.sub) then
    let utility := "Merverdiavgiftsloven §§ 4-1 and 5-12; merverdiavgiftsforskriften § 5-12-1; FOR-2025-12-18-2752 § 3."
    if existing == noScopedStatute then utility else existing ++ " " ++ utility
  else existing

def noBasket (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty then [] else
  if !noBasketActive g then
    [vat.basketCharge g.consumption vatStatute]
  else if !noBasketReady g then [] else
    [charge .vat vat.name (isum (g.consumption.map (·.amount))) id
      (fun _ => isum ((noBasketAmounts g).map (·.getD 0)))
      (eventTag := some .basket) (bearer := .consumer) (statute := noBasketStatute g)]

def noRegime (g : CanonGlobal) : String := TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name)
def noBusinessActive (g : CanonGlobal) : Bool := (noRegime g).startsWith "no"

def noBusinessAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  g.company.sales.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    noDue s.good line (noLineDate line g) s.net false

def noStatusReady (g : CanonGlobal) : Bool :=
  if noRegime g == "noRegistered2025" then true else
  if noRegime g != "noUnregistered2025" then false else
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let cls := TaxKernel.K.«vatStatusClass».str co
  let total := TaxKernel.K.«vatRolling12MonthTotal».int co (-1)
  let limit := if cls == "qualifyingCharity" then 140000 else 50000
  (cls == "ordinary" || cls == "qualifyingCharity") && total >= 0 && total <= limit
  && total >= isum (g.company.sales.map (·.net))
  && TaxKernel.K.«vatNoPriorRegistrationLiability».bool co false

def noBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  g.year == 2025 && noDate (TaxKernel.K.«date».str g.raw) && noStatusReady g
  && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
  && g.company.sales.all (fun s => s.net >= 0 && !s.exported)
  && (noBusinessAmounts g).all (·.isSome)

def noBusiness (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty then [] else
  if !noBusinessActive g then [vat.businessCharge g.company vatStatute] else
  if !noBusinessReady g then [] else
  [charge .vat vat.name (isum (g.company.sales.map (·.net))) id
    (fun _ => if noRegime g == "noUnregistered2025" then 0 else isum ((noBusinessAmounts g).map (·.getD 0)))
    (eventTag := some .supplies) (bearer := .consumer) (statute := noScopedStatute)]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 Merverdiavgift", covers := [.vat],
     run := fun args g prev =>
       noBasket g
       ++ noBusiness g },
   saerF]

def absent : List Absent :=
  []

def notes : List String := ["NO 5111: Stortingsvedtak for budsjettåret 2025"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if noBasketActive g && !g.consumption.isEmpty && !noBasketReady g then
    ["5111 grade C: explicit2025qualifieddomesticproducts and validdate required; water/sewage needs actualperiodwhollyonehalfof2025; imports and unknown/mixed facts unpriced"] else []) ++
  (if noBusinessActive g && g.entity == .company && !g.company.sales.isEmpty && !noBusinessReady g then
    ["5111 grade C: explicit2025registered/nonregistered domesticstatus and qualifiedsupplies required; inputs,exports,unknownstatus,crossingperiods and invaliddates unpriced"] else []) ++
  (if !noBasketActive g && g.consumption.any (fun s => s.good == .health || s.good == .education || s.good == .rent || s.good == .financial || s.good == .insurance) then ["exempt supplies taken from the act's structure (EU/EEA standard exemptions), not quoted item by item"] else [])
  ++ (if !noBasketActive g && g.consumption.any (fun s => s.good == .water) then ["water from waterworks at 25 % (the 15 % in vedtak II applies from a date the ministry sets)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel || s.good == .heatingOil || s.good == .gas) then
        let scope := if (mineralOilSulfurCharges g).isEmpty then
          "Blends, special uses, exemptions and sulfur duty are not calculated."
        else "Blends, special uses and exemptions are not calculated. Sulfur duty applies only to verified ordinary heating-oil lots with standard volume, an excise date and sulfur content."
        if g.year == 2026 then
          ["5121 CO2-avgift: standard taxable fossil petrol and road diesel require a verified excise date and standard volume. " ++ scope]
        else ["5121 CO2-avgift: standard taxable fossil petrol and road diesel require a verified excise date and standard volume; the existing dated January 2025 convention remains available. " ++ scope]
      else [])
  ++ (if (tobaccoLines g).any (fun (line, raw) =>
        !([NoGlobal.NoSub.«noTaxableSnus», NoGlobal.NoSub.«noTaxableSmokingTobacco», NoGlobal.NoSub.«noTaxableCigar», NoGlobal.NoSub.«noTaxableHeatedTobacco», NoGlobal.NoSub.«noTaxableChewingTobacco»].contains (NoGlobal.NoSub.ofText line.2.sub)) ||
        (taxableTobaccoMass g.year line raw).isNone) then
        ["5121 other tobacco: only verified standard taxable snus, smoking tobacco, cigars, heated tobacco and ordinary chewing tobacco with positive whole net grams and an applicable date are calculated"] else [])
  ++ (if g.consumption.any (fun s => (s.good == .beer || s.good == .wine) && s.abvBp > 2200) then ["5121 avgift på alkohol: beer or wine above 22 vol % not charged (grade C)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .beer) then ["5121 avgift på alkohol: the reduced rates for small breweries (gjæret fra små bryggerier) are not applied"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 12500 } == 2500
#guard vat.embedded { good := .food, amount := 11500 } == 1500
#guard vat.embedded { good := .transport, amount := 11200 } == 1200
#guard vat.net { turnover := 50000, sales := [{ good := .other, net := 50000 }] } == 0

-- 2025 fix guards (builder 5): 1 l of spirits at 40 %: 40 x 9,03 = 361,20; 10 l of beer at 4,5 %: 236,80; 10 l of
-- beer at 2,5 %: 36,40; 1 l of wine at 12 %: 63,48; 200 cigarettes: 648; 100 l of petrol 416, of diesel 269
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (saerRules25.filter (·.appliesTo 2025 { good := .spirits, amount := 0, quantity := 1000, abvBp := 4000 } {})).map (·.dutyOn { good := .spirits, amount := 0, quantity := 1000, abvBp := 4000 } {}) == [361]
#guard (saerRules25.filter (·.appliesTo 2025 { good := .beer, amount := 0, quantity := 10000, abvBp := 450 } {})).map (·.dutyOn { good := .beer, amount := 0, quantity := 10000, abvBp := 450 } {}) == [236]
#guard (saerRules25.filter (·.appliesTo 2025 { good := .beer, amount := 0, quantity := 10000, abvBp := 250 } {})).map (·.dutyOn { good := .beer, amount := 0, quantity := 10000, abvBp := 250 } {}) == [36]
#guard (saerRules25.filter (·.appliesTo 2025 { good := .wine, amount := 0, quantity := 1000, abvBp := 1200 } {})).map (·.dutyOn { good := .wine, amount := 0, quantity := 1000, abvBp := 1200 } {}) == [63]
#guard (saerRules25.filter (·.appliesTo 2025 { good := .beer, amount := 0, quantity := 10000, abvBp := 470 } {})).map (·.perUnitNum) == [2368]
#guard (saerRules25.filter (·.appliesTo 2025 { good := .beer, amount := 0, quantity := 10000, abvBp := 471 } {})).map (·.perUnitNum) == [529]
#guard (saerRules25.filter (·.appliesTo 2025 { good := .beer, amount := 0, quantity := 10000, abvBp := 70 } {})).isEmpty
#guard (saerRules25.filter (·.appliesTo 2025 { good := .cigarettes, amount := 0, quantity := 200000 } {})).map (·.dutyOn { good := .cigarettes, amount := 0, quantity := 200000 } {}) == [648]
#guard (saerRules25.filter (·.appliesTo 2025 { good := .petrol, amount := 0, quantity := 100000 } {})).map (·.dutyOn { good := .petrol, amount := 0, quantity := 100000 } {}) == [416]
#guard (saerRules25.filter (·.appliesTo 2025 { good := .diesel, amount := 0, quantity := 100000 } {})).map (·.dutyOn { good := .diesel, amount := 0, quantity := 100000 } {}) == [269]

end NoGlobal.Consumption


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: Gregorian calendar, 2025 is not a leap year; month lengths 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31; dates are YYYY-MM-DD as the input schema documents)
#guard (NoGlobal.Consumption.noDate "2025-01-31") && !(NoGlobal.Consumption.noDate "2025-01-32")
#guard (NoGlobal.Consumption.noDate "2025-02-28") && !(NoGlobal.Consumption.noDate "2025-02-29")
#guard (NoGlobal.Consumption.noDate "2025-03-31") && !(NoGlobal.Consumption.noDate "2025-03-32")
#guard (NoGlobal.Consumption.noDate "2025-04-30") && !(NoGlobal.Consumption.noDate "2025-04-31")
#guard (NoGlobal.Consumption.noDate "2025-05-31") && !(NoGlobal.Consumption.noDate "2025-05-32")
#guard (NoGlobal.Consumption.noDate "2025-06-30") && !(NoGlobal.Consumption.noDate "2025-06-31")
#guard (NoGlobal.Consumption.noDate "2025-07-31") && !(NoGlobal.Consumption.noDate "2025-07-32")
#guard (NoGlobal.Consumption.noDate "2025-08-31") && !(NoGlobal.Consumption.noDate "2025-08-32")
#guard (NoGlobal.Consumption.noDate "2025-09-30") && !(NoGlobal.Consumption.noDate "2025-09-31")
#guard (NoGlobal.Consumption.noDate "2025-10-31") && !(NoGlobal.Consumption.noDate "2025-10-32")
#guard (NoGlobal.Consumption.noDate "2025-11-30") && !(NoGlobal.Consumption.noDate "2025-11-31")
#guard (NoGlobal.Consumption.noDate "2025-12-31") && !(NoGlobal.Consumption.noDate "2025-12-32")
-- provenance: property (independent expected value: calendar, there is no month 13 and no day 0)
#guard !(NoGlobal.Consumption.noDate "2025-13-01") && !(NoGlobal.Consumption.noDate "2025-01-00")
-- B1 helper tests: end
