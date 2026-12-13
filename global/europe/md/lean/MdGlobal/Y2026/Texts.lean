import TaxKernel.Global2
import MdGlobal.Model
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# MD 2026: taxes read from the official texts (lexifina/global-law#35, #28, #27)

The acts, articles and rates below were read on legis.md by Anikor (global-law#28 and #35: the editions in force on
01.01.2025, the current ones and those of 01.01.2027) and checked here against the Codul fiscal, consolidated text of
20.11.2026 (Ministry of Finance link, the text the 2026 model reads), for the tax year 2026. Where a 2026 figure sits in
an act this model does not hold, the source and grade are named on the charge.

* 1100 gains of individuals (Codul fiscal art. 37-42, no 2026 note in the text of 20.11.2026): art. 40 (1) the gain is
  "diferenţa dintre suma încasată (venitul obţinut) şi baza valorică"; (5¹) a car held at least 3 years and (6) "locuinţa
  de bază" are not recognised; (7) "Suma creşterii de capital în perioada fiscală este egală cu 50% din suma excedentară
  a creşterii de capital recunoscute peste nivelul oricăror pierderi de capital"; art. 41 (1) losses only against gains.
  The amount is taxed as income of the person (art. 15 lit. a), 12 %), stacked on the person's other income, so the
  art. 33 (1) test sees it.
* 4200 Impozitul pe avere (art. 287¹-287⁷): art. 287³ (1) residential property whose total meets "cumulativ" a value of
  "cel puţin 200 de salarii medii lunare pe economie prognozate" and an area of "120 m2 şi mai mult"; art. 287⁴ "0,8% din
  baza impozabilă", the base the cadastral estimate (art. 287³ (4)). 200 forecast wages for 2026: MDL 3 480 000
  (Deloitte Moldova Highlights 2026, May 2026; the Government decision is not held: grade B for the threshold).
* 4400 Taxa de stat on notarised transfers of real estate (Legea taxei de stat nr. 213/2023 anexa nr. 1 pct. 8.3):
  pct. 8.3.2 "altor persoane": "0,5% din prețul contractului, dar nu mai puțin decât valoarea indicată în Registrul
  bunurilor imobile" (0,1 % to close family, pct. 8.3.1). The editions of 26.09.2024 and 01.05.2027 carry the same
  rates; Deloitte Moldova Highlights 2026: transfer taxes of 0,1 % to 0,5 % on notarial authentication. Grade B for 2026.
  This replaces the earlier record that no transfer tax is levied.
* 1200 regimes (Codul fiscal, text of 20.11.2026): art. 15 lit. c) farm households 7 %; cap. 7¹ art. 54¹-54⁴, companies
  not registered for VAT that choose it: "Cota impozitului pe venit constituie 4% din obiectul impunerii", the object
  the income in the financial accounts (art. 54²), open to those with supplies "de până la 1,7 milioane de lei"
  (art. 54¹ (3) lit. a)); Titlul X, IT-park residents: art. 370 (1) single tax "7% din obiectul impunerii", the object
  "venitul din vînzări" (art. 369 (1)), at least 30 % of the forecast average monthly wage per employee and month
  (art. 370 (2)), in place of the taxes of art. 372 (1).
  Inputs: `company.turnoverRegime` (the regime is chosen), `company.flags` "farmHousehold", "itParkResident".
* 2200 on a company's payroll: Legea nr. 489/1999 anexa nr. 1 pct. 1.1, "24% la suma salariilor și recompenselor
  calculate lunar pentru toți angajații" (private-sector employers; editions of 2025 and 2027 the same).
* 5200 road tax on lorries, buses and road tractors (Codul fiscal titlul IX anexa nr. 1 pct. 5-7, as read in the 2025
  edition; the edition of 01.11.2026 adds rows for electric vehicles only): grade B for 2026.
* 4300: Codul fiscal art. 20 lit. i) (text of 20.11.2026): non-taxable is "patrimoniul primit de către persoanele fizice
  cetăţeni ai Republicii Moldova cu titlu de donaţie sau de moştenire".
* global-law#27 (demithras): the employee's 9 % health premium is deducted (art. 35² (1)), so the art. 33 (1) test of
  360 000 lei is met on wages up to 395 604 lei; the guards below pin it.
-/

namespace MdGlobal.Y2026.Texts
open TaxKernel TaxKernel.Global Lean

def gl (s : String) : CanonGlobal :=
  match Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default

def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

/-! ## 4400 Taxa de stat on notarised transfers of real estate -/

def stampDuty : TransferDuty :=
  { name := "Taxa de stat (autentificarea contractelor de înstrăinare a bunurilor imobile)",
    sched := Schedule.flat 50, higherOfAssessed := true, kinds := [.home, .realEstate, .land] }

-- provenance: property (well-formedness of the parameter record)
theorem stampDuty_valid : TaxKernel.Global.TransferDuty.wf stampDuty = true := by decide

def stampStatute : String :=
  "Legea taxei de stat nr. 213/2023 anexa nr. 1 pct. 8.3.2: 0,5 % of the contract price, not less than the value in the real-estate register (editions of 26.09.2024 and 01.05.2027 the same, read by Anikor, global-law#35; Deloitte Moldova Highlights 2026: 0,1 % to 0,5 %; grade B for 2026)"

def stampFamily : Family :=
  { name := "4400 Taxa de stat (transferuri de bunuri imobile)", covers := [.transactions],
    run := fun _ g _ => stampDuty.charges g.purchases stampStatute }

/-! ## 1100 gains of individuals (art. 37-42) -/

/-- art. 40 (5¹), (6): the main home, and a car held at least 3 years, are not recognised. -/
def recognised (d : Disposal) : Bool := !(d.mainHome || (d.kind == .vehicle && decide (36 ≤ d.heldMonths)))

def gainPersons (ds : List Disposal) : List Nat := (ds.map (·.person)).eraseDups

/-- art. 40 (1), 41 (1): recognised gains less recognised losses of one person. -/
def netGain (ds : List Disposal) (p : Nat) : Int := isum ((ds.filter fun d => d.person == p && recognised d).map (·.gain))

/-- art. 40 (7): 50 % of the excess of gains over losses. -/
def gainAmount (ds : List Disposal) (p : Nat) : Int := divR .down (5000 * pos (netGain ds p)) BP

/-- An adult's self-employment income raised by `d`: the income-tax model taxes it at art. 15 lit. a) with the
art. 33 (1) test, and charges no health premium on it. -/
def addIncome (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with selfEmployment := a.selfEmployment + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«selfEmployment».name (toJson (TaxKernel.K.«selfEmployment».int a + d)))) else c.raw }

/-- The income tax of the 2026 model with `adds` added to the adults' income. -/
def incomeTaxWith (args : List String) (g : CanonGlobal) (adds : List (Nat × Int)) : Int :=
  jsonIncomeTax (MdGlobal.model.pit args (adds.foldl (fun c (p : Nat × Int) => addIncome c p.1 p.2) (MdGlobal.model.route g)))

def gainStatute : String :=
  "Codul fiscal art. 40 alin. (1), (5¹), (6), (7), art. 41 alin. (1), art. 15 lit. a) (12 %) (consolidated text of 20.11.2026, no amendment in force in 2026; read by Anikor, global-law#35)"

/-- One charge per adult with a recognised gain: the income tax on the gain stacked on the adult's other income
(and on the gains of the adults before). -/
def gainChargesFrom (args : List String) (g : CanonGlobal) : List (Nat × Int) → List Nat → List Charge
  | _, [] => []
  | prev, p :: rest =>
    let a := gainAmount g.disposals p
    let due := incomeTaxWith args g (prev ++ [(p, a)]) - incomeTaxWith args g prev
    flatCharge .pit "Impozitul pe venit: creșterea de capital" due (event := s!"disposals, adult {p + 1}") (onDisposal := true)
      (statute := gainStatute) (base := a) :: gainChargesFrom args g (prev ++ [(p, a)]) rest

def gainFamily : Family :=
  { name := "1100 Impozitul pe venit: creșterea de capital (art. 37-42)", covers := [.pit],
    run := fun args g _ =>
      if g.entity == .company then [] else
      gainChargesFrom args g [] ((gainPersons g.disposals).filter fun p => 0 < gainAmount g.disposals p) }

def gainNotes (g : CanonGlobal) : List String :=
  if g.entity == .company || g.disposals.isEmpty then [] else
  ["1100 gains: a gift between relatives of the first degree or spouses (art. 40 alin. (5), not recognised) is not in the input"]
  ++ (if g.disposals.any (·.kind == .vehicle) then ["1100 gains: every vehicle is taken as a car (autoturism, art. 40 alin. (5¹)); collection vehicles are not distinguished"] else [])

/-! ## 4200 Impozitul pe avere (art. 287¹-287⁷) -/

/-- 200 forecast average monthly wages for 2026: MDL 3 480 000 (Deloitte Moldova Highlights 2026). -/
def wealthFloor : Int := 3480000
def areaFloor : Int := 120

def residential (a : Asset) : Bool := a.kind == .home || a.kind == .realEstate

def holdings (g : CanonGlobal) (p : Nat) : List (Asset × Nat) :=
  g.assets.zipIdx.filter fun (a, _) => residential a && a.person == p

def wealthPersons (g : CanonGlobal) : List Nat := ((g.assets.filter residential).map (·.person)).eraseDups

def totalValue (g : CanonGlobal) (p : Nat) : Int := isum ((holdings g p).map (·.1.statutoryValue))
def areaKnown (g : CanonGlobal) (p : Nat) : Bool := (holdings g p).all fun (_, i) => 0 < assetAreaM2 g i
def totalArea (g : CanonGlobal) (p : Nat) : Int := isum ((holdings g p).map fun (_, i) => assetAreaM2 g i)

/-- art. 287³ (1): both conditions, on the person's whole residential property. -/
def liable (g : CanonGlobal) (p : Nat) : Bool :=
  decide (wealthFloor ≤ totalValue g p) && areaKnown g p && decide (areaFloor ≤ totalArea g p)

def wealthStatute : String :=
  "Codul fiscal art. 287³ alin. (1), (4), art. 287⁴ (0,8 %) (consolidated text of 20.11.2026; read by Anikor, global-law#35); 200 forecast average monthly wages for 2026: MDL 3 480 000 (Deloitte Moldova Highlights 2026, grade B)"

def wealthFamily : Family :=
  { name := "4200 Impozitul pe avere", covers := [.wealth],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      ((wealthPersons g).filter (liable g)).map fun p =>
        charge .wealth "Impozitul pe avere" (totalValue g p) id (fun v => divR .down (80 * pos v) BP)
          (event := s!"adult {p + 1}") (statute := wealthStatute) }

def wealthNotes (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  (if (wealthPersons g).any (fun p => decide (wealthFloor ≤ totalValue g p) && !areaKnown g p) then
    ["4200 Impozitul pe avere: residential property worth MDL 3 480 000 or more whose floor area (areaM2) is not given: not computed (grade C)"] else [])
  ++ (if (g.assets.filter residential).any (fun a => a.assessed < 0) then
    ["4200 Impozitul pe avere: the base is the cadastral estimate (art. 287³ alin. (4)); an asset without \"assessed\" is valued at its \"value\""] else [])
  ++ (if g.assets.any (·.kind == .realEstate) then
    ["4200 Impozitul pe avere: assets of kind realEstate are taken as residential; joint ownership (art. 287² alin. (2), (3)) follows the asset's person"] else [])

/-! ## 1200 regimes and 2200 on a company's payroll -/

def coJson (g : CanonGlobal) : Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | .error _ => Json.null

def coFlags (g : CanonGlobal) : List String :=
  (TaxKernel.K.«flags».arr (coJson g)).toList.filterMap fun j => match j with | .str s => some s | _ => none

def farmHousehold (g : CanonGlobal) : Bool := (coFlags g).contains "farmHousehold"
def itPark (g : CanonGlobal) : Bool := (coFlags g).contains "itParkResident"
def turnoverRegime (g : CanonGlobal) : Bool := TaxKernel.K.«turnoverRegime».bool (coJson g) || (coFlags g).contains "turnoverRegime"

/-- art. 54¹ (3) lit. a): supplies of up to 1,7 million lei. -/
def turnoverLimit : Int := 1700000

/-- 30 % of the forecast average monthly wage for 2026 (MDL 17 400, from Deloitte's MDL 3 480 000 = 200 wages), a year. -/
def itParkMinPerEmployee : Int := 12 * (30 * 17400 / 100)

def farmStatute : String := "Codul fiscal art. 15 lit. c) (7 %, gospodăriile ţărăneşti (de fermier); text of 20.11.2026; read by Anikor, global-law#35)"
def smallStatute : String := "Codul fiscal art. 54¹-54⁴: 4 % of the income in the financial accounts (taken as the turnover), for companies not registered for VAT that choose the regime (text of 20.11.2026; read by Anikor, global-law#35)"
def itParkStatute : String := "Codul fiscal art. 369 alin. (1), art. 370 alin. (1), (2), art. 372 alin. (1): single tax of IT-park residents, 7 % of sales, at least 30 % of the forecast average monthly wage per employee and month (MDL 17 400 for 2026, grade B) (text of 20.11.2026; read by Anikor, global-law#35)"

/-- The year's corporate income tax with the regimes: the IT-park single tax, the farm households' 7 %, the 4 % regime. -/
def regimes (f : Family) : Family :=
  { f with run := fun args g prev =>
      if g.entity != .company then f.run args g prev
      else if itPark g then
        [charge .cit "Impozitul unic (rezidenții parcurilor IT)" g.company.turnover id
          (fun x => max (divR .down (700 * pos x) BP) (itParkMinPerEmployee * g.company.employees)) (statute := itParkStatute)]
      else if farmHousehold g then
        [({ MdGlobal.Corporate.cit with name := "Impozitul pe venit (gospodăriile ţărăneşti)", sched := Schedule.flat 700 } : CorpRegime).citCharge g.company farmStatute]
      else if turnoverRegime g && decide (g.company.turnover ≤ turnoverLimit) then
        [charge .cit "Impozitul pe venit din activitatea operațională (4 %)" g.company.turnover id
          (fun x => divR .down (400 * pos x) BP) (statute := smallStatute)]
      else f.run args g prev }

def regimeNotes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if turnoverRegime g && !itPark g && !farmHousehold g && decide (turnoverLimit < g.company.turnover) then
    ["1200: the 4 % regime is chosen but the turnover is above MDL 1 700 000 (art. 54¹ alin. (3)): the general regime (12 %) is applied"] else [])
  ++ (if itPark g then ["1200: IT-park single tax: the minimum is taken for 12 months for every employee (the Code computes it month by month); the single tax replaces the employer's contributions, the income tax on wages and the local taxes of art. 372 alin. (1)"] else [])

def payrollStatute : String := "Legea nr. 489/1999 anexa nr. 1 pct. 1.1: 24 % of the wages of private-sector employers (editions of 2025 and 2027 the same; read by Anikor, global-law#35)"

def payrollFamily : Family :=
  { name := "2200 Contribuții de asigurări sociale de stat (angajator): statul de plată al companiei", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity != .company || g.company.payroll ≤ 0 || itPark g then [] else
      [charge .sscEmployer "Contribuția de asigurări sociale de stat (angajator, 24 %)" g.company.payroll id
        (fun x => divR .down (2400 * pos x) BP) (event := "payroll") (level := .social) (bearer := .employer) (statute := payrollStatute)] }

def payrollNotes (g : CanonGlobal) : List String :=
  if g.entity == .company && 0 < g.company.payroll && !itPark g then
    ["2200: the private-sector rate of 24 % is applied; budget-funded employers (29 %), special working conditions (32 %), farm employers (18 % + 6 % from the state budget) and the base floor of the minimum wage (MDL 6 300 a month in 2026) are not distinguished"]
  else []

/-! ## 5200 road tax: lorries, buses and road tractors -/

def roadName : String := "Taxa pentru folosirea drumurilor"
def heavyNote : String := "as read by Anikor in the 2025 edition (global-law#35); the edition of 01.11.2026 adds rows for electric vehicles only (grade B for 2026)"

def lorry (lo hi amount : Int) (row : String) : VehicleTax :=
  { name := roadName, kinds := [.truck, .lorry], «when» := [(.massKg, lo, hi)], fixed := amount, proRata := false,
    statute := s!"Codul fiscal titlul IX anexa nr. 1 pct. 6 lit. {row} (autocamioane, masa totală): {amount} lei, " ++ heavyNote }

def bus (lo hi amount : Int) (row : String) : VehicleTax :=
  { name := roadName, kinds := [.bus], «when» := [(.seats, lo, hi)], fixed := amount, proRata := false,
    statute := s!"Codul fiscal titlul IX anexa nr. 1 pct. 7 lit. {row} (autobuze, locuri fără locul şoferului): {amount} lei, " ++ heavyNote }

def tractor : VehicleTax :=
  { name := roadName, kinds := [.tractor], fixed := 2250, proRata := false,
    statute := "Codul fiscal titlul IX anexa nr. 1 pct. 5 (autoremorchere, tractoare): 2250 lei, " ++ heavyNote }

def heavy : List VehicleTax :=
  [lorry (-1) 1600 1200 "a)", lorry 1600 5000 2250 "b)", lorry 5000 10000 3000 "c)", lorry 10000 (-1) 4500 "d)",
   bus (-1) 11 2925 "a)", bus 11 17 3600 "b)", bus 17 24 4275 "c)", bus 24 40 4725 "d)", bus 40 (-1) 5400 "e)",
   tractor]

def road26 : List VehicleTax := MdGlobal.F2Vehicles6.taxes26 ++ heavy

def roadFamily26 : Family := { vehicleTaxFamily roadName road26 true with name := MdGlobal.F2Vehicles6.name }

def roadNotes26 (g : CanonGlobal) : List String := vehicleTaxUnknown roadName road26 g ++ vehicleTaxUnmatched roadName road26 g

/-! ## Not computed in 2026 (listed, never charged 0) -/

def selfEmployedNotes (g : CanonGlobal) : List String :=
  if g.entity != .company && g.household.adults.any (fun a => 0 < a.selfEmployment) then
    ["2300: the fixed state social-insurance contribution and the fixed health premium of the self-employed (Legea nr. 489/1999 anexa nr. 1 pct. 1.6, Legea nr. 1593/2002 anexa nr. 2) for 2026 are set by the 2026 budget laws, not read: not computed (2025: 20 518 and 12 636 lei, global-law#35) (grade C)"]
  else []

def stampNotes (g : CanonGlobal) : List String :=
  if g.purchases.any (·.kind.isRealEstate) then
    ["4400 Taxa de stat: the rate for other persons (0,5 %) is applied; a transfer to children, a spouse, parents, siblings, grandparents or grandchildren pays 0,1 % (pct. 8.3.1): the relation is not in the input"]
  else []

def notes (g : CanonGlobal) : List String :=
  gainNotes g ++ wealthNotes g ++ regimeNotes g ++ payrollNotes g ++ selfEmployedNotes g ++ stampNotes g

def extra : List Family := [gainFamily, wealthFamily, stampFamily, payrollFamily]

/-! ## Guards -/

-- 4400: 0,5 % of the higher of price and registered value
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues stampFamily (gl "{\"id\":\"h\",\"year\":2026,\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]},\"purchases\":[{\"kind\":\"home\",\"price\":2000000,\"assessed\":1800000}]}") == [10000]
#guard dues stampFamily (gl "{\"id\":\"h\",\"year\":2026,\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]},\"purchases\":[{\"kind\":\"home\",\"price\":1000000,\"assessed\":1200000}]}") == [6000]
-- 1100: 50 % of the net gain; a main home and a car held 3 years are not recognised; a loss only against gains
#guard gainAmount [{ kind := .listedShares, proceeds := 150000, cost := 50000 }] 0 == 50000
#guard gainAmount [{ kind := .listedShares, proceeds := 150000, cost := 50000 }, { kind := .land, proceeds := 10000, cost := 70000 }] 0 == 20000
#guard gainAmount [{ kind := .home, proceeds := 900000, cost := 400000, mainHome := true }] 0 == 0
#guard gainAmount [{ kind := .vehicle, proceeds := 90000, cost := 40000, heldMonths := 36 }] 0 == 0
#guard gainAmount [{ kind := .vehicle, proceeds := 90000, cost := 40000, heldMonths := 35 }] 0 == 25000
#guard gainAmount [{ kind := .listedShares, proceeds := 50000, cost := 150000 }] 0 == 0
-- 4200: both conditions; 0,8 % of the whole base
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues wealthFamily (gl "{\"id\":\"h\",\"year\":2026,\"household\":{\"id\":\"h\",\"adults\":[{\"age\":45}]},\"assets\":[{\"kind\":\"home\",\"value\":5000000,\"assessed\":4000000,\"areaM2\":150}]}") == [32000]
#guard dues wealthFamily (gl "{\"id\":\"h\",\"year\":2026,\"household\":{\"id\":\"h\",\"adults\":[{\"age\":45}]},\"assets\":[{\"kind\":\"home\",\"value\":5000000,\"assessed\":4000000,\"areaM2\":110}]}") == []
#guard dues wealthFamily (gl "{\"id\":\"h\",\"year\":2026,\"household\":{\"id\":\"h\",\"adults\":[{\"age\":45}]},\"assets\":[{\"kind\":\"home\",\"value\":3400000,\"areaM2\":200}]}") == []
-- 2200 on a company's payroll; none for an IT-park resident
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues payrollFamily (gl "{\"id\":\"c\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":30000000,\"profit\":2000000,\"payroll\":3000000,\"employees\":12}}") == [720000]
#guard dues payrollFamily (gl "{\"id\":\"c\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"flags\":[\"itParkResident\"],\"turnover\":20000000,\"profit\":4000000,\"payroll\":9000000,\"employees\":10}}") == []
-- 5200: a lorry of 18 t, a bus of 17 seats, a road tractor
#guard (vehicleTaxCharges heavy (gl "{\"id\":\"c\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":1,\"profit\":0,\"vehicles\":[{\"kind\":\"lorry\",\"massKg\":18000,\"fuel\":\"diesel\"},{\"kind\":\"bus\",\"seats\":17,\"fuel\":\"diesel\"},{\"kind\":\"tractor\",\"fuel\":\"diesel\"}]}}")).map (·.due) == [4500, 3600, 2250]
-- global-law#27: wages of 395 604 lei keep the art. 33 (1) exemption, 395 605 lei lose it
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (MdTax.tax1 395604 0 (MdTax.employeeHealthRate * 395604)).1 == 39635
#guard (MdTax.tax1 395605 0 (MdTax.employeeHealthRate * 395605)).1 == 43200

end MdGlobal.Y2026.Texts
