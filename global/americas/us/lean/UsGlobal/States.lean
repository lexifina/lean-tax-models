import UsGlobal.Place
import UsGlobal.Pit
import UsGlobal.Y2026.Pit.Compare.Us
import UsGlobal.IncomePaymentFacts
import UsGlobal.FloridaHomestead
import UsGlobal.DelawareTransfer
import UsGlobal.IndianaVehicle
import UsGlobal.OregonVehicle
import UsGlobal.WashingtonTaxes
import UsGlobal.FloridaTaxes
import UsGlobal.TennesseeTaxes
import UsGlobal.TexasTaxes
import UsGlobal.CaPit
import UsGlobal.NyPit
import UsGlobal.PaPit
import UsGlobal.NjPit
import UsGlobal.MaEstate
import UsGlobal.StatePitUsb2
import UsGlobal.StatePitUsb2b
import UsGlobal.StatePitUsb2c
import UsGlobal.StatePitUsbA2
import UsGlobal.LocalTaxes
import UsGlobal.Usb1gTaxes
import UsGlobal.Usb2gTaxes
import UsGlobal.Usb3gTaxes
import UsGlobal.Usb4gTaxes
import UsGlobal.Usb5gTaxes
import UsGlobal.Usb6gTaxes
import UsGlobal.Usb7gTaxes
import UsGlobal.MdCountyTaxes
import UsGlobal.IaSurtaxes
import UsGlobal.StateCredits
import UsGlobal.OhSchoolDistrict
import UsGlobal.Usb8gTaxes
import UsGlobal.Usb9gTaxes
import UsGlobal.Usb10gTaxes
import UsGlobal.StateParams26
import UsGlobal.DelawarePit26
import UsGlobal.NonIncome26
import UsGlobal.WvPit
import UsGlobal.KentuckyTaxes
import UsGlobal.IdProperty
import UsGlobal.GeorgiaTaxes
import UsGlobal.StatesKeys.All
import UsGlobal.ConnecticutTaxes
import UsGlobal.MassachusettsPit
import UsGlobal.NewHampshireTaxes
import UsGlobal.MinnesotaStdDeduction
import UsGlobal.TennesseeUiExperience
import UsGlobal.UtahTaxes
import UsGlobal.MassachusettsCircuitBreaker
import UsGlobal.ColoradoFamli
import UsGlobal.ColoradoAmt
import UsGlobal.OhioUiConstruction
import UsGlobal.SouthDakotaTransfer
import UsGlobal.MinnesotaMinimumFee
import UsGlobal.NorthCarolinaEvFee
import UsGlobal.IndianaCorporate
import UsGlobal.AlabamaOccupational
import UsGlobal.KentuckyLouisville
import UsGlobal.IllinoisPropertyNonCook
import UsGlobal.ColoradoPtet
import UsGlobal.ColoradoRetailDelivery
import UsGlobal.ColoradoLiquorExcise
import UsGlobal.ArkansasFranchise
import UsGlobal.NorthCarolinaInsurancePremiums
import UsGlobal.NewYorkCiderNycAlcohol
import UsGlobal.IndianaSalesDisclosure
import UsGlobal.PittsburghPayrollExpense
import UsGlobal.MinnesotaStateGeneralTax
import UsGlobal.OhioUiSurcharge
import UsGlobal.StateParamsHand26
import UsGlobal.MinnesotaDependentExemption
import UsGlobal.IndianaRegistrationFees
import UsGlobal.AlaskaVehicleRegistration
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import UsGlobal.TableAnchorsPa
import UsGlobal.ChargeIds

/-!
# United States: state and local taxes beyond the modelled California / Los Angeles ones (WA, cover)

Both years read this module: `families` are added to the 2025 model and kept in 2026 (`names`, `.same`; `g.year` read
inside), `wrapProperty` is applied to the property families and `wrapConsumption` to the consumption families.
Optional and absent by default: a line without the keys below gives no charge and no note.

| Key | Provision |
|---|---|
| household `usState` (CA, GA, IL, or a state without a wage income tax), `caSourceIncome`, `retirementIncome`, `il529Contribution`, `gaFilmCredit`, `ingTrustIncome`, `ingRulesBefore2023` | Cal. R&TC §§ 17041 (a), (b) (nonresidents: tax on California income at the rate of total income), 17043 (1 % above $1 million), 17014, 17951, 17082 (incomplete-gift trusts as grantor trusts from 2023, SB 131); O.C.G.A. § 48-7-20 (5.19 % in 2025, 4.99 % in 2026 under HB463§2-1), § 48-7-27 (a)(5) (retirement income exclusion), § 48-7-40.26 (film credit, transferable); 35 ILCS 5/201 (b) (5.4) (4.95 %), 5/203 (a) (2) (F) (retirement income subtracted), (Y) (529 contributions to $10,000 a person), 5/204 (exemption) |
| transfers[] `nyTaxableEstate` | N.Y. Tax Law § 952 (b) (rates), (c) (basic exclusion amount, lost above 105 %) |
| purchases[] `salesTaxState`, `exemption` ("dataCenter", "agriculture"), `investment`, `newJobs`, `monthsOutsideCA`, `localRateBp` | Va. Code §§ 58.1-603, 58.1-609.3 (18); Tex. Tax Code §§ 151.051, 151.359, 151.1551; O.C.G.A. §§ 48-8-30, 48-8-3 (68.1), 48-8-3.3; Cal. R&TC §§ 6051, 6201, 6247, 6248 |
| consumption[] (hotels) `hotelCity` ("LA", "NYC"), `operatorRent` | Los Angeles Municipal Code § 21.7.3 (14 % of the rent charged by the operator); N.Y. Tax Law § 1101 (c) (9) and § 1105 (e) (room remarketers: tax on the occupant's rent), N.Y.C. Admin. Code § 11-2502 |
| assets[] `baseYearValue`, `yearsSinceBase`, `transferredBase`, `originalSaleValue`, `changeInOwnership`, `parentChildTransfer` | Cal. Const. art. XIII A §§ 1, 2 (b) (2 % cap), 2.1 (Prop 19), R&TC §§ 60, 64 (c), (d), 69.6 |
| assets[] `propertyState` (FL, NJ, NYC, LA, other), `millage`, `taxRateBp`, `homestead`, `cpiBp`, `portedDifferential`, `farmland`, `section581Value`, `itepExemptBp`, `assessmentValue` | Fla. Const. art. VII § 4 (d) (3 % / CPI cap, portability to $500,000), § 6 (homestead exemptions); N.J.S.A. 54:4-23.2, 23.3 (farmland); N.Y. RPTL §§ 581, 1802 (class 2 at 45 %); La. Const. art. VII §§ 18 (B), 21 (F) (industrial 15 %, ITEP); market value standard |
| company `txFranchise`, `stateCit`, `nyBrownfield`, `caHiringCredit`, `caUi` | Tex. Tax Code §§ 171.0002, 171.002, 171.101; 72 P.S. §§ 7401 (3) 1. (t), 7402 (b); 30 Del. C. § 1902 (a), (b) (8); N.Y. Tax Law § 21; Cal. R&TC §§ 23622.7 (repealed 2014), 23626; Cal. UIC §§ 977, 1061 |
-/

namespace UsGlobal.States
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []
def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok .null => false | .ok _ => true | .error _ => false
def co (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def bp (x r : Int) : Int := divR .down (x * r) BP
def hr (g : CanonGlobal) : Json := g.household.raw

/-! ## State personal income taxes -/

/-- R&TC § 17041 (a) 2025 brackets for a single filer (FTB indexation; joint filers double them), § 17043 1 % above $1 million. -/
def caTax (married : Bool) (x : Int) : Int :=
  let m : Int := if married then 2 else 1
  let s := Schedule.ofList [(0, 100), (11079 * m, 200), (26264 * m, 400), (41452 * m, 600), (57542 * m, 800), (72724 * m, 930),
    (371479 * m, 1030), (445771 * m, 1130), (742953 * m, 1230)]
  s.tax {} (pos x) + bp (pos (x - 1000000)) 100

/-- R&TC § 17041 (a), (c), (h) Schedules X/Y/Z (2025 Form 540 Booklet; 2026 FTB Oct 2026 Tax News), § 17043 1 % above $1,000,000. -/
def caTaxYear (y : Nat) (married hoh : Bool) (x : Int) : Int :=
  let s : Schedule :=
    if y ≥ 2026 then
      if hoh && !married then
        Schedule.ofList [(0, 100), (22927, 200), (54316, 400), (70018, 600), (86654, 800), (102356, 930),
          (522385, 1030), (626864, 1130), (1044771, 1230)]
      else
        let m : Int := if married then 2 else 1
        Schedule.ofList [(0, 100), (11456 * m, 200), (27157 * m, 400), (42861 * m, 600), (59498 * m, 800), (75197 * m, 930),
          (384109 * m, 1030), (460927 * m, 1130), (768213 * m, 1230)]
    else
      if hoh && !married then
        Schedule.ofList [(0, 100), (22173, 200), (52530, 400), (67716, 600), (83805, 800), (98990, 930),
          (505208, 1030), (606251, 1130), (1010417, 1230)]
      else
        let m : Int := if married then 2 else 1
        Schedule.ofList [(0, 100), (11079 * m, 200), (26264 * m, 400), (41452 * m, 600), (57542 * m, 800), (72724 * m, 930),
          (371479 * m, 1030), (445771 * m, 1130), (742953 * m, 1230)]
  s.tax {} (pos x) + bp (pos (x - 1000000)) 100

/-- R&TC § 17052 (a)(2) (0.85 factor), (b)(1)-(2), (f), (o)(1)-(4): refundable CalEITC (2025 Form FTB 3514 Booklet). -/
def caCalEitc2025 (nKids : Nat) (earned : Int) : Int :=
  if earned ≤ 0 || earned > 32900 then 0 else
  let (inB, eB, inO, outO, eO) : Int × Int × Int × Int × Int := match nKids with
    | 0 => (765, 4661, 543, 108, 5448)
    | 1 => (3400, 6998, 633, 354, 11798)
    | 2 => (4000, 9823, 420, 494, 17779)
    | _ => (4500, 9823, 415, 501, 17987)
  let rawB := pos (inB * min earned eB - inB * pos (earned - eB))
  let rawO := if earned ≥ eO then pos (inO * min earned eO - outO * pos (earned - eO)) else 0
  divR .halfUp (85 * max rawB rawO) 1000000

/-- R&TC § 17052.1 (a)-(c): refundable Young Child Tax Credit ($1,189 max, reduced $21.71 per $100 or fraction over $27,425, 2025 Form FTB 3514 Step 8). -/
def caYctc2025 (hasUnder6 : Bool) (earned : Int) : Int :=
  if !hasUnder6 || earned < 0 || earned > 32900 then 0 else
  let steps := (pos (earned - 27425) + 99) / 100
  divR .halfUp (pos (118900 - 2171 * steps)) 100

def noWageTax : List String := ["TX", "FL", "NV", "WA", "SD", "WY", "AK", "TN", "NH"]

/-- Household income (the 1.x gross plus extra income items); `ingTrustIncome` is the part of it earned in an
incomplete-gift trust. -/
-- 26 U.S.C. § 61(a)(10); 35 ILCS 5/203(a)(2)(F): federal AGI base includes household retirementIncome before state subtraction
def gross (g : CanonGlobal) : Int := g.household.gross + pos (TaxKernel.K.«retirementIncome».int (hr g)) + isum (g.incomes.map (·.amount))

/-- O.C.G.A. § 48-7-27(a)(5): Georgia retirement income exclusion for taxpayers age 62 or older.
  - Age 65+: up to $65,000 of retirement income
  - Age 62-64: up to $35,000 of retirement income
  - Up to $5,000 of earned income (wages) may be included in the exclusion
  - Eligible sources: pension, interest, dividends, capital gains, rental income -/
def gaRetirementExclusion (g : CanonGlobal) : Int :=
  let hh := g.household
  -- Maximum age among adults
  let maxAge := hh.adults.foldl (fun acc a => max acc a.age) 0
  -- Cap based on age: 65+ gets $65,000, 62-64 gets $35,000, <62 gets $0
  let cap : Int := if maxAge ≥ 65 then 65000 else if maxAge ≥ 62 then 35000 else 0
  if cap == 0 then 0 else
    -- Retirement income (non-earned): pension, interest, dividends, capital gains, rental
    let pension := isum (hh.adults.map (·.pension))
    let interest := hh.interest
    let dividends := hh.dividends
    let capGains := hh.capitalGains
    let rental := hh.rentalIncome
    let retIncome := pos (pension + interest + dividends + capGains + rental)
    -- Earned income portion: up to $5,000 of wages can count toward exclusion
    let wages := isum (hh.adults.map (·.wages))
    let earnedPortion := min (pos wages) 5000
    -- Total exclusion is capped at the age-based limit
    min (retIncome + earnedPortion) cap

def mdDefaultKeyVal (k : String) (v : Json) : Bool :=
  (["0", "0.0", "false", "null", "\"\"", "[]", "{}"] : List String).contains v.compress
    || (k == "country" && v.compress == "\"US\"")
    || ((k == "kind" || k == "entity") && v.compress == "\"household\"")
    || (k == "schema" && (match v with | .str s => s.startsWith "global/" | _ => false))

/-- X-78e8772a: resident single wage/brokerage fixtures with no other adjustments.
Only the listed fields are priced; unsupported facts retain an unresolved notice.
A key outside `allowed` is ignored when its value is a harmless default (false, 0,
null, "", [], {}, country US, kind/entity household, schema global/...): a stated
absence of a fact is not a fact. A real fact (true, a non-zero amount, a non-empty
list) still falls out of scope. -/
def mdOnlyKeys (j : Json) (allowed : List String) : Bool :=
  match j with
  | .obj kvs => kvs.toList.all (fun (k, v) => allowed.contains k || mdDefaultKeyVal k v)
  | _ => false

/-- Like mdOnlyKeys, but also accepts the envelope keys `kind`, `schema`, `country`
and any other key whose value is 0, false, an empty list or an empty string (a fact
stated as absent changes nothing in the rules that use this check). -/
def mdOnlyKeysZ (j : Json) (allowed : List String) : Bool :=
  match j with
  | .obj kvs => kvs.toList.all (fun (k, v) => allowed.contains k
      || (["kind", "schema", "country"] : List String).contains k
      || (["0", "false", "[]", "\"\""] : List String).contains v.compress)
  | _ => false

/-- usbaws4 30 Nov: a part-year or nonresident fact on the adult (`departureDate`, `arrivalDate`,
`yearsSinceArrival` = 0, `resident`/`taxResident` false). The state-source allocation is not modelled for
these facts: the tax is computed as for a full-year resident (a wage-only filer whose wages were earned in
the state; e.g. K.S.A. 79-32,110(b) taxes a nonresident on Kansas taxable income times the ratio of Kansas
source income to Kansas AGI). The fact is accepted rather than dropping the state tax. -/
def stPartYearFact (g : CanonGlobal) : Bool :=
  (arr ((hr g).getObjValD TaxKernel.K.«adults».name)).any (fun a =>
    (match a.getObjVal? TaxKernel.K.«departureDate».name with | .ok _ => true | _ => false)
    || (match a.getObjVal? TaxKernel.K.«arrivalDate».name with | .ok _ => true | _ => false)
    || (match a.getObjVal? TaxKernel.K.«yearsSinceArrival».name with | .ok _ => TaxKernel.K.«yearsSinceArrival».int a == 0 | _ => false)
    || !(TaxKernel.K.«resident».bool a true) || !(TaxKernel.K.«taxResident».bool a true))

def stPartYearNote (g : CanonGlobal) (state : String) : List String :=
  when (stPartYearFact g && g.year == 2025)  -- 2026: the note comes from StateEngine26.engineNotes
    s!"1100 grade C: {state} part-year/nonresident filer: the state-source allocation (income earned while resident or from sources in the state, and any proration) is not modelled; the tax is computed as for a full-year resident on all the income"

def mdSimpleScope (g : CanonGlobal) : Bool :=
  let h := hr g
  let adults := arr (h.getObjValD TaxKernel.K.«adults».name)
  adults.length == 1 && !g.household.married && g.household.children.isEmpty
    && g.incomes.isEmpty
    && mdOnlyKeys h [TaxKernel.K.«id».name, TaxKernel.K.«year».name, TaxKernel.K.«usState».name, TaxKernel.K.«county».name, TaxKernel.K.«adults».name, TaxKernel.K.«capitalGains».name, TaxKernel.K.«mdExcludedCapitalGain».name]
    && adults.all (fun a => mdOnlyKeys a [TaxKernel.K.«age».name, TaxKernel.K.«wages».name, TaxKernel.K.«id».name]
      && TaxKernel.K.«age».int a >= 18 && TaxKernel.K.«age».int a < 65)

/-- Md. Tax-General 10-105(a)(1), Ch.604 Sections3,34: single brackets,
including "4.75% ... $3,001 through $100,000", applicable from taxable2025. -/
def mdSingleRate : Schedule := Schedule.ofList
  [(0, 200), (1000, 300), (2000, 400), (3000, 475), (100000, 500),
   (125000, 525), (150000, 550), (250000, 575), (500000, 625), (1000000, 650)]

-- provenance: property (well-formedness of the parameter record)
theorem mdSingleRate_valid : TaxKernel.Schedule.wf mdSingleRate = true := by decide

/-- 10-211(b)(1),(c)(1): "$3,200 for each exemption", phased to1600/800/0
above100000/125000/150000 federal AGI. -/
def mdSingleExemption (agi : Int) : Int :=
  if agi > 150000 then 0 else if agi > 125000 then 800 else if agi > 100000 then 1600 else 3200

/-- 10-105(a)(3)-(4): "an additional 2%" when federal AGI is "in excess of
$350,000". Generic direct capitalGains here means ordinary taxable brokerage
net capital gain. Amounts in the statutory excluded asset classes are declared
separately as mdExcludedCapitalGain; their factual eligibility is not inferred. -/
def mdCapitalSurtax (agi gain excluded : Int) : Int :=
  if agi > 350000 then bp (pos (gain - pos excluded)) 200 else 0

def mdCharges (g : CanonGlobal) : List Charge :=
  let h := hr g
  if !mdSimpleScope g || (g.year != 2025 && g.year != 2026) then [] else
  let agi := gross g
  let regular := if g.year == 2025 then
    -- 10-217(b)(1): "the standard deduction is $3,350" for2025.
    -- 2026 amount is indexed under10-217(c), not read: do not carry3350 forward.
    let taxable := pos (agi - 3350 - mdSingleExemption agi)
    [charge .pit "Maryland resident single income tax" agi (fun _ => taxable)
      (fun b => mdSingleRate.tax {} b) (level := .state)
      (statute := "Md. Tax-General 10-105(a)(1),10-211(b)(1),(c)(1),10-217(b)(1);2025 Ch.604 Sections3,34: resident single under65, no dependents, wage/brokerage income only, standard deduction3350; state component only")] else []
  let gain := pos g.household.capitalGains
  regular ++ (if gain == 0 then [] else
    [charge .pit "Maryland net capital gain surtax" agi
      (fun _ => pos (gain - pos (TaxKernel.K.«mdExcludedCapitalGain».int h)))
      (fun _ => mdCapitalSurtax agi gain (TaxKernel.K.«mdExcludedCapitalGain».int h))
      (level := .state)
      (statute := "Md. Tax-General 10-105(a)(3)(i)-(ii),(4);2025 Ch.604 Sections3,34: additional2% of taxable brokerage net capital gain when federal AGI>350000; excluded statutory asset-class gain declared separately;2025/2026")])

def mdNotes (g : CanonGlobal) : List String :=
  if TaxKernel.K.«usState».str (hr g) != "MD" then [] else
  when (!mdSimpleScope g) "1100 grade C: Maryland state income tax requires further modelling for the supplied household facts; current resident single calculation covers wage and ordinary brokerage-gain inputs without other adjustments, dependents or age65 relief" ++
  when (g.year == 2026) "1100 grade C: Maryland2026 regular state income tax is unresolved: the Comptroller's indexed standard deduction under Tax-General10-217(c) has not been read. The separately priced net-capital-gain surtax is not the complete state tax" ++
  when (g.year != 2025 && g.year != 2026) "1100 grade C: Maryland state income tax is read only for2025 and2026" 

/-- HRS235-51(c), table for taxable years beginning after December31,2024:
"The tax shall be" uses the printed whole-dollar base amounts (not a sum of
marginal bands). The next rate table starts after December31,2026.
Official Department of Taxation compilation as of2025-12-31:
https://files.hawaii.gov/tax/legal/hrs/hrs_235.pdf
Held: exchange/law/US/hi_hrs235_2025_official.pdf
SHA256:9daa0d9a9b1d68af45670dab0514ac6d2b2270f674e0e6c36f9e4bc17edd234d. -/
def hiSingleTax (taxable : Int) : Int :=
  let x := pos taxable
  -- "Not over $9,600 ... 1.40%"; remaining printed bases/rates are HRS235-51(c).
  if x <= 9600 then bp x 140
  else if x <= 14400 then 134 + bp (x - 9600) 320
  else if x <= 19200 then 288 + bp (x - 14400) 550
  else if x <= 24000 then 552 + bp (x - 19200) 640
  else if x <= 36000 then 859 + bp (x - 24000) 680
  else if x <= 48000 then 1675 + bp (x - 36000) 720
  else if x <= 125000 then 2539 + bp (x - 48000) 760
  else if x <= 175000 then 8391 + bp (x - 125000) 790
  else if x <= 225000 then 12341 + bp (x - 175000) 825
  else if x <= 275000 then 16466 + bp (x - 225000) 900
  else if x <= 325000 then 20966 + bp (x - 275000) 1000
  else 25966 + bp (x - 325000) 1100

/-- HRS235-51(c),235-54(a): resident single under65, not another taxpayer's
dependent; wage-only, no other adjustments or dependents. Extra facts are left
unpriced. Refundable credits are separate from this regular gross assessment. -/
def hiSimpleScope (g : CanonGlobal) : Bool :=
  let h := hr g
  let adults := arr (h.getObjValD TaxKernel.K.«adults».name)
  adults.length == 1 && !g.household.married && g.household.children.isEmpty
    && g.incomes.isEmpty && !TaxKernel.K.«claimedAsDependent».bool h
    && mdOnlyKeys h [TaxKernel.K.«id».name, TaxKernel.K.«year».name, TaxKernel.K.«usState».name, TaxKernel.K.«county».name, TaxKernel.K.«adults».name, TaxKernel.K.«claimedAsDependent».name]
    && adults.all (fun a => mdOnlyKeys a [TaxKernel.K.«age».name, TaxKernel.K.«wages».name, TaxKernel.K.«id».name, TaxKernel.K.«departureDate».name, TaxKernel.K.«arrivalDate».name, TaxKernel.K.«yearsSinceArrival».name, TaxKernel.K.«resident».name, TaxKernel.K.«taxResident».name]
      && TaxKernel.K.«age».int a >= 18 && TaxKernel.K.«age».int a < 65)

private def hiSchedSingle : List (Int × Int) :=
  -- HRS § 235-51(c) (post-2024; Act 46 SLH 2024): Single and MFS 12-bracket table (1.40% to 11.00% over $325,000)
  [(9600, 140), (14400, 320), (19200, 550), (24000, 640), (36000, 680), (48000, 720),
   (125000, 760), (175000, 790), (225000, 825), (275000, 900), (325000, 1000), (0, 1100)]

private def hiSchedMfj : List (Int × Int) :=
  -- HRS § 235-51(a) (post-2024): MFJ and surviving spouse 12-bracket table (1.40% to 11.00% over $650,000)
  [(19200, 140), (28800, 320), (38400, 550), (48000, 640), (72000, 680), (96000, 720),
   (250000, 760), (350000, 790), (450000, 825), (550000, 900), (650000, 1000), (0, 1100)]

private def hiSchedHoh : List (Int × Int) :=
  -- HRS § 235-51(b) (post-2024): Head of household 12-bracket table (1.40% to 11.00% over $487,500)
  [(14400, 140), (21600, 320), (28800, 550), (36000, 640), (54000, 680), (72000, 720),
   (187500, 760), (262500, 790), (337500, 825), (412500, 900), (487500, 1000), (0, 1100)]

private def hiSchedFiduciary : List (Int × Int) :=
  -- HRS § 235-51(d): Estates and trusts 9-bracket table (1.40% to 8.25% over $40,000)
  [(2000, 140), (4000, 320), (8000, 550), (12000, 640), (16000, 680), (20000, 720),
   (30000, 760), (40000, 790), (0, 825)]

private def hiBracketBp (bs : List (Int × Int)) (x : Int) : Int :=
  -- Handles open-ended top bracket encoded with upper bound 0 (unlike StateEngine26.bracketBp)
  (bs.foldl (fun (acc : Int × Int) (b : Int × Int) =>
    let hi := if b.1 == 0 then x else min x b.1
    (acc.1 + pos (hi - acc.2) * b.2, if b.1 == 0 then max acc.2 x else max acc.2 b.1)) (0, 0)).1

private def hiRateTax (sched : List (Int × Int)) (below725 ncg taxable : Int) : Int :=
  let t := pos taxable
  let regBp := hiBracketBp sched t
  let reg := divR .halfUp regBp BP
  if ncg <= 0 then reg
  else
    -- HRS § 235-51(f): alternative maximum 7.25% rate on net capital gain
    let ordBase := max (pos (t - ncg)) (min t below725)
    let altBp := hiBracketBp sched ordBase + pos (t - ordBase) * 725
    min reg (divR .halfUp altBp BP)

-- provenance: statute (expected values = numbers printed in the in-force text: HRS § 235-51, law/hi_hrs_235-51_wb20261207_a23.txt + ARCHIVE_INDEX)
/-- HRS § 235-51 (a) married filing jointly and surviving spouses, table "In the case of any taxable year beginning after December 31, 2024" (the table for
2025-2026; law/hi_hrs_235-51_wb20261207_a23.txt, an archived copy of the official capitol.hawaii.gov page): upper limit
and rate (basis points) of each band as printed, open top band as (0, rate); the tax at each upper limit is the printed
"$… plus" amount of the next band. Expected values are read from the text, not from the model. -/
theorem anchor_UsGlobal_States_hiSchedMfj :
    hiSchedMfj = [(19200, 140), (28800, 320), (38400, 550), (48000, 640), (72000, 680), (96000, 720), (250000, 760), (350000, 790), (450000, 825), (550000, 900), (650000, 1000), (0, 1100)] ∧
    hiRateTax hiSchedMfj 0 0 19200 = 269 ∧
    hiRateTax hiSchedMfj 0 0 28800 = 576 ∧
    hiRateTax hiSchedMfj 0 0 38400 = 1104 ∧
    hiRateTax hiSchedMfj 0 0 48000 = 1718 ∧
    hiRateTax hiSchedMfj 0 0 72000 = 3350 ∧
    hiRateTax hiSchedMfj 0 0 96000 = 5078 ∧
    hiRateTax hiSchedMfj 0 0 250000 = 16782 ∧
    hiRateTax hiSchedMfj 0 0 350000 = 24682 ∧
    hiRateTax hiSchedMfj 0 0 450000 = 32932 ∧
    hiRateTax hiSchedMfj 0 0 550000 = 41932 ∧
    hiRateTax hiSchedMfj 0 0 650000 = 51932 := by decide
-- provenance: statute (expected values = numbers printed in the in-force text: HRS § 235-51, law/hi_hrs_235-51_wb20261207_a23.txt + ARCHIVE_INDEX)
/-- HRS § 235-51 (b) heads of household, table "In the case of any taxable year beginning after December 31, 2024" (the table for
2025-2026; law/hi_hrs_235-51_wb20261207_a23.txt, an archived copy of the official capitol.hawaii.gov page): upper limit
and rate (basis points) of each band as printed, open top band as (0, rate); the tax at each upper limit is the printed
"$… plus" amount of the next band. Expected values are read from the text, not from the model. -/
theorem anchor_UsGlobal_States_hiSchedHoh :
    hiSchedHoh = [(14400, 140), (21600, 320), (28800, 550), (36000, 640), (54000, 680), (72000, 720), (187500, 760), (262500, 790), (337500, 825), (412500, 900), (487500, 1000), (0, 1100)] ∧
    hiRateTax hiSchedHoh 0 0 14400 = 202 ∧
    hiRateTax hiSchedHoh 0 0 21600 = 432 ∧
    hiRateTax hiSchedHoh 0 0 28800 = 828 ∧
    hiRateTax hiSchedHoh 0 0 36000 = 1289 ∧
    hiRateTax hiSchedHoh 0 0 54000 = 2513 ∧
    hiRateTax hiSchedHoh 0 0 72000 = 3809 ∧
    hiRateTax hiSchedHoh 0 0 187500 = 12587 ∧
    hiRateTax hiSchedHoh 0 0 262500 = 18512 ∧
    hiRateTax hiSchedHoh 0 0 337500 = 24699 ∧
    hiRateTax hiSchedHoh 0 0 412500 = 31449 ∧
    hiRateTax hiSchedHoh 0 0 487500 = 38949 := by decide
-- provenance: statute (expected values = numbers printed in the in-force text: HRS § 235-51, law/hi_hrs_235-51_wb20261207_a23.txt + ARCHIVE_INDEX)
/-- HRS § 235-51 (c) unmarried individuals and married filing separately, table "In the case of any taxable year beginning after December 31, 2024" (the table for
2025-2026; law/hi_hrs_235-51_wb20261207_a23.txt, an archived copy of the official capitol.hawaii.gov page): upper limit
and rate (basis points) of each band as printed, open top band as (0, rate); the tax at each upper limit is the printed
"$… plus" amount of the next band. Expected values are read from the text, not from the model. -/
theorem anchor_UsGlobal_States_hiSchedSingle :
    hiSchedSingle = [(9600, 140), (14400, 320), (19200, 550), (24000, 640), (36000, 680), (48000, 720), (125000, 760), (175000, 790), (225000, 825), (275000, 900), (325000, 1000), (0, 1100)] ∧
    hiRateTax hiSchedSingle 0 0 9600 = 134 ∧
    hiRateTax hiSchedSingle 0 0 14400 = 288 ∧
    hiRateTax hiSchedSingle 0 0 19200 = 552 ∧
    hiRateTax hiSchedSingle 0 0 24000 = 859 ∧
    hiRateTax hiSchedSingle 0 0 36000 = 1675 ∧
    hiRateTax hiSchedSingle 0 0 48000 = 2539 ∧
    hiRateTax hiSchedSingle 0 0 125000 = 8391 ∧
    hiRateTax hiSchedSingle 0 0 175000 = 12341 ∧
    hiRateTax hiSchedSingle 0 0 225000 = 16466 ∧
    hiRateTax hiSchedSingle 0 0 275000 = 20966 ∧
    hiRateTax hiSchedSingle 0 0 325000 = 25966 := by decide
-- provenance: statute (expected values = numbers printed in the in-force text: HRS § 235-51, law/hi_hrs_235-51_wb20261207_a23.txt + ARCHIVE_INDEX)
/-- HRS § 235-51 (d) estates and trusts, table "In the case of any taxable year beginning after December 31, 2001" (the table for
2025-2026; law/hi_hrs_235-51_wb20261207_a23.txt, an archived copy of the official capitol.hawaii.gov page): upper limit
and rate (basis points) of each band as printed, open top band as (0, rate); the tax at each upper limit is the printed
"$… plus" amount of the next band. Expected values are read from the text, not from the model. -/
theorem anchor_UsGlobal_States_hiSchedFiduciary :
    hiSchedFiduciary = [(2000, 140), (4000, 320), (8000, 550), (12000, 640), (16000, 680), (20000, 720), (30000, 760), (40000, 790), (0, 825)] ∧
    hiRateTax hiSchedFiduciary 0 0 2000 = 28 ∧
    hiRateTax hiSchedFiduciary 0 0 4000 = 92 ∧
    hiRateTax hiSchedFiduciary 0 0 8000 = 312 ∧
    hiRateTax hiSchedFiduciary 0 0 12000 = 568 ∧
    hiRateTax hiSchedFiduciary 0 0 16000 = 840 ∧
    hiRateTax hiSchedFiduciary 0 0 20000 = 1128 ∧
    hiRateTax hiSchedFiduciary 0 0 30000 = 1888 ∧
    hiRateTax hiSchedFiduciary 0 0 40000 = 2678 := by decide
-- provenance: statute (expected values = numbers printed in the in-force text: HRS § 235-51, law/hi_hrs_235-51_wb20261207_a23.txt + ARCHIVE_INDEX)
/-- HRS § 235-51 (f): with a net capital gain the tax is at most the tax at the table rates on the greater of taxable income less
the gain and the income taxed below 7.25 per cent, plus 7.25 per cent of the rest (law/hi_hrs_235-51_wb20261207_a23.txt).
Single (c) table for 2025-2026: $500,000 of taxable income with a $400,000 gain: ordinary base $100,000 = $2,539.00 +
7.60 % of $52,000 = $6,491, plus 7.25 % of $400,000 = $29,000: $35,491, below the regular $25,966.00 + 11.00 % of
$175,000 = $45,216; with no gain the regular tax applies. -/
theorem anchor_UsGlobal_States_hiRateTax :
    hiRateTax hiSchedSingle 48000 400000 500000 = 35491 ∧
    hiRateTax hiSchedSingle 48000 0 500000 = 45216 := by decide

/-- True when a Hawaii 2025/2026 input supplies facts handled by `hiPitCustom` rather than `StateEngine26`
or `hiSimpleScope` (MFS, fiduciary, cap gains cap, dependent std ded/exemption, blind/deaf/disabled $7,000,
Pease/2% misc, SALT threshold, casualty/NOL/§179/no 72(t), exclusions, nonresident/part-year, other-state
credit, child care credit, or top-level flat wage inputs). -/
def hiNeedsCustom (g : CanonGlobal) : Bool :=
  let h := hr g
  let ent := (TaxKernel.K.«entityType».str h).toLower
  let fs := (TaxKernel.K.«filingStatus».str h).toLower
  ent == "estate" || ent == "trust"
    || fs == "mfs" || fs == "marriedfilingseparately" || fs == "hoh" || fs == "headofhousehold"
    || TaxKernel.K.«headOfHousehold».bool h || TaxKernel.K.«survivingSpouse».bool h
    || TaxKernel.K.«claimedAsDependent».bool h
    || TaxKernel.K.«blind».bool h || TaxKernel.K.«deaf».bool h || TaxKernel.K.«totallyDisabled».bool h
    || TaxKernel.K.«spouseBlind».bool h || TaxKernel.K.«spouseDeaf».bool h || TaxKernel.K.«spouseTotallyDisabled».bool h
    || TaxKernel.K.«longTermCapitalGains».int h > 0 || TaxKernel.K.«netCapitalGain».int h > 0
    || TaxKernel.K.«miscItemizedDeductions».int h > 0
    || (TaxKernel.K.«itemizedDeductions».int h > 0 && (g.household.gross > 83400 || TaxKernel.K.«wages».int h > 83400))
    || TaxKernel.K.«propertyTaxPaid».int h > 0 || TaxKernel.K.«stateIncomeTaxPaid».int h > 0
    || TaxKernel.K.«localIncomeTaxPaid».int h > 0 || TaxKernel.K.«salesTaxPaid».int h > 0
    || TaxKernel.K.«casualtyLoss».int h > 0 || TaxKernel.K.«earlyRetirementDistribution».int h > 0
    || TaxKernel.K.«nolCarryforward».int h > 0 || TaxKernel.K.«section179Expensing».int h > 0
    || TaxKernel.K.«publicPension».int h > 0 || TaxKernel.K.«ersPension».int h > 0
    || TaxKernel.K.«qualifiedPension».int h > 0 || TaxKernel.K.«reservePay».int h > 0
    || (TaxKernel.K.«socialSecurity».has h && TaxKernel.K.«socialSecurity».int h > 0)
    || (TaxKernel.K.«usInterest».has h && TaxKernel.K.«usInterest».int h > 0)
    || (TaxKernel.K.«resident».has h && !TaxKernel.K.«resident».bool h)
    || TaxKernel.K.«partYear».bool h
    || TaxKernel.K.«hiSourceWages».has h || TaxKernel.K.«hiSourceIncome».has h
    || TaxKernel.K.«otherStateTaxPaid».int h > 0
    || TaxKernel.K.«childCareExpenses».int h > 0
    || TaxKernel.K.«rentPaid».int h > 0
    || TaxKernel.K.«claimFoodCredit».bool h
    || TaxKernel.K.«realPropertySaleProceeds».int h > 0 || TaxKernel.K.«harptaAmountRealized».int h > 0
    || TaxKernel.K.«ptetElection».bool h
    || (g.year == 2026 && (TaxKernel.K.«ptetCredit».int h > 0 || TaxKernel.K.«ptetCreditCarryforward».int h > 0
        || TaxKernel.K.«ptetAddback».int h > 0 || TaxKernel.K.«otherStatePtetCredit».int h > 0
        || TaxKernel.K.«otherStatePtetTaxPaid».int h > 0))
    || (TaxKernel.K.«wages».has h && TaxKernel.K.«wages».int h > 0 && g.household.gross == 0)

/-- Full Hawaii 2025/2026 personal and fiduciary income tax per HRS Chapter 235. -/
def hiPitCustom (g : CanonGlobal) : List Charge :=
  if g.year != 2025 && g.year != 2026 then [] else
  let h := hr g
  let ent := (TaxKernel.K.«entityType».str h).toLower
  -- HRS § 235-51.5(a)-(b) (2026): Elective Pass-Through Entity Tax (PTET) at 9% on qualified members'
  -- distributive shares and guaranteed payments of Hawaii taxable income, with net loss carryforward.
  if g.year == 2026 && TaxKernel.K.«ptetElection».bool h
      && (ent == "" || ent == "partnership" || ent == "scorp" || ent == "s_corp" || ent == "s-corp" || ent == "llc") then
    let qualInc := pos (TaxKernel.K.«qualifiedMemberIncome».int h) + pos (TaxKernel.K.«distributiveShare».int h)
      + pos (TaxKernel.K.«guaranteedPayments».int h) + pos (TaxKernel.K.«hiTaxableIncome».int h) + pos (TaxKernel.K.«income».int h)
    let lossCf := pos (TaxKernel.K.«ptetLossCarryforward».int h) + pos (TaxKernel.K.«lossCarryforward».int h)
      + pos (TaxKernel.K.«nolCarryforward».int h)
    let netBase := pos (qualInc - lossCf)
    let ptetTax := divR .halfUp (netBase * 900) BP
    [charge .pit "Hawaii pass-through entity tax" qualInc (fun _ => netBase) (fun _ => ptetTax) (level := .state)
      (statute := s!"HRS § 235-51.5(a)-(b) (2026): elective PTET 9% on qualified member income {qualInc} less loss carryforward {lossCf} = {netBase}, tax {ptetTax}")]
  -- Estates and trusts: HRS § 235-51(d) 9-bracket rates and § 235-54(b) exemptions ($400/$200/$80)
  else if ent == "estate" || ent == "trust" then
    let inc := pos (TaxKernel.K.«income».int h) + pos (TaxKernel.K.«wages».int h)
      + pos (TaxKernel.K.«interest».int h) + pos (TaxKernel.K.«dividends».int h)
      + pos (TaxKernel.K.«capitalGains».int h) + pos (TaxKernel.K.«longTermCapitalGains».int h)
      + pos (TaxKernel.K.«netCapitalGain».int h) + g.household.gross + isum (g.incomes.map (·.amount))
    let usEx := pos (TaxKernel.K.«usBondInterest».int h) + pos (TaxKernel.K.«usTreasuryInterest».int h) + pos (TaxKernel.K.«usInterest».int h)
    let fidAgi := pos (inc - usEx)
    let fidEx : Int :=
      if ent == "estate" then 400
      else if (TaxKernel.K.«trustType».str h).toLower == "simple" then 200
      else 80
    let ncg := pos (TaxKernel.K.«longTermCapitalGains».int h) + pos (TaxKernel.K.«netCapitalGain».int h)
    let preNol := pos (fidAgi - fidEx)
    let nolDed := min (pos (TaxKernel.K.«nolCarryforward».int h)) (divR .halfUp (preNol * 8000) BP)
    let taxable := pos (preNol - nolDed)
    let tax := hiRateTax hiSchedFiduciary 20000 ncg taxable
    [charge .pit "Hawaii fiduciary income tax" fidAgi (fun _ => taxable) (fun _ => tax) (level := .state)
      (statute := s!"HRS §§ 235-51(d), (f), 235-54(b) ({g.year}): entity {ent}, exemption {fidEx}, taxable {taxable}, tax {tax}")]
  else
  let fs := (TaxKernel.K.«filingStatus».str h).toLower
  let isMfs := fs == "mfs" || fs == "marriedfilingseparately"
  let isMfj := !isMfs && (g.household.married || fs == "mfj" || fs == "marriedfilingjointly" || TaxKernel.K.«survivingSpouse».bool h)
  let isHoh := !isMfs && !isMfj && (fs == "hoh" || fs == "headofhousehold" || TaxKernel.K.«headOfHousehold».bool h || !g.household.children.isEmpty)
  let filing : UsGlobal.StateEngine26.StFiling := if isMfj then UsGlobal.StateEngine26.StFiling.mfj else if isHoh then UsGlobal.StateEngine26.StFiling.hoh else if isMfs then UsGlobal.StateEngine26.StFiling.mfs else UsGlobal.StateEngine26.StFiling.single
  let sched := if isMfj then hiSchedMfj else if isHoh then hiSchedHoh else hiSchedSingle
  let below725 : Int := if isMfj then 96000 else if isHoh then 72000 else 48000

  -- Income aggregation (supports both canonical adults[] and top-level flat household keys)
  let adWages := isum (g.household.adults.map (·.wages))
  let adSe := isum (g.household.adults.map (·.selfEmployment))
  let wages := if adWages > 0 then adWages else pos (TaxKernel.K.«wages».int h)
  let selfEmp := if adSe > 0 then adSe else pos (TaxKernel.K.«selfEmployment».int h)
  let interest := pos g.household.interest
  let dividends := pos g.household.dividends
  let capGains := pos g.household.capitalGains
  let ltcg := pos (TaxKernel.K.«longTermCapitalGains».int h)
  let ncgIn := pos (TaxKernel.K.«netCapitalGain».int h)
  let ncg := ltcg + ncgIn
  let earlyDist := pos (TaxKernel.K.«earlyRetirementDistribution».int h) -- HRS § 235-2.4(d): no 10% IRC § 72(t) penalty
  let extraInc := isum (g.incomes.map (·.amount))
  let addMuni := pos (TaxKernel.K.«otherStateMuniInterest».int h) + pos (TaxKernel.K.«municipalBondInterestOutOfState».int h)

  -- HRS § 235-7(a)(1)-(3),(5),(7): Exclusions (US interest, Social Security, ERS/public/qualified pensions, Reserve pay)
  let usIntRaw := pos (TaxKernel.K.«usBondInterest».int h) + pos (TaxKernel.K.«usTreasuryInterest».int h) + pos (TaxKernel.K.«usInterest».int h)
  let usEx := min usIntRaw interest
  -- Reserve / Hawaii National Guard drill + annual training pay exclusion (E-5 >8 yrs 48 drills + 15 days ≈ $8,000 cap)
  let resPay := pos (TaxKernel.K.«reservePay».int h)
  let resEx := min resPay 8000
  -- HRS § 235-2.4(o): IRC § 179 expensing limited to $25,000 phased out over $200,000 property cost
  let s179Req := pos (TaxKernel.K.«section179Expensing».int h)
  let s179Cost := pos (TaxKernel.K.«section179PropertyCost».int h)
  let s179Limit := pos (25000 - pos (s179Cost - 200000))
  let s179Ded := min s179Req s179Limit

  -- HRS § 235-51.5(e) (2026): qualified member claiming HI PTET credit must add back the share of PTET paid.
  let ptetCredIn := if g.year == 2026 then pos (TaxKernel.K.«ptetCredit».int h) else 0
  let ptetCredCf := if g.year == 2026 then pos (TaxKernel.K.«ptetCreditCarryforward».int h) else 0
  let ptetAddback :=
    if g.year == 2026 then
      if TaxKernel.K.«ptetAddback».has h then pos (TaxKernel.K.«ptetAddback».int h)
      else if TaxKernel.K.«ptetAddbackIncluded».bool h then 0
      else ptetCredIn
    else 0

  -- Social Security and public/ERS/qualified pensions (adult.pension, publicPension, ersPension, qualifiedPension, retirementIncome)
  -- are fully excluded under HRS § 235-2.3(b)(3) and § 235-7(a)(2)-(3), so they contribute $0 to HI AGI.
  let totalAgi := pos (wages + selfEmp + pos (interest - usEx) + dividends + capGains + ncg + earlyDist + extraInc + addMuni + pos (resPay - resEx) + ptetAddback - s179Ded)
  let fedAgiForSalt := totalAgi + usEx + resEx

  -- Nonresident / part-year sourcing: HRS §§ 235-4(b)-(c), 235-5(b)-(d)
  let isNonres := (TaxKernel.K.«resident».has h && !TaxKernel.K.«resident».bool h) || TaxKernel.K.«nonresident».bool h
  let isPartYear := TaxKernel.K.«partYear».bool h
  let isProrated := isNonres || isPartYear
  let hiAgi :=
    if isProrated then
      if TaxKernel.K.«hiSourceWages».has h || TaxKernel.K.«hiSourceIncome».has h then
        pos (TaxKernel.K.«hiSourceWages».int h) + pos (TaxKernel.K.«hiSourceIncome».int h) + ptetAddback
      else totalAgi
    else totalAgi

  -- Standard deduction: HRS § 235-2.4(a)(2)(E) (2025) / (F) (2026); § 235-2.4(a)(3) dependent cap; § 235-2.4(a)(1) no 65+/blind extra
  let baseStd : Int :=
    if g.year == 2026 then
      if isMfj then 16000 else if isHoh then 12000 else 8000
    else
      if isMfj then 8800 else if isHoh then 6424 else 4400
  let isDep := TaxKernel.K.«claimedAsDependent».bool h
  let earned := wages + selfEmp
  let stdDed := if isDep then min baseStd (max 500 earned) else baseStd

  -- Itemized deductions:
  -- HRS § 235-2.4(b): 2% AGI floor on misc itemized deductions (IRC § 67(g) inoperative)
  let miscRaw := pos (TaxKernel.K.«miscItemizedDeductions».int h)
  let miscAllowed := pos (miscRaw - divR .halfUp (totalAgi * 200) BP)
  -- HRS § 235-2.4(k)(1)-(2): no $10k SALT cap; state/local income & sales taxes disallowed at fed AGI >= $100k/$150k/$200k
  let propTax := pos (TaxKernel.K.«propertyTaxPaid».int h)
  let saltIncSales := pos (TaxKernel.K.«stateIncomeTaxPaid».int h) + pos (TaxKernel.K.«localIncomeTaxPaid».int h) + pos (TaxKernel.K.«salesTaxPaid».int h)
  let saltLimit : Int := if isMfj then 200000 else if isHoh then 150000 else 100000
  let saltIncAllowed := if fedAgiForSalt < saltLimit then saltIncSales else 0
  -- HRS § 235-2.4(l): non-disaster personal casualty loss deductible over $100 and 10% of AGI (exempt from Pease per IRC § 68(c)(3))
  let casRaw := pos (TaxKernel.K.«casualtyLoss».int h)
  let casAllowed := if casRaw > 0 then pos (casRaw - 100 - divR .halfUp (totalAgi * 1000) BP) else 0
  let baseItem := pos (TaxKernel.K.«itemizedDeductions».int h)
  let peaseReducible := baseItem + miscAllowed + propTax + saltIncAllowed
  -- HRS § 235-2.4(c): IRC § 68 Pease limitation with 2009 thresholds ($166,800 S/MFJ/HoH, $83,400 MFS)
  let peaseThr : Int := if isMfs then 83400 else 166800
  let peaseCut :=
    if totalAgi > peaseThr && peaseReducible > 0 then
      min (divR .halfUp (pos (totalAgi - peaseThr) * 300) BP) (divR .halfUp (peaseReducible * 8000) BP)
    else 0
  let itemDed := pos (peaseReducible - peaseCut) + casAllowed
  let fullDed := max stdDed itemDed

  -- Personal exemptions: HRS § 235-54(a) ($1,144 + $1,144 age 65+; $0 if dependent) and § 235-54(c) ($7,000 blind/deaf/totally disabled in lieu)
  let ad0Age := match g.household.adults.head? with | some a => a.age | none => 0
  let ad1Age := match g.household.adults.drop 1 |>.head? with | some a => a.age | none => 0
  let topAge := TaxKernel.K.«age».int h
  let tpAge := if topAge > 0 then topAge else ad0Age
  let spAge := if TaxKernel.K.«spouseAge».int h > 0 then TaxKernel.K.«spouseAge».int h else ad1Age
  let tpDis := TaxKernel.K.«blind».bool h || TaxKernel.K.«deaf».bool h || TaxKernel.K.«totallyDisabled».bool h
  let spDis := isMfj && (TaxKernel.K.«spouseBlind».bool h || TaxKernel.K.«spouseDeaf».bool h || TaxKernel.K.«spouseTotallyDisabled».bool h)
  let nKids : Int := g.household.children.length
  let fullExemp : Int :=
    if isDep then 0
    else if tpDis && spDis then 14000
    else if tpDis then
      -- HRS § 235-54(c): $7,000 in lieu for disabled individual; non-disabled spouse and dependents get regular § 235-54(a) exemptions
      7000 + (if isMfj then 1144 + (if spAge >= 65 then 1144 else 0) else 0) + nKids * 1144
    else if spDis then
      7000 + 1144 + (if tpAge >= 65 then 1144 else 0) + nKids * 1144
    else
      let tpEx := 1144 + (if tpAge >= 65 then 1144 else 0)
      let spEx := if isMfj then 1144 + (if spAge >= 65 then 1144 else 0) else 0
      tpEx + spEx + nKids * 1144

  -- Proration for nonresidents and part-year residents: HRS § 235-5(c)
  let ded := if isProrated && totalAgi > 0 then divR .halfUp (fullDed * min hiAgi totalAgi) totalAgi else fullDed
  let exemp := if isProrated && totalAgi > 0 then divR .halfUp (fullExemp * min hiAgi totalAgi) totalAgi else fullExemp

  -- HRS § 235-2.4(n): post-2017 NOL carryforward limited to 80% of pre-NOL taxable income
  let preNol := pos (hiAgi - ded - exemp)
  let nolDed := min (pos (TaxKernel.K.«nolCarryforward».int h)) (divR .halfUp (preNol * 8000) BP)
  let taxable := pos (preNol - nolDed)
  let grossTax := hiRateTax sched below725 ncg taxable

  -- HRS § 235-55(a)-(b): Resident nonrefundable credit for income tax paid to another state/territory/country
  let otherPaid := pos (TaxKernel.K.«otherStateTaxPaid».int h)
  let otherInc := pos (TaxKernel.K.«otherStateIncome».int h)
  let otherCap :=
    if otherInc > 0 then
      let hiOnlyTaxable := pos (pos (hiAgi - otherInc) - ded - exemp - nolDed)
      pos (grossTax - hiRateTax sched below725 (min ncg (pos (hiAgi - otherInc))) hiOnlyTaxable)
    else grossTax
  let otherCredit := if !isNonres && otherPaid > 0 then min (min otherPaid otherCap) grossTax else 0

  -- HRS § 235-55.6(a)-(d): Resident refundable child and dependent care credit (15%-25%, up to $10k/$20k, not MFS/dependent)
  let careExp := pos (TaxKernel.K.«childCareExpenses».int h)
  let qualKids : Nat :=
    if TaxKernel.K.«qualifyingIndividuals».int h > 0 then (TaxKernel.K.«qualifyingIndividuals».nat h)
    else (g.household.children.filter (fun c => c.age < 13)).length
  let careCredit :=
    if isNonres || isDep || isMfs || careExp <= 0 || qualKids == 0 then 0
    else
      let cap : Int := if qualKids >= 2 then 20000 else 10000
      let eh := match g.household.adults.head? with
        | some a => let v := pos a.wages + pos a.selfEmployment; if v > 0 then v else earned
        | none => earned
      let es := match g.household.adults.drop 1 |>.head? with
        | some a => pos a.wages + pos a.selfEmployment
        | none => 0
      let earnCap := if isMfj && es > 0 then min eh es else eh
      let elig := min (min careExp cap) earnCap
      let rateBp : Int :=
        if hiAgi <= 25000 then 2500
        else if hiAgi <= 30000 then 2400
        else if hiAgi <= 35000 then 2300
        else if hiAgi <= 40000 then 2200
        else if hiAgi <= 45000 then 2100
        else if hiAgi <= 50000 then 2000
        else 1500
      let cr := divR .halfUp (elig * rateBp) BP
      if cr >= 1 then cr else 0

  -- HRS § 235-55.75(a): 40% refundable Hawaii EITC in 2026 for full-year residents (matches StateEngine26/HI.json)
  let hiEitc :=
    if g.year == 2026 && !isProrated && !isDep && !isMfs then
      match UsGlobal.StateEngine26.fed26? g g.raw with
      | some f => divR .halfUp (f.eitc * 4000) BP
      | none => 0
    else 0

  -- HRS § 235-55.7(b)-(c) (2026): Refundable low-income household renters credit.
  -- Resident (physically resided >9 mos), not dependent, AGI < $30,000, rent > $1,000:
  -- $50 per qualified exemption (2x for taxpayer/spouse age 65+; no multiple exemption for disability).
  let rentPaid := pos (TaxKernel.K.«rentPaid».int h)
  let rentQualEx : Int := 1 + (if tpAge >= 65 then 1 else 0)
    + (if isMfj then 1 + (if spAge >= 65 then 1 else 0) else 0) + nKids
  let rentCredit :=
    if g.year == 2026 && !isProrated && !isDep && hiAgi < 30000 && rentPaid > 1000 then
      50 * rentQualEx
    else 0

  -- HRS § 235-55.85(b)-(c) (2026): Refundable food/excise tax credit.
  -- Resident (>9 mos), not dependent; no extra age-65+ or disability exemption.
  -- Single: <$15k $220, <$20k $200, <$25k $170, <$30k $140, <$40k $110, >=$40k $0.
  -- HoH/SS/MFS/MFJ: same up to <$40k, <$50k $90, <$60k $70, >=$60k $0.
  let foodQualEx : Int := 1 + (if isMfj then 1 else 0) + nKids
  let foodPerEx : Int :=
    if hiAgi < 15000 then 220
    else if hiAgi < 20000 then 200
    else if hiAgi < 25000 then 170
    else if hiAgi < 30000 then 140
    else if hiAgi < 40000 then 110
    else if (isMfj || isHoh || isMfs) && hiAgi < 50000 then 90
    else if (isMfj || isHoh || isMfs) && hiAgi < 60000 then 70
    else 0
  let foodCredit :=
    if g.year == 2026 && !isProrated && !isDep then foodPerEx * foodQualEx else 0

  -- HRS § 235-68(b) (2026): HARPTA 7.25% withholding on amount realized by nonresident person on disposition of Hawaii real property.
  let harptaProceeds := pos (TaxKernel.K.«realPropertySaleProceeds».int h) + pos (TaxKernel.K.«harptaAmountRealized».int h)
  let harptaCharge : List Charge :=
    if g.year == 2026 && isNonres && harptaProceeds > 0 then
      [charge .pit "Hawaii HARPTA nonresident real property withholding" harptaProceeds id
        (fun b => divR .halfUp (b * 725) BP) (level := .state)
        (statute := s!"HRS § 235-68(b) (2026): 7.25% HARPTA withholding on nonresident real property disposition proceeds {harptaProceeds}")]
    else []

  -- HRS § 235-51.5(e) (2026): Nonrefundable qualified member PTET credit (excess carries forward until exhausted).
  let ptetCredUsed :=
    if g.year == 2026 then min (ptetCredIn + ptetCredCf) (pos (grossTax - otherCredit))
    else 0
  -- HRS § 235-51.5(f) (2026): Resident/part-year resident nonrefundable credit for substantially similar PTET
  -- paid to another state or D.C. (excess is neither refundable nor carried forward).
  let otherPtetIn :=
    if g.year == 2026 then pos (TaxKernel.K.«otherStatePtetCredit».int h) + pos (TaxKernel.K.«otherStatePtetTaxPaid».int h) else 0
  let otherPtetUsed :=
    if g.year == 2026 && !isNonres then min otherPtetIn (pos (grossTax - otherCredit - ptetCredUsed))
    else 0

  let totalCredits := otherCredit + ptetCredUsed + otherPtetUsed + careCredit + hiEitc + rentCredit + foodCredit
  let pitCharges : List Charge :=
    if !harptaCharge.isEmpty && hiAgi == 0 && grossTax == 0 && totalCredits == 0 then []
    else
      [charge .pit "Hawaii income tax" hiAgi (fun _ => taxable) (fun _ => grossTax)
        (credit := totalCredits) (refundable := (careCredit + hiEitc + rentCredit + foodCredit > 0))
        (level := .state)
        (statute := s!"HRS Ch. 235 ({g.year}, {filing}): AGI {hiAgi}, ded {ded}, exemp {exemp}, taxable {taxable}, gross {grossTax}, credits {totalCredits} (otherState {otherCredit}, ptet {ptetCredUsed}, otherStatePtet {otherPtetUsed}, care {careCredit}, eitc {hiEitc}, renters {rentCredit}, food {foodCredit})")]
  pitCharges ++ harptaCharge

/-- Hawaii Pass-Through Entity Tax (PTET) on company entities: HRS § 235-51.5(a)-(b) (2026, 9% rate). -/
def hiPtetCompanyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.year != 2026 then [] else
  let c := co g
  let (elected, qualInc, lossCf) :=
    if TaxKernel.K.«hiPtet».has c then
      let j := c.getObjValD TaxKernel.K.«hiPtet».name
      (!TaxKernel.K.«elected».has j || TaxKernel.K.«elected».bool j,
        pos (TaxKernel.K.«qualifiedMemberIncome».int j) + pos (TaxKernel.K.«distributiveShare».int j)
          + pos (TaxKernel.K.«guaranteedPayments».int j) + pos (TaxKernel.K.«taxableIncome».int j),
        pos (TaxKernel.K.«ptetLossCarryforward».int j) + pos (TaxKernel.K.«lossCarryforward».int j) + pos (TaxKernel.K.«nolCarryforward».int j))
    else if TaxKernel.K.«usState».str c == "HI" && (TaxKernel.K.«ptetElection».bool c || TaxKernel.K.«hiPtetElected».bool c) then
      (true,
        pos (TaxKernel.K.«qualifiedMemberIncome».int c) + pos (TaxKernel.K.«distributiveShare».int c)
          + pos (TaxKernel.K.«guaranteedPayments».int c) + pos (TaxKernel.K.«taxableIncome».int c),
        pos (TaxKernel.K.«ptetLossCarryforward».int c) + pos (TaxKernel.K.«lossCarryforward».int c) + pos (TaxKernel.K.«nolCarryforward».int c))
    else (false, 0, 0)
  let netBase := pos (qualInc - lossCf)
  if !elected || netBase == 0 then [] else
  [flatCharge .cit "Hawaii pass-through entity tax" (divR .halfUp (netBase * 900) BP) (level := .state)
    (statute := s!"HRS § 235-51.5(a)-(b) (2026): elective PTET 9% on qualified member income {qualInc} less loss carryforward {lossCf} = {netBase}")]

/-- Hawaii Estate and Generation-Skipping Transfer Tax: HRS §§ 236E-2, 236E-6, 236E-7, 236E-8, 236E-17 (2026).
Official HRS Ch. 236E (`https://files.hawaii.gov/tax/legal/hrs/hrs_236e.pdf`, as of 2025-12-31) and
Hawaii Department of Taxation, Outline of the Hawaii Tax System as of July 1, 2026
(`https://files.hawaii.gov/tax/news/pubs/26outline.pdf`, p. 43).
- Applicable exclusion (§ 236E-6(a); 26outline p. 43): $5,490,000 reduced by prior taxable gifts.
- Nonresident proration (§§ 236E-6(b)(2), 236E-7(2)): situs fraction `hiProperty / federalGrossEstate`.
- 7-bracket table (§ 236E-8(b)): 10% up to $1M; 11% $1M-$2M; 12% $2M-$3M; 13% $3M-$4M; 14% $4M-$5M;
  15.7% $5M-$10M; 20% over $10M.
- Resident credit for other-state death taxes (§ 236E-8(c)): lesser of actual tax paid or proportional HI tax.
- GST tax (§§ 236E-2, 236E-17): 2.25% * inclusion ratio (default 1.0) on taxable GST transfer, less other-state GST credit. -/
private def hiEstateSched : List (Int × Int) :=
  [(1000000, 1000), (2000000, 1100), (3000000, 1200), (4000000, 1300),
   (5000000, 1400), (10000000, 1570), (0, 2000)]

-- provenance: statute (expected values = numbers printed in the in-force text: HRS § 236E-8(b), law/hi_hrs_236E-08_wb20260520.txt + ARCHIVE_INDEX)
/-- HRS § 236E-8(b) table (an archived copy 20.5.2026 of the capitol.hawaii.gov page; unchanged since L 2019 c 237, in force 2026):
"$1,000,000 or less 10.0%"; "Over $1,000,000 but not over $2,000,000 $100,000 plus 11.0%"; ... "Over $5,000,000 but not over
$10,000,000 $600,000 plus 15.7%"; "Over $10,000,000 $1,385,000 plus 20%". Upper limit and rate (basis points) of each band,
open top band as (0, rate); the tax at each upper limit is the printed "$… plus" amount of the next band. -/
theorem anchor_UsGlobal_States_hiEstateSched :
    hiEstateSched = [(1000000, 1000), (2000000, 1100), (3000000, 1200), (4000000, 1300), (5000000, 1400), (10000000, 1570), (0, 2000)] ∧
    divR .halfUp (hiBracketBp hiEstateSched 1000000) BP = 100000 ∧
    divR .halfUp (hiBracketBp hiEstateSched 2000000) BP = 210000 ∧
    divR .halfUp (hiBracketBp hiEstateSched 3000000) BP = 330000 ∧
    divR .halfUp (hiBracketBp hiEstateSched 4000000) BP = 460000 ∧
    divR .halfUp (hiBracketBp hiEstateSched 5000000) BP = 600000 ∧
    divR .halfUp (hiBracketBp hiEstateSched 10000000) BP = 1385000 := by decide

def hiEstateCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 || g.entity != .household then [] else
  let h := hr g
  let sub := if TaxKernel.K.«hiEstate».has h then h.getObjValD TaxKernel.K.«hiEstate».name else h
  let triggered :=
    TaxKernel.K.«hiEstate».has h
    || (TaxKernel.K.«usState».str h == "HI" && (TaxKernel.K.«taxableEstate».int sub > 0
        || TaxKernel.K.«federalTaxableEstate».int sub > 0 || TaxKernel.K.«estateValue».int sub > 0
        || TaxKernel.K.«hiTaxableEstate».int sub > 0 || TaxKernel.K.«gstTaxableTransfer».int sub > 0
        || TaxKernel.K.«hiGstTransfer».int sub > 0))
  if !triggered then [] else
  let fedTaxable :=
    let v := pos (TaxKernel.K.«taxableEstate».int sub) + pos (TaxKernel.K.«federalTaxableEstate».int sub)
      + pos (TaxKernel.K.«estateValue».int sub) + pos (TaxKernel.K.«hiTaxableEstate».int sub)
    v
  let priorGifts := pos (TaxKernel.K.«priorTaxableGifts».int sub) + pos (TaxKernel.K.«taxableGifts».int sub)
  let baseExcl := pos (5490000 - priorGifts)
  let isNonres := (TaxKernel.K.«resident».has sub && !TaxKernel.K.«resident».bool sub) || TaxKernel.K.«nonresident».bool sub
  let hiProp := pos (TaxKernel.K.«hiProperty».int sub)
  let grossEst := pos (TaxKernel.K.«federalGrossEstate».int sub)
  let (hiTaxable, hiExcl) :=
    if isNonres && hiProp > 0 && grossEst > 0 then
      (divR .halfUp (fedTaxable * hiProp) grossEst, divR .halfUp (baseExcl * hiProp) grossEst)
    else (fedTaxable, baseExcl)
  let netTaxable := pos (hiTaxable - hiExcl)
  let grossEstTax := if netTaxable > 0 then divR .halfUp (hiBracketBp hiEstateSched netTaxable) BP else 0
  let otherDeathTax := pos (TaxKernel.K.«otherStateDeathTax».int sub)
  let otherProp := pos (TaxKernel.K.«otherStateProperty».int sub)
  let otherDeathCredit :=
    if !isNonres && otherDeathTax > 0 && grossEstTax > 0 then
      let cap := if otherProp > 0 && grossEst > 0 then divR .halfUp (grossEstTax * otherProp) grossEst else grossEstTax
      min otherDeathTax cap
    else 0
  let estCharge : List Charge :=
    if fedTaxable > 0 then
      [charge .estate "Hawaii estate tax" hiTaxable (fun _ => netTaxable) (fun _ => grossEstTax)
        (credit := otherDeathCredit) (level := .state)
        (statute := s!"HRS §§ 236E-6 to 236E-8 (2026): HI taxable estate {hiTaxable}, exclusion {hiExcl}, net taxable {netTaxable}, tax {grossEstTax}, other-state credit {otherDeathCredit}")]
    else []
  let gstTransfer := pos (TaxKernel.K.«gstTaxableTransfer».int sub) + pos (TaxKernel.K.«hiGstTransfer».int sub)
  let totalGst := pos (TaxKernel.K.«totalGstTransfer».int sub)
  let inclBp := if TaxKernel.K.«inclusionRatioBp».has sub then pos (TaxKernel.K.«inclusionRatioBp».int sub) else BP
  let gstBase :=
    if gstTransfer > 0 && totalGst > 0 && TaxKernel.K.«hiGstTransfer».int sub > 0 then
      divR .halfUp (gstTransfer * TaxKernel.K.«hiGstTransfer».int sub) totalGst
    else gstTransfer
  let gstGross := if gstBase > 0 then divR .halfUp (divR .halfUp (gstBase * 225) BP * inclBp) BP else 0
  let otherGstCredit := min (pos (TaxKernel.K.«otherStateGstTax».int sub)) gstGross
  let gstCharge : List Charge :=
    if gstTransfer > 0 then
      [charge .estate "Hawaii generation-skipping transfer tax" gstTransfer (fun _ => gstBase) (fun _ => gstGross)
        (credit := otherGstCredit) (level := .state)
        (statute := s!"HRS §§ 236E-2, 236E-17 (2026): GST transfer {gstBase}, 2.25% * inclusion {inclBp}bp = {gstGross}, credit {otherGstCredit}")]
    else []
  estCharge ++ gstCharge

def hiCharges (g : CanonGlobal) : List Charge :=
  let h := hr g
  let fs := (TaxKernel.K.«filingStatus».str h).toLower
  -- HRS §§ 235-51(a), 235-2.4(a)(2)(E)(i), 235-54(a): 2025 MFJ 12-bracket table (1.40%-11.00%), $8,800 std ded, $1,144/exemption
  let isMfj2025 := g.year == 2025 && (g.household.married || fs == "mfj" || fs == "marriedfilingjointly")
  if g.year == 2025 && !hiSimpleScope g && (hiNeedsCustom g || isMfj2025) then hiPitCustom g
  else if !hiSimpleScope g || (g.year != 2025 && g.year != 2026) then [] else
  let agi := gross g
  -- HRS235-2.4(a)(2)(E)(iii): "$4,400" single from2024;
  -- (F)(iii): "$8,000" single "after December31,2025" (2026 amount).
  let deduction : Int := if g.year == 2026 then 8000 else 4400
  -- HRS235-54(a): "multiply that number by $1,144", one eligible exemption.
  let taxable := pos (agi - deduction - 1144)
  [charge .pit "Hawaii resident single regular income tax" agi (fun _ => taxable)
    (fun b => hiSingleTax b) (level := .state)
    (statute := s!"HRS235-51(c) post2024 rate table;235-2.4(a)(2)(E)(iii)/(F)(iii):{g.year} standard deduction{deduction};235-54(a) personal exemption1144; resident single under65, wage-only, not another taxpayer's dependent; regular gross state component before refundable credits")]

def hiNotes (g : CanonGlobal) : List String :=
  if TaxKernel.K.«usState».str (hr g) != "HI" then [] else
  let h := hr g
  let fs := (TaxKernel.K.«filingStatus».str h).toLower
  let pricedCustom2025 := g.year == 2025 && !hiSimpleScope g &&
    (hiNeedsCustom g || g.household.married || fs == "mfj" || fs == "marriedfilingjointly")
  stPartYearNote g "Hawaii" ++
  when (!pricedCustom2025 && (!hiSimpleScope g || (g.year != 2025 && g.year != 2026)))
    "1100 grade C: Hawaii resident state income tax requires further modelling for the supplied facts; current regular calculation covers2025/2026 single wage-only residents under65 who are not dependents" ++
  when (hiSimpleScope g && (g.year == 2025 || g.year == 2026))
    "1100 grade C: Hawaii regular gross state income tax is priced; state refundable credits and other adjustments are not modelled"

/-- S.C.Code12-6-1140(15)(a)(i),(b)(i),(iv),(c), 2026 Act110:
"fifteen thousand dollars" single; AGI "exceeds forty thousand dollars";
"denominator is fifty-five thousand"; reduction "next lowest ten dollars".
Official 2026 text: https://www.scstatehouse.gov/code/t12c006,
read2026-11-28, SHA256009dd7614b84ac19f8f2662034f143a8835fdc90304ba78bf3e6252b065a6d12. -/
def scSingleDeduction2026 (agi : Int) : Int :=
  15000 - min 15000 ((15000 * pos (agi - 40000) / 550000) * 10)

def scCharges (g : CanonGlobal) : List Charge :=
  if !hiSimpleScope g then []
  else if g.year == 2025 then
    -- uso91 (2026-12-04): S.C. Code §§ 12-6-40(A)(1)(a) (2025 Act No. 63: IRC as amended through
    -- December 31, 2024), 12-6-510(B)(1)-(3), 12-6-520, 12-6-560; SCDOR SC1040_2025, SC1040ES_2025
    -- ("$0 to $3,560: 0%", "$3,560 to $17,830: 3% times the amount minus $107", "$17,830 or more"),
    -- and SC1040TT_2025 rev. 6/17/25 ("Multiply the amount on line 5 by 6%; Subtract $642").
    -- Federal single standard deduction under IRC § 63 as of Dec 31, 2024 (Rev. Proc. 2024-40 § 2.15) = $15,000.
    let agi := gross g
    let taxable := pos (agi - 15000)
    [charge .pit "South Carolina resident single regular income tax" agi (fun _ => taxable)
      (fun b =>
        if b < 3560 then 0
        else if b < 17830 then divR .halfUp ((b - 3560) * 300) BP
        else divR .halfUp (b * 600 - 642 * BP) BP) (level := .state)
      (statute := "S.C. Code §§ 12-6-40(A)(1)(a), 12-6-510(B)(1)-(3), 12-6-520, 12-6-560 (2025 Act No. 63; SCDOR SC1040ES_2025 & SC1040TT_2025 rev. 6/17/25): 2025 full-year resident single aged 18-64, wage-only, federal taxable income start with $15,000 IRC § 63 standard deduction (IRC as of 12/31/2024); 0% under $3,560, 3% on $3,560-$17,830, 6% minus $642 at $17,830+; regular gross tax before credits")]
  else if g.year == 2026 then
    let agi := gross g
    -- S.C.Code12-6-50(21) disallows IRC63(b)-(g) standard/itemized deductions.
    let taxable := pos (agi - scSingleDeduction2026 agi)
    [charge .pit "South Carolina resident single regular income tax" agi (fun _ => taxable)
      (fun b =>
        -- S.C.Code12-6-510(C)(1),2026: "$0 $30,000 1.99%";
        -- "$30,000 or more 5.21% times the amount minus $966".
        if b < 30000 then divR .halfUp (b * 199) BP
        else divR .halfUp (b * 521 - 966 * BP) BP) (level := .state)
      (statute := "S.C.Code12-6-50(21),12-6-510(C)(1),12-6-1140(15);2026Act110 Sections1-3,8 first applies after2025: resident single under65, wage-only, no dependent status or other adjustments; SCIAD15000 phased fromAGI40000 to95000 with reduction floored to10dollars; taxable below30000 at1.99percent, otherwise5.21percent minus966; regular gross component before credits")]
  else []

def scNotes (g : CanonGlobal) : List String :=
  if TaxKernel.K.«usState».str (hr g) != "SC" then [] else
    when (g.year != 2025 && g.year != 2026)
      "1100 grade C: South Carolina regular income tax for this year is unresolved" ++
    when ((g.year == 2025 || g.year == 2026) && !hiSimpleScope g)
      "1100 grade C: South Carolina regular income tax requires further modelling for these facts; current calculation covers full-year resident single wage-only filers aged18-64 without dependents, dependent status or other adjustments" ++
    when ((g.year == 2025 || g.year == 2026) && hiSimpleScope g)
      "1100 grade C: South Carolina regular gross state income tax is priced before credits; credits and other state adjustments are not modelled"

/-- uso91 (2026-12-04): S.C. Code § 12-6-545(B)(2), (G)(1)-(9) (2021 Act No. 61; 2025-2026 unchanged
per SCDOR Information Letter #26-23). Elective pass-through entity tax on active trade or business income
of a qualified S corporation or partnership (including an LLC taxed as a partnership or S corporation)
at 3% ("after 2013: 3 percent"). Qualified owners exclude the taxed income from SC taxable income under
§ 12-6-545(G)(3). Official statute: https://www.scstatehouse.gov/code/t12c006.php (through 2026 Act 110). -/
def scPtetCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2025 && g.year != 2026 then [] else
  let o := if g.entity == .company then co g else hr g
  if TaxKernel.K.«usState».str o != "SC" then [] else
  if !(TaxKernel.K.«ptetElection».bool o || TaxKernel.K.«scPtetElected».bool o) then [] else
  let et := (TaxKernel.K.«entityType».str o).toLower
  if TaxKernel.K.«entityType».has o && !(["partnership", "scorp", "s_corp", "s-corp", "llc", "passthrough", "pass_through", "pass-through", "pte"] : List String).contains et then [] else
  let hasBase := TaxKernel.K.«scSourceIncome».has o || TaxKernel.K.«scActiveTradeBusinessIncome».has o || TaxKernel.K.«activeTradeBusinessIncome».has o || TaxKernel.K.«scPtetIncome».has o || TaxKernel.K.«ptetIncome».has o
  if !hasBase then [] else
  let inc := pos (
    if TaxKernel.K.«scSourceIncome».has o then TaxKernel.K.«scSourceIncome».int o
    else if TaxKernel.K.«scActiveTradeBusinessIncome».has o then TaxKernel.K.«scActiveTradeBusinessIncome».int o
    else if TaxKernel.K.«activeTradeBusinessIncome».has o then TaxKernel.K.«activeTradeBusinessIncome».int o
    else if TaxKernel.K.«scPtetIncome».has o then TaxKernel.K.«scPtetIncome».int o
    else TaxKernel.K.«ptetIncome».int o)
  [charge .cit "South Carolina pass-through entity tax (SC PTET)" inc id
    (fun b => divR .halfUp (b * 300) BP)
    (level := .state)
    (statute := "S.C. Code § 12-6-545(B)(2), (G)(1)-(9) (tax years 2025-2026): elective pass-through entity tax at 3% on active trade or business income of qualified S corporation or partnership; owners exclude taxed income under § 12-6-545(G)(3)")]

/-- Iowa Code2025/2026,422.5(1)(a),422.7: full-year single resident,
non-dependent aged18-64, wages only and no other state adjustments.
Root income/adjustment keys outside the native stated facts are unresolved. -/
def iaSimpleScope (g : CanonGlobal) : Bool :=
  -- usbaws1 30 Nov: as hiSimpleScope, plus the § 422.8(1) credit inputs read by UsGlobal/StateCredits.lean
  let h := hr g
  let adults := arr (h.getObjValD TaxKernel.K.«adults».name)
  (adults.length == 1 && !g.household.married && g.household.children.isEmpty
    && g.incomes.isEmpty && !TaxKernel.K.«claimedAsDependent».bool h
    && mdOnlyKeys h ["id", "year", "usState", "county", "adults", "claimedAsDependent",
         "otherState", "otherStateTaxPaid", "otherStateIncome", "otherStateSourceIncome", "otherStatePtetPaid", "otherStatePtetStatement"]
    && adults.all (fun a => mdOnlyKeys a [TaxKernel.K.«age».name, TaxKernel.K.«wages».name, TaxKernel.K.«id».name, TaxKernel.K.«departureDate».name, TaxKernel.K.«arrivalDate».name, TaxKernel.K.«yearsSinceArrival».name, TaxKernel.K.«resident».name, TaxKernel.K.«taxResident».name]
      && TaxKernel.K.«age».int a >= 18 && TaxKernel.K.«age».int a < 65))
  && mdOnlyKeys g.raw [TaxKernel.K.«id».name, TaxKernel.K.«year».name, TaxKernel.K.«country».name, TaxKernel.K.«entity».name, TaxKernel.K.«household».name]

def iaCharges (g : CanonGlobal) : List Charge :=
  if !iaSimpleScope g || (g.year != 2025 && g.year != 2026) then [] else
    let agi := gross g
    -- IRC63(c),IRSRevProc2025-32 Sections3.01/4.14: unmarried "$15,750"
    -- for2025 and "$16,100" for "taxable years beginning in2026".
    let deduction : Int := if g.year == 2026 then 16100 else 15750
    -- Iowa422.7: "taxable income as properly computed for federal income
    -- tax purposes under section63", with no wage-only adjustments.
    let taxable := pos (agi - deduction)
    -- Iowa422.5(1)(a): "at a rate of three and eight-tenths percent";
    -- (2)(a): single "nine thousand dollars or less", net-retention floor.
    let grossTax := if agi <= 9000 then 0 else min (bp taxable 380) (agi - 9000)
    [charge .pit "Iowa resident single regular income tax" (chargeId := some (UsGlobal.ChargeIds.statePit .IA)) agi (fun _ => taxable)
      (fun _ => grossTax)
      -- Iowa422.12(2)(a)(1): single "forty dollars", "not to exceed the tax".
      (credit := min grossTax 40) (level := .state)
      (statute := s!"IowaCode{g.year}422.5(1)(a),(2)(a),422.7,422.12(2)(a)(1);IRC63(c),IRSRevProc2025-32Sections3.01/4.14: full-year resident single aged18-64, wages-only, no dependents or other adjustments, federal standard deduction{deduction},3.8percent rate,40personal credit capped at tax; state regular component only")]

def iaNotes (g : CanonGlobal) : List String :=
  if TaxKernel.K.«usState».str (hr g) != "IA" then [] else
  stPartYearNote g "Iowa" ++
    when (!iaSimpleScope g || (g.year != 2025 && g.year != 2026))
      "1100 grade C: Iowa state income tax is unresolved for these facts; current2025/2026 calculation covers full-year resident single wage-only filers aged18-64 without dependents or other adjustments" ++
    when (iaSimpleScope g && (g.year == 2025 || g.year == 2026))
      "1100 grade C: Iowa regular state income tax and personal exemption credit are priced; other credits, local school/emergency surtaxes and adjustments are not modelled"

/-- 68 O.S.2355(C)(1),(D)(1),2358(E)(1)(a),(2)(g)(1).
Official current Title68 compilation, read2026-11-28, includes HB2764 Section2:
https://www.oklegislature.gov/OK_Statutes/CompleteTitles/os68.pdf
Held exchange/law/US/ok_us_title68.pdf
SHA256 bb2890857cdcb6657864ee29fa79eae59966a810563de329932d9a1e5067dadb.
HB2764 enrolled, effective2025-11-01,2026 brackets first apply tax year2026:
https://www.oklegislature.gov/cf_pdf/2025-26%20ENR/hB/HB2764%20ENR.PDF
SHA256 4614fc47b255f1a6fea7982785cf127c269103cdcf7040609fe87ef8784195d1.
Each band is summed before the interface whole-dollar rounding. -/
def okSingleTax (year : Nat) (taxable : Int) : Int :=
  let x := pos taxable
  let scaled := if year ≥ 2026 then
    -- 2355(D)(1): "0% tax on first $3,750.00"; "2.5% tax on the next
    -- $1,150.00"; "3.5% tax on next $2,300.00"; "4.5% tax on the remainder".
    250 * min (pos (x - 3750)) 1150
      + 350 * min (pos (x - 4900)) 2300 + 450 * pos (x - 7200)
  else
    -- 2355(C)(1),2025: "0.25% tax on first $1,000.00";
    -- "0.75% tax on next $1,500.00"; "1.75% tax on next $1,250.00";
    -- "2.75% tax on next $1,150.00"; "3.75% tax on next $2,300.00";
    -- "4.75% tax on the remainder".
    25 * min x 1000 + 75 * min (pos (x - 1000)) 1500
      + 175 * min (pos (x - 2500)) 1250 + 275 * min (pos (x - 3750)) 1150
      + 375 * min (pos (x - 4900)) 2300 + 475 * pos (x - 7200)
  divR .halfUp scaled BP

/-- Full-year resident single wage-only facts supplied by X-43f068f8;
other residency, adjustments, credits, blindness and dependent facts unresolved. -/
def okSimpleScope (g : CanonGlobal) : Bool :=
  iaSimpleScope g && !TaxKernel.K.«county».has (hr g)

/-- 68 O.S. § 2355(C)(2) (2025) and § 2355(D)(2) (2026+, HB 2764 § 2): Oklahoma MFJ/QW/HOH brackets. -/
def okJointTax (year : Nat) (taxable : Int) : Int :=
  let x := pos taxable
  let scaled := if year ≥ 2026 then
    -- 68 O.S. § 2355(D)(2), TY 2026+: 0% first $7,500; 2.5% next $2,300; 3.5% next $4,600; 4.5% remainder.
    250 * min (pos (x - 7500)) 2300
      + 350 * min (pos (x - 9800)) 4600 + 450 * pos (x - 14400)
  else
    -- 68 O.S. § 2355(C)(2), TY 2025: 0.25% first $2,000; 0.75% next $3,000; 1.75% next $2,500;
    -- 2.75% next $2,300; 3.75% next $4,600; 4.75% remainder.
    25 * min x 2000 + 75 * min (pos (x - 2000)) 3000
      + 175 * min (pos (x - 5000)) 2500 + 275 * min (pos (x - 7500)) 2300
      + 375 * min (pos (x - 9800)) 4600 + 475 * pos (x - 14400)
  divR .halfUp scaled BP

-- 68 O.S. § 2355(C)(1), (D)(1) (HB 2764 § 2): case-insensitive filingStatus match so
-- "MFS" / "mfs" routes to single/MFS brackets (0.25%-4.75% TY 2025; 0%-4.5% TY 2026+).
def okFiling (g : CanonGlobal) : String :=
  let h := hr g
  let fs := (TaxKernel.K.«filingStatus».str h).toLower
  if fs == "mfs" || fs == "marriedfilingseparately" || fs == "married_separate" then "mfs"
  else if fs == "qw" || fs == "qualifyingwidow" || fs == "qualifyingsurvivingspouse" then "qw"
  else if fs == "hoh" || fs == "headofhousehold" || fs == "head_of_household" then "hoh"
  else if fs == "mfj" || fs == "marriedfilingjointly" || fs == "married_joint" then "mfj"
  else if fs == "single" then "single"
  else if g.household.married then "mfj"
  else if g.household.adults.length == 1 && g.household.children.any (fun (c : Child) => c.age < 19) then "hoh"
  else "single"

def okTax (year : Nat) (filing : String) (taxable : Int) : Int :=
  if filing == "mfj" || filing == "qw" || filing == "hoh" then okJointTax year taxable
  else okSingleTax year taxable

/-- True when an Oklahoma-specific statutory rule beyond StateEngine26/simple-scope applies. -/
def okHasExt (g : CanonGlobal) : Bool :=
  let h := hr g
  let res := TaxKernel.K.«residency».str h
  let ent := (TaxKernel.K.«entityType».str h).toLower
  let fs := (TaxKernel.K.«filingStatus».str h).toLower
  let adults := g.household.adults
  let filers := if g.household.married then adults.take 2 else adults.take 1
  let n65 := (filers.filter (fun (a : Adult) => a.age ≥ 65)).length
  let filing := okFiling g
  let age65Lim : Int :=
    if filing == "mfj" || filing == "qw" then 25000
    else if filing == "hoh" then 19000
    else if filing == "mfs" then 12500
    else 15000
  let fagiApprox := match UsGlobal.StateEngine26.fed26? g g.raw with
    | some f => f.agi
    | none => gross g
  let fagiExclRoth := pos (fagiApprox - pos (TaxKernel.K.«rothConversion».int h))
  TaxKernel.K.«nonresidentAlien».bool h || TaxKernel.K.«okNonresidentAlien».bool h
    || ent == "fiduciary" || ent == "trust" || ent == "estate" || fs == "fiduciary" || TaxKernel.K.«okFiduciary».bool h
    || fs == "mfs" || fs == "marriedfilingseparately" || fs == "married_separate" || fs == "qw" || fs == "qualifyingwidow" || fs == "qualifyingsurvivingspouse"
    || (n65 > 0 && fagiExclRoth ≤ age65Lim)
    || res == "partYear" || TaxKernel.K.«okProrateDed».bool h
    || res == "nonresident" || TaxKernel.K.«okProrateTax».bool h
    || (TaxKernel.K.«itemizedDeductions».has h && pos (TaxKernel.K.«itemizedDeductions».int h) > 17000)
    || TaxKernel.K.«itemizedSalt».has h || TaxKernel.K.«stateIncomeTaxDeducted».has h
    || TaxKernel.K.«militaryPay».has h || TaxKernel.K.«militaryRetirement».has h
    || TaxKernel.K.«fedCivilServiceRetirement».has h
    || TaxKernel.K.«ok529Contribution».has h || TaxKernel.K.«okAbleContribution».has h
    || TaxKernel.K.«okOrganDonation».has h
    || TaxKernel.K.«okQualifyingCapGains».has h
    || TaxKernel.K.«fosterCareExpenses».has h
    || TaxKernel.K.«otherStateTax».has h || TaxKernel.K.«otherStateTaxPaid».has h
    || TaxKernel.K.«fedChildCareCredit».has h || TaxKernel.K.«fedChildTaxCredit».has h
    -- 68 O.S. § 2357.601 (2026+): nonrecurring adoption expenses credit
    || (g.year ≥ 2026 && TaxKernel.K.«adoptionExpenses».has h)
    -- 68 O.S. § 2357.801: family caregiver credit
    || (g.year ≥ 2026 && TaxKernel.K.«caregiverExpenses».has h)
    -- 68 O.S. § 2358.7: volunteer firefighter credit
    || (g.year ≥ 2026 && (TaxKernel.K.«volunteerFirefighter».bool h || TaxKernel.K.«volunteerFirefighterContinuing».bool h || TaxKernel.K.«volunteerFirefighterTier».has h))
    -- 68 O.S. §§ 5011, 5012, 5013: sales tax relief credit ($40/exemption, gross hh <= $20k or $50k w/ dep/65+/disabled)
    || (g.year ≥ 2026 && res != "partYear" && res != "nonresident" && !TaxKernel.K.«okProrateDed».bool h && !TaxKernel.K.«okProrateTax».bool h &&
        (let adultSS := ((TaxKernel.K.«adults».arr h).toList.map (fun a => pos (TaxKernel.K.«socialSecurity».int a))).foldl (· + ·) 0
         let hhSS := pos (TaxKernel.K.«socialSecurity».int h)
         let adultUnemp := ((TaxKernel.K.«adults».arr h).toList.map (fun a => pos (TaxKernel.K.«unemployment».int a))).foldl (· + ·) 0
         let hhUnemp := pos (TaxKernel.K.«unemployment».int h)
         let nontaxInc := pos (TaxKernel.K.«nontaxableIncome».int h) + pos (TaxKernel.K.«otherStateMuniInterest».int h) + pos (TaxKernel.K.«municipalBondInterestOutOfState».int h) + pos (TaxKernel.K.«muniInterest».int h) + pos (TaxKernel.K.«taxExemptInterest».int h)
         let okGrossHh := if TaxKernel.K.«grossHouseholdIncome».has h then pos (TaxKernel.K.«grossHouseholdIncome».int h)
           else gross g + adultSS + hhSS + adultUnemp + hhUnemp + nontaxInc
         let strLim : Int := if g.household.children.length > 0 || n65 > 0 || TaxKernel.K.«physicallyDisabled».bool h || TaxKernel.K.«disabled».bool h then 50000 else 20000
         okGrossHh ≤ strLim))
    -- 68 O.S. §§ 2385.2(C), 2385.7, 2385.9, 2385.13: gambling withholding & estimated tax underpayment
    || (g.year ≥ 2026 && (TaxKernel.K.«withholding».has h || TaxKernel.K.«stateWithholding».has h || TaxKernel.K.«estimatedTaxPaid».has h
        || TaxKernel.K.«computeUnderpaymentPenalty».bool h || TaxKernel.K.«underpaymentDays».int h > 0 || TaxKernel.K.«gamblingWinnings».has h))

/-- Full Oklahoma income tax covering 68 O.S. §§ 2355(C)-(D),(G),(J), 2357(B)(1)-(2), 2357.43,
2358(A),(E),(F), 2358.5-1, and 2362 (HB 2764 § 2 for TY 2025/2026 brackets). -/
def okPitFull (g : CanonGlobal) : List Charge :=
  let h := hr g
  let res := TaxKernel.K.«residency».str h
  let ent := (TaxKernel.K.«entityType».str h).toLower
  let fs := (TaxKernel.K.«filingStatus».str h).toLower
  -- 68 O.S. § 2355(G): nonresident alien flat 8% on Oklahoma taxable income
  if TaxKernel.K.«nonresidentAlien».bool h || TaxKernel.K.«okNonresidentAlien».bool h then
    let base := if TaxKernel.K.«okTaxableIncome».has h then pos (TaxKernel.K.«okTaxableIncome».int h)
      else if TaxKernel.K.«taxableIncome».has h then pos (TaxKernel.K.«taxableIncome».int h)
      else pos (gross g)
    [charge .pit "Oklahoma nonresident alien income tax" base id (fun x => divR .halfUp (pos x * 800) BP) (level := .state)
      (statute := "68 O.S. § 2355(G) (HB 2764 § 2): 8% tax on Oklahoma taxable income of nonresident aliens")]
  -- 68 O.S. § 2355(J): trust/estate fiduciary at single individual rates
  else if ent == "fiduciary" || ent == "trust" || ent == "estate" || fs == "fiduciary" || TaxKernel.K.«okFiduciary».bool h then
    let base := if TaxKernel.K.«okTaxableIncome».has h then pos (TaxKernel.K.«okTaxableIncome».int h)
      else if TaxKernel.K.«taxableIncome».has h then pos (TaxKernel.K.«taxableIncome».int h)
      else pos (gross g)
    [charge .pit "Oklahoma fiduciary income tax" base id (okSingleTax g.year) (level := .state)
      (statute := "68 O.S. § 2355(J) (HB 2764 § 2): trust and estate Oklahoma taxable income taxed at single individual rates")]
  else
    let filing := okFiling g
    let married := filing == "mfj" || filing == "qw"
    let adults := g.household.adults
    let filers := if g.household.married && filing != "mfs" then adults.take 2 else adults.take 1
    let kids := g.household.children
    let idx := List.range filers.length
    let ra := routedAdd g
    -- Federal AGI and taxable SS from 2026 federal engine (or gross for 2025 / fallback)
    let (fagi, ssIncl) := match UsGlobal.StateEngine26.fed26? g g.raw with
      | some f =>
        let ss := match UsGlobal.StateEngine26.fed26? g (UsGlobal.StatePitB2.zeroKeys ["socialSecurity"] g.raw) with
          | some fNo => pos (f.agi - fNo.agi)
          | none => 0
        (if TaxKernel.K.«fagi».has h then pos (TaxKernel.K.«fagi».int h) else f.agi, ss)
      | none => (if TaxKernel.K.«fagi».has h then pos (TaxKernel.K.«fagi».int h) else gross g, 0)
    -- 68 O.S. § 2358(A)(1): out-of-state municipal bond interest addback
    let addMuni := pos (TaxKernel.K.«otherStateMuniInterest».int h) + pos (TaxKernel.K.«municipalBondInterestOutOfState».int h)
    -- US obligations exclusion
    let interest := pos (g.household.interest + ra.interest)
    let usEx := min (pos (TaxKernel.K.«usBondInterest».int h) + pos (TaxKernel.K.«usTreasuryInterest».int h)) interest
    -- 68 O.S. § 2358(E)(5),(E)(17): 100% military pay and military retirement exclusion
    let milPayEx := pos (TaxKernel.K.«militaryPay».int h)
    let milRetEx := pos (TaxKernel.K.«militaryRetirement».int h)
    -- 68 O.S. § 2358(E)(9),(E)(18): 100% SS + federal civil service retirement in lieu of SS
    let csrEx := pos (TaxKernel.K.«fedCivilServiceRetirement».int h)
    -- 68 O.S. § 2358(E)(8),(E)(13): $10,000 per-person retirement exclusion on remaining non-exempt pension
    let retInc := pos (TaxKernel.K.«retirementIncome».int h)
    let pensionOf := fun (i : Nat) => ((adults.drop i).head?.map (fun (a : Adult) => pos a.pension)).getD 0 + (if i == 0 then retInc else 0)
    let totalPen := (idx.map pensionOf).foldl (· + ·) 0
    let alreadyExPen := min totalPen (csrEx + milRetEx)
    let penEx :=
      if alreadyExPen ≥ totalPen then 0
      else
        let remRatioCap := (idx.map (fun i => min 10000 (pensionOf i))).foldl (· + ·) 0
        min (pos (totalPen - alreadyExPen)) remRatioCap
    -- 68 O.S. § 2358(E)(16),(E)(24): OK 529 and ABLE contributions up to $10,000 ($20,000 MFJ) each
    let planCap : Int := if filing == "mfj" then 20000 else 10000
    let ok529Ex := min (pos (TaxKernel.K.«ok529Contribution».int h)) planCap
    let okAbleEx := min (pos (TaxKernel.K.«okAbleContribution».int h)) planCap
    -- 68 O.S. § 2358(E)(19): organ donation unreimbursed expenses up to $10,000
    let organEx := min (pos (TaxKernel.K.«okOrganDonation».int h)) 10000
    -- 68 O.S. § 2358(F): Oklahoma-situs qualifying capital gains deduction
    let gain := pos (g.household.capitalGains + ra.capitalGains)
    let qcgRaw := pos (TaxKernel.K.«okQualifyingCapGains».int h)
    let qcgEx := if gain > 0 then min qcgRaw gain else qcgRaw
    -- 68 O.S. § 2358.5-1: foster child care expenses up to $5,000 ($2,500 MFS), prorated by months/12 if < 6 months
    let fosterCap : Int := if filing == "mfs" then 2500 else 5000
    let fosterLim : Int :=
      if TaxKernel.K.«fosterCareMonths».has h && TaxKernel.K.«fosterCareMonths».int h < 6 then
        divR .halfUp (fosterCap * pos (TaxKernel.K.«fosterCareMonths».int h)) 12
      else fosterCap
    let fosterEx := min (pos (TaxKernel.K.«fosterCareExpenses».int h)) fosterLim
    let stAgi := pos (fagi + addMuni - ssIncl - usEx - milPayEx - milRetEx - csrEx - penEx
      - ok529Ex - okAbleEx - organEx - qcgEx - fosterEx)
    -- 68 O.S. § 2358(E)(2)(g): standard deduction
    let stdAmt : Int :=
      if filing == "mfj" || filing == "qw" then 12700
      else if filing == "hoh" then 9350
      else 6350
    -- 68 O.S. § 2358(E)(3)(b),(E)(23): itemized deductions less SALT addback, $17,000 cap excluding charitable and medical
    let rawItem := pos (TaxKernel.K.«itemizedDeductions».int h)
    let saltAddback := pos (TaxKernel.K.«itemizedSalt».int h) + pos (TaxKernel.K.«stateIncomeTaxDeducted».int h)
    let afterSalt := pos (rawItem - saltAddback)
    let exemptItem := min afterSalt (pos (TaxKernel.K.«charitable».int h) + pos (TaxKernel.K.«charitableContributions».int h) + pos (TaxKernel.K.«medicalExpenses».int h))
    let nonExemptItem := pos (afterSalt - exemptItem)
    let okItem := min nonExemptItem 17000 + exemptItem
    let ded := max stdAmt okItem
    -- 68 O.S. § 2358(E)(1)(a)-(c): $1,000 personal/dependent, $1,000 blind, $1,000 age 65+ if FAGI excl. Roth <= threshold
    let nFilers : Int := max 1 filers.length
    let nKids : Int := kids.length
    let nBlind : Int := (idx.filter (fun i => UsGlobal.StatePitB3.adultBool h i "blind")).length
    let n65 : Int := (filers.filter (fun (a : Adult) => a.age ≥ 65)).length
    let age65Lim : Int :=
      if filing == "mfj" || filing == "qw" then 25000
      else if filing == "hoh" then 19000
      else if filing == "mfs" then 12500
      else 15000
    let fagiExclRoth := pos (fagi - pos (TaxKernel.K.«rothConversion».int h))
    let exAge65 : Int := if fagiExclRoth ≤ age65Lim then 1000 * n65 else 0
    let exemp : Int := 1000 * (nFilers + nKids + nBlind) + exAge65
    -- Residency proration: § 2358(E)(3)(a) part-year deduction/exemption proration vs § 2362 nonresident tax proration
    let isPartYear := res == "partYear" || TaxKernel.K.«okProrateDed».bool h
    let isNonres := res == "nonresident" || TaxKernel.K.«okProrateTax».bool h
    let okSrc := if TaxKernel.K.«okAgi».has h then pos (TaxKernel.K.«okAgi».int h)
      else if TaxKernel.K.«okSourceIncome».has h then pos (TaxKernel.K.«okSourceIncome».int h)
      else stAgi
    -- 68 O.S. § 2368(C)(1)-(2), (H)(1)-(2): resident filing threshold > std + exemp; nonresident >= $1,000 OK gross
    let nrBelowThresh := g.year ≥ 2026 && isNonres && okSrc < 1000
    let (taxable, grossTax) :=
      if nrBelowThresh then
        (0, 0)
      else if isPartYear && fagi > 0 then
        let prDedEx := divR .halfUp ((ded + exemp) * min okSrc fagi) fagi
        let ti := pos (okSrc - prDedEx)
        (ti, okTax g.year filing ti)
      else if isNonres && fagi > 0 then
        let ti := pos (stAgi - ded - exemp)
        let fullTax := okTax g.year filing ti
        (ti, divR .halfUp (fullTax * min okSrc fagi) fagi)
      else
        let ti := pos (stAgi - ded - exemp)
        (ti, okTax g.year filing ti)
    -- 68 O.S. § 2357(B)(1): credit for income tax paid to another state
    let otherTax := max (pos (TaxKernel.K.«otherStateTax».int h)) (pos (TaxKernel.K.«otherStateTaxPaid».int h))
    let otherInc := max (pos (TaxKernel.K.«otherStateWages».int h)) (pos (TaxKernel.K.«otherStateIncome».int h))
    let otherCap := if stAgi > 0 && otherInc > 0 then divR .halfUp (grossTax * min otherInc stAgi) stAgi else grossTax
    let otherCr := if isNonres then 0 else min otherTax (min otherCap grossTax)
    let afterOther := pos (grossTax - otherCr)
    -- 68 O.S. § 2357(B)(2): nonrefundable credit = greater of 20% fed CDCC or 5% fed CTC if FAGI <= $100,000
    let rawChildCr :=
      if fagi ≤ 100000 then
        max (divR .halfUp (pos (TaxKernel.K.«fedChildCareCredit».int h) * 2000) BP)
            (divR .halfUp (pos (TaxKernel.K.«fedChildTaxCredit».int h) * 500) BP)
      else 0
    let prChildCr :=
      if (isPartYear || isNonres) && fagi > 0 then divR .halfUp (rawChildCr * min okSrc fagi) fagi
      else rawChildCr
    let childCr := min prChildCr afterOther
    let afterChild := pos (afterOther - childCr)
    -- 68 O.S. § 2357.601(B)-(C) (am. Laws 2025, c. 488, § 1, eff. Jan. 1, 2026):
    -- nonrecurring adoption expenses credit: 15% of qualified expenses up to $3,000 Single/MFS or $6,000 MFJ (resident, nonrefundable)
    let adoptCap : Int := if filing == "mfj" then 6000 else 3000
    let rawAdoptCr :=
      if g.year ≥ 2026 && !isNonres then
        min (divR .halfUp (pos (TaxKernel.K.«adoptionExpenses».int h) * 1500) BP) adoptCap
      else 0
    let adoptCr := min rawAdoptCr afterChild
    let afterAdopt := pos (afterChild - adoptCr)
    -- 68 O.S. § 2357.801(A)(4)(b),(B)-(E): family caregiver credit: 50% of eligible expenses up to $3,000
    -- if FAGI < $75,000 individual or < $150,000 MFJ (nonrefundable; statewide $1.5M cap not modelled)
    let cgLim : Int := if filing == "mfj" then 150000 else 75000
    let rawCgCr :=
      if g.year ≥ 2026 && fagi < cgLim then
        min (divR .halfUp (pos (TaxKernel.K.«caregiverExpenses».int h) * 5000) BP) 3000
      else 0
    let cgCr := min rawCgCr afterAdopt
    let afterCg := pos (afterAdopt - cgCr)
    -- 68 O.S. § 2358.7(A)(1)-(2) (am. Laws 2023, c. 364, § 1): volunteer firefighter credit ($300 initial / $600 continuing, nonrefundable)
    let vfTier := TaxKernel.K.«volunteerFirefighterTier».str h
    let rawVfCr : Int :=
      if g.year ≥ 2026 then
        if TaxKernel.K.«volunteerFirefighterContinuing».bool h || vfTier == "continuing" then 600
        else if TaxKernel.K.«volunteerFirefighter».bool h || vfTier == "initial" then 300
        else 0
      else 0
    let vfCr := min rawVfCr afterCg
    let nonrefTotal := otherCr + childCr + adoptCr + cgCr + vfCr
    -- 68 O.S. § 2357.43: 5% refundable EITC under 2020 IRC § 32 rules (TY 2026; MFS ineligible per IRC § 32(d))
    let eitcCr :=
      if g.year ≥ 2026 && filing != "mfs" && !nrBelowThresh then
        let nQualKids := (kids.filter (fun (c : Child) => c.age < 19)).length
        let ageOk := filers.any (fun (a : Adult) => a.age ≥ 25 && a.age ≤ 64)
        let earned := (filers.map (fun (a : Adult) => pos a.wages + pos a.selfEmployment)).foldl (· + ·) 0
        let invInc := pos (g.household.interest + ra.interest + g.household.dividends + ra.dividends + gain + g.household.rentalIncome + ra.rentalIncome)
        let fedEic20 := UsGlobal.StateEngine26.eic2020 nQualKids (filing == "mfj") ageOk earned fagi invInc
        let rawEitc := divR .halfUp (fedEic20 * 500) BP
        if (isPartYear || isNonres) && fagi > 0 then divR .halfUp (rawEitc * min okSrc fagi) fagi else rawEitc
      else 0
    -- 68 O.S. §§ 5011(C)-(D), 5012, 5013(A): sales tax relief credit $40/exemption (excl. blind/65+),
    -- full-year resident with gross household income <= $20,000 (or <= $50,000 w/ dependent, disabled, or 65+), refundable
    let adultSS := ((TaxKernel.K.«adults».arr h).toList.map (fun a => pos (TaxKernel.K.«socialSecurity».int a))).foldl (· + ·) 0
    let hhSS := pos (TaxKernel.K.«socialSecurity».int h)
    let adultUnemp := ((TaxKernel.K.«adults».arr h).toList.map (fun a => pos (TaxKernel.K.«unemployment».int a))).foldl (· + ·) 0
    let hhUnemp := pos (TaxKernel.K.«unemployment».int h)
    let nontaxInc := pos (TaxKernel.K.«nontaxableIncome».int h) + pos (TaxKernel.K.«otherStateMuniInterest».int h) + pos (TaxKernel.K.«municipalBondInterestOutOfState».int h) + pos (TaxKernel.K.«muniInterest».int h) + pos (TaxKernel.K.«taxExemptInterest».int h)
    let okGrossHh := if TaxKernel.K.«grossHouseholdIncome».has h then pos (TaxKernel.K.«grossHouseholdIncome».int h)
      else gross g + adultSS + hhSS + adultUnemp + hhUnemp + nontaxInc
    let strLim : Int := if nKids > 0 || n65 > 0 || TaxKernel.K.«physicallyDisabled».bool h || TaxKernel.K.«disabled».bool h then 50000 else 20000
    let strCr : Int :=
      if g.year ≥ 2026 && !isPartYear && !isNonres && okGrossHh ≤ strLim then 40 * (nFilers + nKids)
      else 0
    let refTotal := eitcCr + strCr
    let totalCr := nonrefTotal + refTotal
    let mainCharge :=
      if g.year ≥ 2026 then
        charge .pit "Oklahoma individual income tax" stAgi (fun _ => taxable) (fun _ => grossTax)
          (credit := totalCr) (refundable := refTotal > 0) (level := .state)
          (statute := s!"68 O.S. §§ 2355(C)-(D), 2357(B)(1)-(2), 2357.43, 2357.601, 2357.801, 2358(A),(E),(F), 2358.5-1, 2358.7, 2362, 2368(C),(H), 5011-5013 (HB 2764 § 2): {g.year} Oklahoma income tax ({filing})")
      else
        let netTax := pos (grossTax - nonrefTotal) - refTotal
        charge .pit "Oklahoma individual income tax" stAgi (fun _ => taxable) (fun _ => netTax) (level := .state)
          (statute := s!"68 O.S. §§ 2355(C)-(D), 2357(B)(1)-(2), 2357.43, 2358(A),(E),(F), 2358.5-1, 2362 (HB 2764 § 2): {g.year} Oklahoma income tax ({filing})")
    -- 68 O.S. § 2385.2(C): 4% Oklahoma income tax withholding on gambling winnings
    let gWin := pos (TaxKernel.K.«gamblingWinnings».int h)
    let gambleCharges :=
      if g.year ≥ 2026 && gWin > 0 then
        [charge .pit "Oklahoma gambling winnings withholding" gWin id (fun x => divR .halfUp (pos x * 400) BP)
          (level := .state)
          (statute := "68 O.S. § 2385.2(C): 4% Oklahoma income tax withholding on gambling winnings")]
      else []
    -- 68 O.S. §§ 2385.7(A), 2385.9(A)-(B), 2385.13(A)-(C): estimated tax underpayment penalty (20% p.a.)
    -- required annual payment = lesser of 70% current tax or 100% prior-year tax; exempt if tax < $1,000, tax - wh < $500, or $0 prior-year resident tax
    let checkPen := g.year ≥ 2026 && (TaxKernel.K.«withholding».has h || TaxKernel.K.«stateWithholding».has h || TaxKernel.K.«estimatedTaxPaid».has h
      || TaxKernel.K.«computeUnderpaymentPenalty».bool h || TaxKernel.K.«underpaymentDays».int h > 0)
    let penCharges :=
      if !checkPen || TaxKernel.K.«farmer».bool h then []
      else
        let netTaxPos := pos (grossTax - totalCr)
        let wh := pos (TaxKernel.K.«stateWithholding».int h) + pos (TaxKernel.K.«withholding@amount».int h)
        let estPaid := pos (TaxKernel.K.«estimatedTaxPaid».int h)
        let zeroPriorOk := TaxKernel.K.«priorYearTax».has h && pos (TaxKernel.K.«priorYearTax».int h) == 0 && !isPartYear && !isNonres
        if netTaxPos < 1000 || pos (netTaxPos - wh) < 500 || zeroPriorOk then []
        else
          let req70 := divR .halfUp (netTaxPos * 70) 100
          let reqAnnual := if TaxKernel.K.«priorYearTax».has h then min req70 (pos (TaxKernel.K.«priorYearTax».int h)) else req70
          let underpay := pos (reqAnnual - wh - estPaid)
          let days := if TaxKernel.K.«underpaymentDays».int h > 0 then TaxKernel.K.«underpaymentDays».int h else 365
          let pen := if underpay ≤ 0 then 0 else divR .halfUp (underpay * 2000 * days) (BP * 365)
          if pen ≤ 0 then []
          else
            [charge .pit "Oklahoma income tax estimated underpayment penalty" underpay id (fun _ => pen)
              (level := .state)
              (statute := "68 O.S. §§ 2385.7(A), 2385.9(A)-(B), 2385.13(A)-(C): 20% per annum estimated tax underpayment penalty (required annual payment lesser of 70% current tax or 100% prior-year tax; exempt if tax < $1,000, tax less withholding < $500, or $0 prior-year full-year resident tax)")]
    [mainCharge] ++ gambleCharges ++ penCharges

def okCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2025 && g.year != 2026 then []
  else if g.year ≥ 2026 && !okHasExt g then UsGlobal.StateParams26.charges26 "OK" g
  else if g.year == 2025 && okSimpleScope g && !okHasExt g then
    let agi := gross g
    -- 2358(E)(2)(g)(1),both years: "Six Thousand Three Hundred Fifty
    -- Dollars ($6,350.00) for single";2358(E)(1)(a): "personal exemptions
    -- of One Thousand Dollars ($1,000.00)".
    let taxable := pos (agi - 6350 - 1000)
    [charge .pit "Oklahoma resident single regular income tax" agi (fun _ => taxable)
      (okSingleTax g.year) (level := .state)
      (statute := s!"68O.S.2355(C)(1),(D)(1),2358(E)(1)(a),(2)(g)(1);HB2764Section2: {g.year} full-year resident single wage-only aged18-64,6350standard deduction,1000personal exemption,year-specific marginal brackets; regular gross state tax before credits, whole-dollar interface rounding")]
  else okPitFull g

def okNotes (g : CanonGlobal) : List String :=
  if TaxKernel.K.«usState».str (hr g) != "OK" then [] else
  stPartYearNote g "Oklahoma" ++
    when (!okSimpleScope g || (g.year != 2025 && g.year != 2026))
      "1100 grade C: Oklahoma state income tax is unresolved for these facts; calculation covers2025/2026 full-year resident single wage-only filers aged18-64 without dependents or other adjustments" ++
    when (okSimpleScope g && (g.year == 2025 || g.year == 2026))
      "1100 grade C: Oklahoma regular gross state income tax is priced before credits using statutory brackets and whole-dollar interface rounding; state tax-table rounding, credits and other adjustments are not modelled"

/-- LouisianaR.S.47:32(A),293(9)(a),294(A)-(B),295(A),Act11(2024ThirdES)
Sections2,6: "rate of three percent on any amount ... of net income";
"applicable to taxable periods beginning on and after January1,2025".
Official enrolled HB10/Act11,read2026-11-28,operative strikes inspected:
https://legis.la.gov/Legis/ViewDocument.aspx?d=1391418
Held exchange/law/US/la_us_act11_243es.pdf,
SHA256496851ee53f73119f2e4189fc5857ced29d45d9e96dda7334b30b7b3044ac664.
2026 indexed amount from official DepartmentofRevenue IT540ESi2026,page2:
https://dam.ldr.la.gov/taxforms/IT540ESi-2026.pdf,fetched2026-11-28,
Last-Modified2026-01-15,SHA2565733a329213809222d304e87ab6ce17200790843490fc21240ce415ceb5947dd. -/
def laSingleDeduction (year : Nat) : Int :=
  -- R.S.47:294(A)(1),2025: "Single Individual and Married-Separate ... $12,500.00".
  -- 294(B): "Beginning January1,2026 ... adjusted annually";
  -- 2026IT540ESi,page2 line3: "Single ... $12,875".
  if year == 2026 then 12875 else 12500

def laCharges (g : CanonGlobal) : List Charge :=
  if !okSimpleScope g || (g.year != 2025 && g.year != 2026) then [] else
    let agi := gross g
    -- R.S.47:293(9)(a),294(A): wage-only resident tax-table income less standard deduction.
    let taxable := pos (agi - laSingleDeduction g.year)
    [charge .pit "Louisiana resident single regular income tax" agi (fun _ => taxable)
      -- R.S.47:32(A),bothyears:"rate of three percent";2026IT540ESi line5:"Multiply Line4 by .03".
      (fun b => divR .halfUp (b * 300) BP) (level := .state)
      (statute := s!"LouisianaR.S.47:32(A),293(9)(a),294(A)-(B),295(A);Act11(2024ThirdES)Sections2,6;2026LDRIT540ESi,page2:{g.year}full-yearresident single wage-only aged18-64,no otheradjustments,standarddeduction{laSingleDeduction g.year},3percentregular state gross component beforecredits;integerUSD interface rounding")]


/-- Louisiana 2026 personal and fiduciary income tax extensions (Act 11 of 2024 3rd ES;
    La. R.S. 47:32(A), 47:44.1(A), 47:116, 47:118, 47:293(9)-(10), 47:294(A)-(B),
    47:297.3, 47:297.14, 47:297.17, 47:297.25, 47:300.1, 47:300.3(3),
    47:6006, 47:6007, 47:6015, 47:6019, 47:6020, 47:6023;
    LDR RIB 25-012, RIB 26-007, RIB 26-011, RIB 26-019 (2026 retirement exemption $12,324),
    and 2026 IT-540ESi (standard deduction $12,875 single/MFS, $25,750 MFJ/HOH)).
    Delegates directly to `StateParams26.charges26 "LA" g` when none of the extension
    fields are present so existing 2026 household cases are unchanged. -/
def laCharges26 (g : CanonGlobal) : List Charge :=
  let h := hr g
  let ent := TaxKernel.K.«entityType».str h
  let isFiduciary := ent == "trust" || ent == "estate" || TaxKernel.K.«foreignTrustGrossElection».bool h
  let isNonres := TaxKernel.K.«residency».str h == "nonresident" || TaxKernel.K.«nonresident».bool h
  let hasExt :=
    TaxKernel.K.«pensionIncome».has h || TaxKernel.K.«spousePensionIncome».has h ||
    TaxKernel.K.«outOfStateMuniInterest».has h ||
    isNonres || TaxKernel.K.«laWages».has h || TaxKernel.K.«laIncome».has h ||
    TaxKernel.K.«bonusDepreciation».has h || TaxKernel.K.«reAmortization».has h || TaxKernel.K.«researchAmortization».has h ||
    TaxKernel.K.«sBankIncome».has h || TaxKernel.K.«ptetIncome».has h || TaxKernel.K.«pteExclusion».has h || TaxKernel.K.«militarySurvivorBenefits».has h ||
    isFiduciary ||
    TaxKernel.K.«estimatedTaxPaid».has h || TaxKernel.K.«computeUnderpaymentPenalty».bool h || TaxKernel.K.«underpaymentDays».int h > 0 ||
    TaxKernel.K.«historicRehabCredit».has h || TaxKernel.K.«filmCredit».has h || TaxKernel.K.«motionPictureCredit».has h ||
    TaxKernel.K.«rdCredit».has h || TaxKernel.K.«researchCredit».has h || TaxKernel.K.«angelInvestorCredit».has h ||
    TaxKernel.K.«soundRecordingCredit».has h || TaxKernel.K.«inventoryTaxCredit».has h
  if !hasExt then
    UsGlobal.StateParams26.charges26 "LA" g
  else if isFiduciary then
    -- La. R.S. 47:300.1, 47:300.3(3); Act 11 (2024 3rd ES) §2: flat 3% on fiduciary taxable income
    -- (or optional 3% on LA gross income for qualifying foreign trusts under R.S. 47:300.3(3)).
    let useGross := TaxKernel.K.«foreignTrustGrossElection».bool h
    let base := if useGross then pos (TaxKernel.K.«laGrossIncome».int h) else pos (TaxKernel.K.«taxableIncome».int h)
    let tax := divR .halfUp (base * 300) BP
    let nonref :=
      pos (TaxKernel.K.«historicRehabCredit».int h) + pos (TaxKernel.K.«filmCredit».int h) +
      pos (TaxKernel.K.«motionPictureCredit».int h) + pos (TaxKernel.K.«rdCredit».int h) +
      pos (TaxKernel.K.«researchCredit».int h) + pos (TaxKernel.K.«angelInvestorCredit».int h) +
      pos (TaxKernel.K.«soundRecordingCredit».int h)
    let cr := min tax nonref
    [charge .pit "Louisiana fiduciary income tax" base id (fun _ => tax)
      (credit := cr) (refundable := false) (level := .state)
      (statute := "La. R.S. 47:300.1, 47:300.3(3); Act 11 (2024 3rd ES) §2; LDR RIB 25-012: 2026 flat 3% fiduciary income tax on estates and trusts (R.S. 47:6006 inventory credit not available to estates/trusts per RIB 26-011)")]
  else
    let married := g.household.married
    let adults := g.household.adults
    let kids := g.household.children
    let isHoh := !married && (TaxKernel.K.«headOfHousehold».bool h || TaxKernel.K.«filingStatus».str h == "hoh" ||
      (adults.length == 1 && kids.any (fun c => c.age < 19)))
    -- 2026 LDR IT-540ESi: standard deduction $12,875 (Single/MFS), $25,750 (MFJ/HOH)
    let stdDed : Int := if married || isHoh then 25750 else 12875
    let topWages := pos (TaxKernel.K.«wages».int h)
    let topBiz := pos (TaxKernel.K.«businessIncome».int h)
    let topPen := pos (TaxKernel.K.«pensionIncome».int h)
    let topSpousePen := pos (TaxKernel.K.«spousePensionIncome».int h)
    let fedAgi := g.household.gross + topWages + topBiz + topPen + topSpousePen
    -- La. R.S. 47:44.1(A); Act 11 (2024 3rd ES) §2; LDR RIB 26-019 (Sept 28, 2026):
    -- 2026 retirement income exemption is $12,324 per individual age 65+ (indexed from $12,000 by 2.7% CPI-U).
    let age1 : Int := match adults with
      | a :: _ => a.age
      | [] => TaxKernel.K.«age».int h
    let age2 : Int := match adults with
      | _ :: b :: _ => b.age
      | _ => TaxKernel.K.«spouseAge».int h
    let pen1 := topPen + (match adults with | a :: _ => pos a.pension | [] => 0)
    let pen2 := topSpousePen + (match adults with | _ :: b :: _ => pos b.pension | _ => 0)
    let retExcl :=
      (if age1 >= 65 then min 12324 pen1 else 0) +
      (if married && age2 >= 65 then min 12324 pen2 else 0)
    -- La. R.S. 47:293(9)(a): add post-1980 non-Louisiana municipal bond interest to federal AGI.
    let addMuni :=
      (if TaxKernel.K.«muniBondPre1980».bool h then 0 else pos (TaxKernel.K.«outOfStateMuniInterest».int h)) +
      pos (TaxKernel.K.«otherStateMuniInterest».int h) + pos (TaxKernel.K.«municipalBondInterestOutOfState».int h)
    -- La. R.S. 47:297.25; Act 11 (2024 3rd ES) §2; LDR RIB 25-012:
    -- 100% bonus depreciation (IRC §168(k)) and R&E amortization (IRC §174) deduction.
    let deprDed := pos (TaxKernel.K.«bonusDepreciation».int h) + pos (TaxKernel.K.«reAmortization».int h) +
      pos (TaxKernel.K.«researchAmortization».int h)
    -- La. R.S. 47:293(9)(a)(vii),(xviii),(xxi); 47:297.3, 47:297.14, 47:297.17; LDR RIB 26-007:
    -- S-bank income, PTET-taxed pass-through income, and military survivor benefit exclusions.
    let specialExcl := pos (TaxKernel.K.«sBankIncome».int h) + pos (TaxKernel.K.«ptetIncome».int h) +
      pos (TaxKernel.K.«pteExclusion».int h) + pos (TaxKernel.K.«militarySurvivorBenefits».int h)
    let (baseInc, taxable) :=
      if isNonres then
        -- La. R.S. 47:293(10): nonresident tax table income = LA income less proportionate
        -- deductions and R.S. 47:294 standard deduction (ratio = min(1, LA income / federal AGI)).
        let laInc := pos (TaxKernel.K.«laWages».int h) + pos (TaxKernel.K.«laIncome».int h)
        let denom := max laInc fedAgi
        let totalDed := stdDed + deprDed + specialExcl + retExcl
        let proratedDed := if denom <= 0 then 0 else divR .halfUp (totalDed * min laInc denom) denom
        (laInc, pos (laInc - proratedDed))
      else
        let laAgi := pos (fedAgi + addMuni - retExcl - deprDed - specialExcl)
        (laAgi, pos (laAgi - stdDed))
    -- La. R.S. 47:32(A), 47:295(A): flat 3% individual income tax rate.
    let regTax := divR .halfUp (taxable * 300) BP
    -- La. R.S. 47:6007, 47:6015, 47:6019, 47:6020, 47:6023: nonrefundable business/transferable credits.
    let nonrefCredits :=
      pos (TaxKernel.K.«historicRehabCredit».int h) + pos (TaxKernel.K.«filmCredit».int h) +
      pos (TaxKernel.K.«motionPictureCredit».int h) + pos (TaxKernel.K.«rdCredit».int h) +
      pos (TaxKernel.K.«researchCredit».int h) + pos (TaxKernel.K.«angelInvestorCredit».int h) +
      pos (TaxKernel.K.«soundRecordingCredit».int h)
    let nonrefApplied := min regTax nonrefCredits
    let taxAfterNonref := regTax - nonrefApplied
    -- La. R.S. 47:6006; LDR RIB 26-011: inventory tax credit for individuals/PTEs
    -- (100% refundable of excess if <= $10,000; 75% refundable of excess if <= $1,000,000).
    let invCr := pos (TaxKernel.K.«inventoryTaxCredit».int h)
    let invOffset := min taxAfterNonref invCr
    let invExcess := invCr - invOffset
    let invRefund :=
      if invExcess <= 0 then 0
      else if invCr <= 10000 then invExcess
      else if invCr <= 1000000 then divR .halfUp (invExcess * 75) 100
      else 0
    let totalCredit := nonrefApplied + invOffset + invRefund
    let mainCharge :=
      charge .pit "Louisiana income tax" baseInc (fun _ => taxable) (fun _ => regTax)
        (credit := totalCredit) (refundable := invRefund > 0) (level := .state)
        (statute := "La. R.S. 47:32(A), 47:44.1(A), 47:293(9)-(10), 47:294, 47:297.3, 47:297.14, 47:297.17, 47:297.25, 47:6006-47:6023; Act 11 (2024 3rd ES); LDR RIB 25-012, RIB 26-007, RIB 26-011, RIB 26-019; 2026 IT-540ESi")
    -- La. R.S. 47:116, 47:118; 2026 IT-540ESi: estimated tax underpayment penalty (12% per annum)
    -- when tax after credits and withholding exceeds $1,000 ($2,000 MFJ).
    let checkPen := TaxKernel.K.«estimatedTaxPaid».has h || TaxKernel.K.«computeUnderpaymentPenalty».bool h || TaxKernel.K.«underpaymentDays».int h > 0
    if !checkPen then
      [mainCharge]
    else
      let netTaxAfterCr := pos (regTax - totalCredit)
      let wh := pos (TaxKernel.K.«stateWithholding».int h) + pos (TaxKernel.K.«withholding@amount».int h)
      let threshold : Int := if married then 2000 else 1000
      if pos (netTaxAfterCr - wh) <= threshold then
        [mainCharge]
      else
        let estPaid := pos (TaxKernel.K.«estimatedTaxPaid».int h)
        let req90 := divR .halfUp (netTaxAfterCr * 90) 100
        let reqAnnual := if TaxKernel.K.«priorYearTax».has h then min req90 (pos (TaxKernel.K.«priorYearTax».int h)) else req90
        let underpay := pos (reqAnnual - wh - estPaid)
        let days := if TaxKernel.K.«underpaymentDays».int h > 0 then TaxKernel.K.«underpaymentDays».int h else 365
        let pen := if underpay <= 0 then 0 else divR .halfUp (underpay * 1200 * days) (BP * 365)
        if pen <= 0 then [mainCharge]
        else
          [mainCharge,
           charge .pit "Louisiana income tax estimated underpayment penalty" underpay id (fun _ => pen)
             (level := .state)
             (statute := "La. R.S. 47:116, 47:118; 2026 LDR IT-540ESi: 12% per annum penalty on estimated tax underpayment (required annual payment lesser of 90% current tax or 100% prior-year tax when net tax after withholding exceeds $1,000 single / $2,000 MFJ)")]

def laNotes (g : CanonGlobal) : List String :=
  if TaxKernel.K.«usState».str (hr g) != "LA" then [] else
    when (!okSimpleScope g || (g.year != 2025 && g.year != 2026))
      "1100 grade C: Louisiana income tax is unresolved for these facts; calculation covers2025/2026 full-year resident single wage-only filers aged18-64 without dependents or other adjustments" ++
    when (okSimpleScope g && (g.year == 2025 || g.year == 2026))
      s!"1100 grade C: Louisiana regular gross state income tax beforecredits is {pos (gross g - laSingleDeduction g.year) * 3} cents; charge fields use integerUSD display rounding. Tax-table rounding,credits and other adjustments are not modelled;2026deduction is the publishedLDRestimated-tax amount"

/-- K.S.A.79-32,110(a)(2)(B),116,119(c)(2),121(a)(2): state-level Kansas
resident single ordinary wage income in 2025 and 2026, no special adjustments.
Official Revisor current consolidations read2026-11-28; nonindexed amounts:
https://ksrevisor.gov/statutes/chapters/ch79/079_032_0110.html
Held exchange/law/US/ks_us_law32110.body,
SHA256824d6a2e7996da647e12c4041cc57c7f909ca61bbf52be1a673ea837109dbae0.
https://www.ksrevisor.gov/statutes/chapters/ch79/079_032_0116.html
Held jobs/ownus/ks-32116.html,fetched2026-11-28,
SHA256f8156e5a0ab0757cc837d8cad1239470bd6bb1c7ece36f1a38d5409dc026d425.
https://ksrevisor.gov/statutes/chapters/ch79/079_032_0119.html
Held exchange/law/US/ks_us_law32119.body,
SHA2563269ac2b683e8403647b4eb33cfa2e593a120282cf60623be71b3202f75be00c.
https://ksrevisor.gov/statutes/chapters/ch79/079_032_0121.html
Held exchange/law/US/ks_us_law32121.body,
SHA256e77bd7c12fa44bc981e6b2555129b48abb619d64568d48cd75fe901878d2998e.
Current110/119 statutory history includes2024SpecialSession,ch1; current121
includes2026ch155Section24,July1; quoted single exemption expressly applies
"For tax year2025,and all tax years thereafter". Other classes remain unresolved. -/
def ksSingleTax (taxable : Int) : Int :=
  let x := pos taxable
  -- 79-32,110(a)(2)(B),bothyears: "Not over $23,000 ...5.2%";
  -- "Over $23,000 ...$1,196 plus5.58% of excess over $23,000".
  divR .halfUp (520 * min x 23000 + 558 * pos (x - 23000)) BP

def ksCharges (g : CanonGlobal) : List Charge :=
  if !okSimpleScope g || (g.year != 2025 && g.year != 2026) then [] else
    let agi := gross g
    -- 79-32,116: "adjusted gross income less ...deductions ...personal exemptions".
    -- 79-32,119(c)(2),2025/2026: "Single individual filing status,$3,605";
    -- 79-32,121(a)(2),2025/2026: "a personal exemption of $9,160".
    let taxable := pos (agi - 3605 - 9160)
    [charge .pit "Kansas resident single regular income tax" agi (fun _ => taxable)
      ksSingleTax (level := .state)
      (statute := s!"K.S.A.79-32,110(a)(2)(B),116,119(c)(2),121(a)(2):{g.year}full-year resident single wage-only aged18-64,no dependents or other adjustments,3605standard deduction,9160personal exemption,5.2percent first23000taxable then5.58percent;regular gross state component before credits,integerUSD display rounding")]

def ksNotes (g : CanonGlobal) : List String :=
  if TaxKernel.K.«usState».str (hr g) != "KS" then [] else
  stPartYearNote g "Kansas" ++
    when (!okSimpleScope g || (g.year != 2025 && g.year != 2026))
      "1100 grade C: Kansas income tax is unresolved for these facts; calculation covers2025/2026 full-year resident single wage-only filers aged18-64 without dependents,dependent status or other adjustments" ++
    when (okSimpleScope g && (g.year == 2025 || g.year == 2026))
      "1100 grade C: Kansas regular state income tax is priced from statutory brackets under stated full-year residency; other residency/source facts,credits,additional exemptions,other adjustments and statutory tax-table settlement rounding are not modelled;integerUSD charge fields use half-up display rounding"

/-- Typed end-of-year household blindness fact; absence and non-Booleans remain unknown.
30Del.C.1108(b)(3): "taxpayer who is blind at the close of the taxable year";
IRC63(f)(2)(A): "he is blind at the close of the taxable year", incorporated in
Montana federal taxable income by MCA15-30-2120(1), both2025/2026.
Official held Delaware sc02 SHA2567a336a49f12f9deb685a088634974c34df460487e553b6c4f4f84ed0a3bd62f5;
GPOUSCODE2024sec63 SHA2561f095b810947b437cbac8e1e2b2321a8257697a377645a837f036d69eb1e470d;
read2026-11-28. No year-indexed additional amount is priced here. -/
def stateBlindStatus (g : CanonGlobal) : Option Bool :=
  match (hr g).getObjValD TaxKernel.K.«blind».name with
  | .bool b => some b
  | _ => none

def stateBlindNotes (g : CanonGlobal) (state provision : String) : List String :=
  match stateBlindStatus g with
  | none => [s!"1100 grade C: {state} income tax unresolved: household blind must explicitly be a Boolean stating blindness at the close of the tax year under{provision}; missing charge does not determine zero liability"]
  | some true => [s!"1100 grade C: {state} income tax unresolved for blind=true: the additional deduction under{provision} is not modelled; missing charge does not determine zero liability"]
  | some false => []

/-- Montana resident single regular tax, ordinary wages and ordinary net long-term gains only.
MCA15-30-2103(1)(c),(2)(c),15-30-2120(1); SB121(2023)sec1 and HB337(2025)secs1,5-7.
Official enrolled PDFs: bearbeta.legmt.gov/docs/v1/documents/getContent?documentId=3049
SHA256 b4bd53da0685ed37a14e67f6a4f0220ff328ebf11dbd7d0c5b3b46d89d119410;
documentId=327872 SHA256 bccb397fbcd6f5cce3640ea3a3704af4ebe67e7368ffd217c7bd8552e5b1381c.
2025 indexed amounts: revenue.mt.gov/taxes/tax-tables-and-deductions/2025, read2026-11-28,
SHA256 1f3d25872a7a8266f751e7597ad694f6866212c3e49ba94bdf525c5d57946d85.
2026 HB337sec1 applies only to2026 undersec6; sec2 starts2027 and is not carried into2026. -/
def jsonZeroOrAbsent (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .error _ => true
  | .ok .null => true
  | .ok (.num n) => n.mantissa == 0
  | .ok _ => false

def mtSimpleScope (g : CanonGlobal) : Bool :=
  let h := hr g
  let adults := arr (h.getObjValD TaxKernel.K.«adults».name)
  adults.length == 1 && !g.household.married && g.household.children.isEmpty
    && g.incomes.isEmpty
    && mdOnlyKeys g.raw [TaxKernel.K.«id».name, TaxKernel.K.«year».name, TaxKernel.K.«country».name, TaxKernel.K.«entity».name, TaxKernel.K.«household».name, TaxKernel.K.«schema».name, TaxKernel.K.«kind».name]
    && mdOnlyKeys h ["id", "year", "country", "kind", "usState", "adults", "capitalGains", "married", "children", "blind",
      "interest", "dividends", "rentalIncome", "charitable", "pensionContributions"]
    && ["interest", "dividends", "rentalIncome", "charitable", "pensionContributions"].all (jsonZeroOrAbsent h)
    && stateBlindStatus g == some false -- IRC63(f)(2)(A), MCA15-30-2120(1); both2025/2026.
    && adults.all (fun a => mdOnlyKeys a [TaxKernel.K.«id».name, TaxKernel.K.«age».name, TaxKernel.K.«wages».name, TaxKernel.K.«selfEmployment».name, TaxKernel.K.«pension».name, TaxKernel.K.«companyCarListPrice».name]
      && ["selfEmployment", "pension", "companyCarListPrice"].all (jsonZeroOrAbsent a)
      && TaxKernel.K.«age».int a >= 18 && TaxKernel.K.«age».int a < 65 && TaxKernel.K.«wages».int a >= 0)
    && TaxKernel.K.«capitalGains».int h >= 0

def mtBracketNumerator (year : Nat) (threshold taxable netGain : Int) : Int :=
  let gain := min (pos taxable) (pos netGain)
  let ordinary := pos taxable - gain
  -- MCA15-30-2103(2): "3.0%" within the bracket less nonqualified taxable income;
  -- "all of the net long-term capital gains are taxed at 4.1%" when ordinary reaches the bracket.
  let lowerGain := min gain (pos (threshold - ordinary))
  min ordinary threshold * 470 + pos (ordinary - threshold) * (if year == 2026 then 565 else 590)
    + lowerGain * 300 + (gain - lowerGain) * 410

def mtSingleNumerator (year : Nat) (taxable netGain : Int) : Int :=
  -- MCA15-30-2103(1)(c): "4.7%" then "5.9%" in2025; "5.65%" in2026.
  -- DOR2025: "First $21,100"; HB337sec1(1)(c): "on the first ... $47,500" in2026.
  mtBracketNumerator year (if year == 2026 then 47500 else 21100) taxable netGain

def mtCharges (g : CanonGlobal) : List Charge :=
  let h := hr g
  let isMfs := g.household.married && (TaxKernel.K.«filingSeparately».bool h || TaxKernel.K.«filingStatus».str h == "mfs")
  let isExplicitHoh := !g.household.married && (TaxKernel.K.«headOfHousehold».bool h || TaxKernel.K.«filingStatus».str h == "hoh")
  if g.year == 2025 && isMfs then
    -- MCA 15-30-2103(1)(d), (2)(d) (2023 SB 121 sec 1): 2025 married filing separately uses the $21,100
    -- first-bracket threshold (4.7% up to $21,100, 5.9% over $21,100; net LTCG 3.0% / 4.1%).
    -- Federal standard deduction for MFS in 2025 is $15,750 (IRC 63(c)(2), Rev. Proc. 2025-32 sec 4.14).
    let a0 := match g.household.adults.head? with
      | some a => pos a.wages + pos a.selfEmployment + pos a.pension
      | none => 0
    let agi := if g.household.adults.length <= 1 then gross g
      else a0 + pos g.household.interest + pos g.household.dividends + pos g.household.capitalGains + pos g.household.rentalIncome
    let deduction : Int := 15750
    let taxable := pos (agi - deduction)
    [charge .pit "Montana income tax (married filing separately)" agi (fun _ => taxable)
      (fun b => divR .halfUp (mtSingleNumerator 2025 b g.household.capitalGains) BP)
      (level := .state)
      (statute := "MCA 15-30-2103(1)(d), (2)(d), 15-30-2120(1); 2023 SB 121 sec 1 (2025): married filing separately 4.7% on first $21,100 and 5.9% on excess (net LTCG 3.0% / 4.1%), federal MFS standard deduction $15,750")]
  else if g.year == 2025 && g.household.married && !isMfs then
    -- MCA 15-30-2103(1)(a), (2)(a) (2023 SB 121 sec 1); MT DOR 2025 Tax Tables & 2025 Form 2 Instructions:
    -- 2025 MFJ/surviving spouse "First $42,200" at 4.7%, excess at 5.9%;
    -- net LTCG 3.0% up to $42,200 minus ordinary, 4.1% above. Federal 2025 MFJ standard deduction $31,500 (IRC 63(c)(2), Rev. Proc. 2025-32 sec 4.14).
    let agi := gross g
    let deduction : Int := 31500
    let taxable := pos (agi - deduction)
    [charge .pit "Montana income tax (married filing jointly)" agi (fun _ => taxable)
      (fun b => divR .halfUp (mtBracketNumerator 2025 42200 b g.household.capitalGains) BP)
      (level := .state)
      (statute := "MCA 15-30-2103(1)(a), (2)(a), 15-30-2120(1); 2023 SB 121 sec 1; MT DOR 2025 Form 2: married filing jointly 4.7% on first $42,200 and 5.9% on excess (net LTCG 3.0% / 4.1%), federal MFJ standard deduction $31,500")]
  else if g.year == 2025 && isExplicitHoh then
    -- MCA 15-30-2103(1)(b), (2)(b) (2023 SB 121 sec 1); MT DOR 2025 Tax Tables & 2025 Form 2 Instructions:
    -- 2025 head of household "First $31,700" at 4.7%, excess at 5.9%;
    -- net LTCG 3.0% up to $31,700 minus ordinary, 4.1% above. Federal 2025 HoH standard deduction $23,625 (IRC 63(c)(2), Rev. Proc. 2025-32 sec 4.14).
    let agi := gross g
    let deduction : Int := 23625
    let taxable := pos (agi - deduction)
    [charge .pit "Montana income tax (head of household)" agi (fun _ => taxable)
      (fun b => divR .halfUp (mtBracketNumerator 2025 31700 b g.household.capitalGains) BP)
      (level := .state)
      (statute := "MCA 15-30-2103(1)(b), (2)(b), 15-30-2120(1); 2023 SB 121 sec 1; MT DOR 2025 Form 2: head of household 4.7% on first $31,700 and 5.9% on excess (net LTCG 3.0% / 4.1%), federal HoH standard deduction $23,625")]
  else if !mtSimpleScope g || (g.year != 2025 && g.year != 2026) then [] else
    let agi := gross g
    -- MCA15-30-2120(1): additions/subtractions "from federal taxable income".
    -- No adjustments in this wage/gain scope. IRC63(c), RP2025-32secs3.01/4.14:
    -- "$15,750" for2025 and "$16,100" for2026, unmarried standard deduction.
    let deduction : Int := if g.year == 2026 then 16100 else 15750
    let taxable := pos (agi - deduction)
    [charge .pit "Montana resident single regular income tax" agi (fun _ => taxable)
      (fun b => divR .halfUp (mtSingleNumerator g.year b g.household.capitalGains) BP)
      (level := .state)
      (statute := s!"MCA15-30-2103(1)(c),(2)(c),15-30-2120(1);SB121(2023)sec1,HB337(2025)secs1,5-7;{g.year}: full-year resident single aged18-64, explicit blind=false, ordinary wages/net long-term gains, federal standard deduction, no state adjustments; gross regular state tax before credits; ordinary and gain components combined before integerUSD display rounding")]

/-- Montana 2026 personal income tax statutory rules beyond the base `StateParams26.pMT` engine:
- MCA 15-30-2103(1)-(2) (2025 HB 337 secs 1, 4, eff. Jan 1, 2026): ordinary rates 4.7% / 5.65% and preferential
  net long-term capital gains rates 3.0% / 4.1% across all filing statuses (MFJ $95,000, HoH $71,250, Single/MFS $47,500).
- MCA 15-30-2120(2): additions to federal taxable income (non-MT municipal interest (2)(a), S-corp federal tax (2)(b),
  nonqualified MSA/homebuyer withdrawals (2)(g)-(h), IRC 199A QBI deduction (2)(i), itemized state income tax capped at
  excess over federal standard deduction (2)(j), PTET add-back (2)(k)).
- MCA 15-30-2120(3), (5), (6), (8)-(9): subtractions from federal taxable income (U.S. obligations and railroad retirement
  (3)(b), active-duty military pay (3)(c), Montana MSA contributions up to statutory base $4,500 per 15-61-202(2)(a)(i)
  plus earnings (3)(d)/(f) [CPI inflation adjustment noted], mobile home park sale gain (3)(l), military pension up to
  lesser of MT-source wages or 50% of military pension plus 50% survivor benefits (3)(n)/(8)-(9), ammunition manufacturing/loan
  income (3)(p)-(q), 529 contributions up to $4,500/$9,000 statutory base (5)(a) [post-2025 CPI adjustment in (11) noted],
  ABLE contributions up to $3,000/$6,000 (6)(a)).
- MCA 15-30-2318 (2025 HB 337 sec 3): refundable MT EITC = 20% of federal EITC for residents (not MFS).
- MCA 15-30-2302: nonrefundable resident credit for income taxes paid to other states, capped at MT tax * other-state ratio.
- MCA 15-30-2104(1)(a) & (2): nonresident apportionment ratio (MT-source / total income) and optional 0.5% gross sales
  election for nonresidents whose only Montana activity is sales not exceeding $100,000.
Delegates unchanged to `StateParams26.charges26 "MT" g` when none of these extension facts are present. -/
def mtCharges26 (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := hr g
  let ra := routedAdd g
  let mfs := g.household.married && (TaxKernel.K.«filingSeparately».bool h || TaxKernel.K.«filingStatus».str h == "mfs")
  let autoHoh := !g.household.married && g.household.adults.length == 1 && g.household.children.any (fun c => c.age < 19)
  let explicitHoh := !g.household.married && !autoHoh && (TaxKernel.K.«headOfHousehold».bool h || TaxKernel.K.«filingStatus».str h == "hoh")
  let isNonres := TaxKernel.K.«nonresident».bool h ||
    (match h.getObjVal? TaxKernel.K.«resident».name with | .ok (.bool false) => true | _ => false)
  let mtGrossSales := pos (TaxKernel.K.«mtGrossSales».int h)
  let hasSalesElec := (isNonres || TaxKernel.K.«mtSalesOnly».bool h) && mtGrossSales > 0 && mtGrossSales ≤ 100000
  let ltcgField := max (pos (TaxKernel.K.«ltcg».int h)) (max (pos (TaxKernel.K.«netLongTermCapitalGains».int h)) (pos (TaxKernel.K.«longTermCapitalGains».int h)))
  let hasGain := ltcgField > 0
  let hasItemAdd := TaxKernel.K.«stateIncomeTaxPaid».int h > 0 || TaxKernel.K.«stateIncomeTaxDeducted».int h > 0
  let hasOtherCr := TaxKernel.K.«otherStateTaxPaid».int h > 0
  let modKeys := [
    "qbiDeduction", "ptetAddback", "scorpFederalTaxPaid",
    "nonqualifiedMsaWithdrawal", "nonqualifiedHomebuyerWithdrawal",
    "usTreasuryInterest", "railroadRetirement", "activeDutyMilitaryPay",
    "militaryPension", "militarySurvivorBenefits",
    "mtMsaContribution", "mtMsaEarnings", "mtHomebuyerEarnings",
    "plan529Contribution", "ableContribution",
    "mobileHomeParkSaleGain", "ammoManufacturingIncome", "ammoLoanIncome"
  ]
  let hasMods := modKeys.any (fun k => intField h k > 0)
  let adultsJson := arr (h.getObjValD TaxKernel.K.«adults».name)
  let blindAdultCount := (adultsJson.filter (fun a => TaxKernel.K.«blind».bool a)).length
  let blindCount : Nat := if blindAdultCount > 0 then blindAdultCount else if TaxKernel.K.«blind».bool h then 1 else 0
  let hasBlind := blindCount > 0
  let volAdultCount := (adultsJson.filter (fun a => TaxKernel.K.«volunteerFirefighter».bool a || TaxKernel.K.«volunteerEmt».bool a || TaxKernel.K.«volunteerEmergencyCareProvider».bool a)).length
  let volFfCount : Nat := if volAdultCount > 0 then volAdultCount else if TaxKernel.K.«volunteerFirefighter».bool h || TaxKernel.K.«volunteerEmt».bool h || TaxKernel.K.«volunteerEmergencyCareProvider».bool h then 1 else 0
  let hasVolFf := volFfCount > 0
  let hasMtExt := mfs || explicitHoh || isNonres || hasSalesElec || hasGain || hasItemAdd || hasOtherCr || hasMods || hasBlind || hasVolFf
  if !hasMtExt then UsGlobal.StateParams26.charges26 "MT" g
  else if hasSalesElec then
    -- MCA 15-30-2104(2): optional 0.5% tax on Montana gross sales <= $100,000 when only activity in Montana is sales
    let tax := divR .halfUp (mtGrossSales * 50) BP
    [charge .pit "Montana income tax (nonresident gross sales election)" mtGrossSales (fun _ => mtGrossSales) (fun _ => tax)
      (level := .state)
      (statute := "MCA 15-30-2104(2) (2026): nonresident whose only Montana activity consists of sales and whose gross sales in Montana do not exceed $100,000 may elect to pay 0.5% on gross sales in Montana")]
  else
    match UsGlobal.StateEngine26.fed26? g g.raw with
    | none => []
    | some f =>
      let hoh := autoHoh || explicitHoh
      let mfj := g.household.married && !mfs
      let filing : UsGlobal.StateEngine26.StFiling := if mfs then UsGlobal.StateEngine26.StFiling.mfs else if mfj then UsGlobal.StateEngine26.StFiling.mfj else if hoh then UsGlobal.StateEngine26.StFiling.hoh else UsGlobal.StateEngine26.StFiling.single
      -- IRC 63(c)(2), (f)(2), Rev. Proc. 2025-32 secs 3.01, 4.14(3) (2026):
      -- single/MFS $16,100, HoH $24,150, MFJ $32,200; blind addition $2,050 unmarried / $1,650 married per blind spouse
      let blindAddPer : Int := if g.household.married then 1650 else 2050
      let blindAdd : Int := Int.ofNat blindCount * blindAddPer
      let fedStd : Int := if mfs then 16100 else if explicitHoh then 24150 else f.std
      let fedStdWithBlind : Int := fedStd + blindAdd
      let rawItem := pos (TaxKernel.K.«itemizedDeductions».int h)
      let effItem := max (pos f.itemized) rawItem
      let extraLtcg := pos (ltcgField - pos (g.household.capitalGains + ra.capitalGains))
      let effAgi := f.agi + extraLtcg
      let origDed := max fedStd (pos f.itemized)
      let newDed := max fedStdWithBlind effItem
      let baseTi : Int :=
        if mfs || explicitHoh || extraLtcg > 0 then pos (effAgi - newDed)
        else pos (f.ti - pos (newDed - origDed))
      -- MCA 15-30-2120(2) additions to federal taxable income
      let addMuni := pos (TaxKernel.K.«otherStateMuniInterest».int h) + pos (TaxKernel.K.«municipalBondInterestOutOfState».int h)
      let addScorp := pos (TaxKernel.K.«scorpFederalTaxPaid».int h)
      let addNonqual := pos (TaxKernel.K.«nonqualifiedMsaWithdrawal».int h) + pos (TaxKernel.K.«nonqualifiedHomebuyerWithdrawal».int h)
      let addQbi := pos (TaxKernel.K.«qbiDeduction».int h)
      let sitDed := max (pos (TaxKernel.K.«stateIncomeTaxPaid».int h)) (pos (TaxKernel.K.«stateIncomeTaxDeducted».int h))
      let addSit := if effItem > fedStd then min sitDed (pos (effItem - fedStdWithBlind)) else 0
      let addPtet := pos (TaxKernel.K.«ptetAddback».int h)
      let additions := addMuni + addScorp + addNonqual + addQbi + addSit + addPtet
      -- MCA 15-30-2120(3), (5), (6), (8)-(9) subtractions from federal taxable income
      let usInt := pos (TaxKernel.K.«usBondInterest».int h) + pos (TaxKernel.K.«usTreasuryInterest».int h)
      let totInt := pos (g.household.interest + ra.interest)
      let subUsBond := if totInt > 0 then min usInt totInt else usInt
      let subRailroad := pos (TaxKernel.K.«railroadRetirement».int h)
      let subMilActive := pos (TaxKernel.K.«activeDutyMilitaryPay».int h)
      let subMsa := min 4500 (pos (TaxKernel.K.«mtMsaContribution».int h)) + pos (TaxKernel.K.«mtMsaEarnings».int h) + pos (TaxKernel.K.«mtHomebuyerEarnings».int h)
      let mtWages := if TaxKernel.K.«mtSourceWages».int h > 0 then pos (TaxKernel.K.«mtSourceWages».int h)
        else isum (g.household.adults.map (fun a => pos a.wages))
      let subMilPen := min mtWages (pos (TaxKernel.K.«militaryPension».int h) / 2) + pos (TaxKernel.K.«militarySurvivorBenefits».int h) / 2
      let cap529 : Int := if mfj then 9000 else 4500
      let sub529 := min cap529 (pos (TaxKernel.K.«plan529Contribution».int h))
      let capAble : Int := if mfj then 6000 else 3000
      let subAble := min capAble (pos (TaxKernel.K.«ableContribution».int h))
      -- MCA 15-30-2120(3)(o), (7), (10) (2025 HB 129, eff. TY 2026); MT DOR Publication 1 (2026) pp. 1, 9:
      -- "$3,000" subtraction per qualified volunteer firefighter or volunteer emergency care provider.
      let subVolFf : Int := Int.ofNat volFfCount * 3000
      let subSpecial := pos (TaxKernel.K.«mobileHomeParkSaleGain».int h) + pos (TaxKernel.K.«ammoManufacturingIncome».int h) + pos (TaxKernel.K.«ammoLoanIncome».int h) + subVolFf
      let subtractions := subUsBond + subRailroad + subMilActive + subMsa + subMilPen + sub529 + subAble + subSpecial
      let mtTaxable := pos (baseTi + additions - subtractions)
      -- MCA 15-30-2103(1)-(2), 2025 HB 337 sec 1: ordinary 4.7%/5.65%, net LTCG 3.0%/4.1%
      let thr : Int := if mfj then 95000 else if hoh then 71250 else 47500
      let netGain := min mtTaxable ltcgField
      let ordinary := mtTaxable - netGain
      let lowerGain := min netGain (pos (thr - ordinary))
      let taxNum := min ordinary thr * 470 + pos (ordinary - thr) * 565 + lowerGain * 300 + (netGain - lowerGain) * 410
      let resGross := divR .halfUp taxNum BP
      let totInc := max (pos effAgi) (pos (gross g + extraLtcg))
      if isNonres then
        -- MCA 15-30-2104(1)(a): nonresident ratio of Montana-source income to total income
        let mtSrc := pos (TaxKernel.K.«mtSourceIncome».int h) + pos (TaxKernel.K.«mtSourceWages».int h)
        let nrTax := if totInc ≤ 0 then 0 else divR .halfUp (resGross * min mtSrc totInc) totInc
        [charge .pit "Montana income tax (nonresident)" mtSrc (fun _ => mtTaxable) (fun _ => nrTax)
          (level := .state)
          (statute := s!"MCA 15-30-2103, 15-30-2104(1)(a) (2026): nonresident tax = resident tax {resGross} * (MT-source {mtSrc} / total {totInc}) = {nrTax}")]
      else
        -- MCA 15-30-2318 (HB 337 sec 3): refundable MT EITC = 20% of federal EITC (residents, not MFS)
        let mtEitc : Int := if mfs then 0 else divR .halfUp (pos f.eitc * 2000) BP
        -- MCA 15-30-2302: nonrefundable resident credit for income tax paid to another state
        let otherPaid := pos (TaxKernel.K.«otherStateTaxPaid».int h)
        let otherInc := pos (TaxKernel.K.«otherStateIncome».int h) + pos (TaxKernel.K.«otherStateSourceIncome».int h)
        let otherCap := if otherInc > 0 && totInc > 0 then divR .halfUp (resGross * min otherInc totInc) totInc else resGross
        let otherCr := min otherPaid (min otherCap resGross)
        let totalCr := otherCr + mtEitc
        [charge .pit "Montana income tax" (pos f.agi) (chargeId := some (UsGlobal.ChargeIds.statePit .MT)) (fun _ => mtTaxable) (fun _ => resGross)
          (credit := totalCr) (refundable := true) (level := .state)
          (statute := s!"MCA 15-30-2103(1)-(2), 15-30-2120, 15-30-2302, 15-30-2318; 2025 HB 337 secs 1, 3, 4 (2026): filing {filing}, base FTI {baseTi}, additions {additions}, subtractions {subtractions}, MT taxable {mtTaxable} (ordinary {ordinary}, net LTCG {netGain}), gross tax {resGross}, other-state credit {otherCr}, refundable EITC {mtEitc}")]

def mtNotes (g : CanonGlobal) : List String :=
  if TaxKernel.K.«usState».str (hr g) != "MT" then [] else
    stateBlindNotes g "Montana" "IRC63(f)(2)(A),MCA15-30-2120(1)" ++
    when (!mtSimpleScope g || (g.year != 2025 && g.year != 2026))
      "1100 grade C: Montana income tax unresolved for these facts; current2025/2026 regular calculation covers full-year resident single filers aged18-64 with explicit blind=false, ordinary wages/net long-term gains, federal standard deduction and no state adjustments; missing charge does not determine zero liability" ++
    when (mtSimpleScope g && (g.year == 2025 || g.year == 2026))
      "1100 grade C: Montana charge is gross regular state tax before credits underMCA15-30-2103; EITC and other credits, special gains under15-30-3704, residency/source allocation and other adjustments require separate facts and provisions; integerUSD half-up display is an interface convention, not a statutory return-rounding determination"

/-- Delaware ordinary resident single wage return above the Director's tax-table range.
30Del.C.1102(a)(14),(d),1105,1108(a)(3),1110(b)-(c), unchanged nonindexed provisions in2025/2026.
Official held Code: delcode.delaware.gov/title30/c011/sc01/index.html
de_code_t30_ch11_sc01.html SHA256 bebaed1a53af65fbd189b72a50f90a6879b60a9a37ad42a329309731f2abe2cc;
sc02/index.html de_code_t30_ch11.html SHA2567a336a49f12f9deb685a088634974c34df460487e553b6c4f4f84ed0a3bd62f5.
Read2026-11-28;1102(a)(14) applies to "taxable years beginning after December31,2013".
The ordinary scenario declares full-year residency, independent single status and standard deduction; nonblind status requires the explicit typed household blind=false fact under1108(b)(3). -/
def deSimpleScope (g : CanonGlobal) : Bool :=
  let h := hr g
  let adults := arr (h.getObjValD TaxKernel.K.«adults».name)
  adults.length == 1 && !g.household.married && g.household.children.isEmpty
    && g.incomes.isEmpty
    && mdOnlyKeys g.raw [TaxKernel.K.«id».name, TaxKernel.K.«year».name, TaxKernel.K.«country».name, TaxKernel.K.«entity».name, TaxKernel.K.«household».name]
    && mdOnlyKeys h ["id", "year", "usState", "adults", "married", "children", "blind",
         "otherState", "otherStateTaxPaid", "otherStateIncome", "otherStateSourceIncome"] -- usbaws1: § 1111 inputs (StateCredits.lean)
    && stateBlindStatus g == some false -- 30Del.C.1108(b)(3); both2025/2026.
    && adults.all (fun a => mdOnlyKeys a [TaxKernel.K.«id».name, TaxKernel.K.«age».name, TaxKernel.K.«wages».name]
      && TaxKernel.K.«age».int a >= 18 && TaxKernel.K.«age».int a < 60 && TaxKernel.K.«wages».int a >= 0)

def deSingleNumerator (taxable : Int) : Int :=
  let x := pos taxable
  -- 1102(a)(14): "2.2% ... in excess of$2,000 ...$5,000";
  -- "3.9% ...$5,000 ...$10,000"; "4.8% ...$10,000 ...$20,000";
  -- "5.2% ...$20,000 ...$25,000"; "5.55% ...$25,000 ...$60,000";
  -- "6.6% ... in excess of$60,000". Combine numerators before display rounding.
  min (pos (x - 2000)) 3000 * 220 + min (pos (x - 5000)) 5000 * 390
    + min (pos (x - 10000)) 10000 * 480 + min (pos (x - 20000)) 5000 * 520
    + min (pos (x - 25000)) 35000 * 555 + pos (x - 60000) * 660

def deCharges (g : CanonGlobal) : List Charge :=
  if !deSimpleScope g || (g.year != 2025 && g.year != 2026) then [] else
    let agi := gross g
    -- 1105: "federal adjusted gross income ... less the deductions";
    -- 1108(a)(3): "standard deduction of a resident individual shall be$3,250".
    let taxable := pos (agi - 3250)
    -- 1102(d)(1): mandatory Director tables at income "does not exceed$60,000".
    if taxable <= 60000 then [] else
    let regular := divR .halfUp (deSingleNumerator taxable) BP
    -- 1110(b)(1): "$110 for each personal exemption";1110(c): "In no event ... exceed the tax".
    [charge .pit "Delaware resident single regular income tax" (chargeId := some (UsGlobal.ChargeIds.statePit .DE)) agi (fun _ => taxable)
      (fun _ => regular) (credit := min regular 110) (level := .state)
      (statute := s!"30Del.C.1102(a)(14),(d),1105,1108(a)(3),1110(b)(1),(c);{g.year}: ordinary full-year resident independent nonblind single aged18-59,wages only,standard deduction3250,one personal credit110 capped at regular tax; taxable income above60000 Director-table range;state only,integerUSD display rounding")]

def deNotes (g : CanonGlobal) : List String :=
  if TaxKernel.K.«usState».str (hr g) != "DE" then [] else
    stateBlindNotes g "Delaware" "30Del.C.1108(b)(3)" ++
    when (!deSimpleScope g || (g.year != 2025 && g.year != 2026))
      "1100 grade C: Delaware income tax unresolved for these facts; current2025/2026 calculation requires ordinary full-year resident independent nonblind single status,age18-59,wages only,standard deduction and one personal credit; other income,residency,dependent status,age60 relief and credits need their facts and provisions; missing charge does not determine zero liability" ++
    when (deSimpleScope g && (g.year == 2025 || g.year == 2026) && pos (gross g - 3250) <= 60000)
      "1100 grade C: Delaware taxable income at or below60000 requires the Director's year-specific tables under30Del.C.1102(d); tables unread,amount unresolved and missing charge does not determine zero liability" ++
    when (deSimpleScope g && (g.year == 2025 || g.year == 2026) && pos (gross g - 3250) > 60000)
      "1100 grade C: Delaware regular state income tax includes one personal credit on the stated ordinary independent resident facts; additional credits and Wilmington municipal income tax are not modelled; integerUSD half-up display is an interface convention without a statutory settlement-rounding determination"

/-- Miss.Code27-7-5(1)(a)(i)6,(b)(i)-(ii)2-3, HB1(2025)sec1:
"four and four-tenths percent (4.4%)" for2025, "four percent (4%)" for2026,
over "Ten Thousand Dollars ($10,000.00)" taxable income.
Signed official HB0001SG.pdf SHA25604726ec7396a303258c0550efd1ffebf34b7b966768520d6d79a18b06e4a6f19.
DOR80-100-25 p6,80-105 lines11/14/16/17: Single exemption6000,standard2300.
2026 DOR89-700 revised2026-01-13 p1 confirms "Single $6,000 $2,300".
Official sources/hashes and conditions: ownus/MS-pit-law.md. State Mississippi only. -/
def msSingleScope (g : CanonGlobal) : Bool :=
  hiSimpleScope g
    && mdOnlyKeys g.raw [TaxKernel.K.«id».name, TaxKernel.K.«year».name, TaxKernel.K.«entity».name, TaxKernel.K.«country».name, TaxKernel.K.«household».name]
    && (arr ((hr g).getObjValD TaxKernel.K.«adults».name)).all (fun a =>
      match a.getObjValAs? Int "wages" with
      | .ok w => decide (w >= 0)
      | .error _ => false)

def msPitCharges (g : CanonGlobal) : List Charge :=
  if !msSingleScope g || (g.year != 2025 && g.year != 2026) then [] else
    let wages := gross g
    -- DOR80-100-25 p6 and89-700(2026-01-13)p1: "Single $6,000 $2,300".
    let taxable := pos (wages - 6000 - 2300)
    -- Miss.Code27-7-5(1)(b)(ii)2-3:4.4percent2025,4percent2026; no later-year inference.
    let rate : Int := if g.year == 2025 then 440 else 400
    [charge .pit "Mississippi resident single regular income tax" wages (fun _ => taxable)
      (fun b => divR .halfUp (pos (b - 10000) * rate) BP) (level := .state)
      (statute := s!"Miss.Code27-7-5(1)(a)(i)6,(b)(i)-(ii)2-3,HB1(2025)sec1;DOR80-100-25p6/80-105lines11,14,16,17;89-700revised2026-01-13p1;{g.year}:single full-year Mississippi resident18-64,wages-only,standard2300/exemption6000,zero first10000taxable,rate{rate}bp thereafter;nearest-dollar filing presentation under80-100-25;specialcredits/nonresident/itemization/otherincome outside this calculation")]

def msPitNotes (g : CanonGlobal) : List String :=
  if TaxKernel.K.«usState».str (hr g) != "MS" then [] else
  stPartYearNote g "Mississippi" ++
    when (!msSingleScope g || (g.year != 2025 && g.year != 2026))
      "1100 grade C: Mississippi regular income tax unresolved for these facts; current2025/2026 calculation requires one single full-year resident18-64, nonnegative declared wages only, standard deduction and one exemption. Other income, part-year/nonresident status, married or older filers, itemized deductions, special credits and other years need their facts and provisions; missing charge does not determine zero liability"


/-- Va.Code58.1-320,321(A)(1),322,322.03(1)(b)(v),(2)(a):
ordinary full-year Virginia resident single wage-only return,2025 and2026.
Official current Code pages held in exchange/law/US,read2026-11-28:
https://law.lis.virginia.gov/vacode/title58.1/chapter3/section58.1-320/
SHA256 f8b7e5fd34341b5440fa33022c4652ce2ed538ae64bc07d9f8cf150f14e77e69;
https://law.lis.virginia.gov/vacode/title58.1/chapter3/section58.1-321/
SHA256 bc6ec2a32ada3557d2a0c5605459c5e60dc7afb495c1b9a15138152d85cb2d81;
https://law.lis.virginia.gov/vacode/title58.1/chapter3/section58.1-322.03/
SHA256 a48bacc0bd466685e362cf01453e13acd9621d5da7d9f1a692f26dd91b2014d6.
usState=VA selects this stipulated resident-return scenario; an explicit
vaFullYearResident=false is outside it. Nonresident/part-year,dependent,blind,
aged,joint,itemized,other-income and modification facts remain unresolved. -/
def vaSingleScope (g : CanonGlobal) : Bool :=
  let h := hr g
  let adults := arr (h.getObjValD TaxKernel.K.«adults».name)
  g.entity == .household && (g.year == 2025 || g.year == 2026)
    && TaxKernel.K.«year».int h == Int.ofNat g.year
    && adults.length == 1 && h.getObjValD TaxKernel.K.«married».name == .bool false
    && !g.household.married && g.household.children.isEmpty && g.incomes.isEmpty
    && !TaxKernel.K.«claimedAsDependent».bool h && !TaxKernel.K.«blind».bool h
    && TaxKernel.K.«vaFullYearResident».bool h true
    && mdOnlyKeys g.raw [TaxKernel.K.«id».name,TaxKernel.K.«year».name,TaxKernel.K.«entity».name,TaxKernel.K.«country».name,TaxKernel.K.«household».name]
    && mdOnlyKeys h ["id","year","usState","married","adults","children",
      "claimedAsDependent","blind","vaFullYearResident"]
    && adults.all (fun a =>
      mdOnlyKeys a [TaxKernel.K.«id».name,TaxKernel.K.«age».name,TaxKernel.K.«wages».name,TaxKernel.K.«blind».name,TaxKernel.K.«claimedAsDependent».name]
      && !TaxKernel.K.«blind».bool a && !TaxKernel.K.«claimedAsDependent».bool a
      && (SharedFacts.getInteger (a.getObjValD TaxKernel.K.«age».name)).isSome
      && TaxKernel.K.«age».int a >= 18 && TaxKernel.K.«age».int a < 65
      && (SharedFacts.getInteger (a.getObjValD TaxKernel.K.«wages».name)).isSome
      && TaxKernel.K.«wages».int a >= 0)

/-- 58.1-320:"Two percent" through3000,"Three percent" through5000,
"Five percent" through17000,"Five and three-quarters percent" above17000,
unchanged in2025/2026. Preserve hundredths of a cent before display. -/
def vaSingleNumerator (taxable : Int) : Int :=
  let b := pos taxable
  200 * min b 3000 + 300 * min (pos (b-3000)) 2000
    + 500 * min (pos (b-5000)) 12000 + 575 * pos (b-17000)

def vaTaxNumerator (g : CanonGlobal) : Int :=
  let wages := gross g
  -- 58.1-321(A)(1):"less than $11,950",nonindexed2025/2026;strict boundary.
  if wages < 11950 then 0 else
    -- 322.03(1)(b)(v):"on and after January1,2025,but before January1,2027,
    -- $8,750 for single individuals";(2)(a):"$930 for each personal exemption".
    vaSingleNumerator (pos (wages-8750-930))

def vaPitCharges (g : CanonGlobal) : List Charge :=
  if !vaSingleScope g then [] else
    let wages := gross g
    let taxable := pos (wages-8750-930)
    [charge .pit "Virginia resident single regular income tax" wages
      (fun _ => taxable) (fun _ => divR .halfUp (vaTaxNumerator g) BP)
      (level := .state)
      (statute := s!"Va.Code58.1-320,321(A)(1),322,322.03(1)(b)(v),(2)(a);{g.year}:stipulated full-year resident single wage-only,age18-64,nonblind,independent,nonitemizer,no modifications or other credits;standard8750,personal exemption930;2/3/5/5.75percent brackets;strict11950gross exclusion;integerUSD display convention")]

def vaPitNotes (g : CanonGlobal) : List String :=
  if TaxKernel.K.«usState».str (hr g) != "VA" then [] else
    when (!vaSingleScope g)
      "1100 grade C: Virginia regular income tax is unresolved outside the stipulated full-year resident single wage-only scenario;requires explicit married=false,one adult18-64,nonnegative integer wages,no dependent/blind/aged/itemized/other-income or modification facts,and2025/2026;part-year/nonresident,joint,credits and other years require their facts and provisions;missing charge does not determine zero liability" ++
    when (vaSingleScope g)
      s!"1100 grade C: Virginia regular statutory state tax before return presentation is {vaTaxNumerator g}/10000 USD under58.1-320,321(A)(1),322.03(1)(b)(v),(2)(a);the integerUSD interface uses half-up dollar display without a statutory settlement-rounding determination;other credits and nonordinary adjustments are not modelled"

/-- O.C.G.A.48-7-27(a),HB463/AP2026sec2-3:"the taxpayer's federal adjusted
 gross income";2025IT-511line8:"Enter Federal adjusted gross income from Form1040".
HB463 official https://gov.georgia.gov/document/2026-signed-legislation/hb-463/download
read2026-11-28 SHA2561c5fa7abcb2ab99964c09144384d774bceea9a1531ea235c7e637925459f6066.
2025officialheldIT-511 SHA256ae43633e68ca423609607b0f93b1ebcd6056bce06ffb91829c448292e48a693f.
Georgia STATE base uses the matching federal model's AGI including parsed adult
compensation and household adjustments; routed additional investment incomes are included. -/
def gaFederalAgi? (g : CanonGlobal) : Option Int :=
  let a := routedAdd g
  if g.year == 2026 then
    match Compare26.parseCanon g.raw with
    | .error _ => none
    | .ok c =>
      let c := { c with
        interest := c.interest + a.interest
        dividends := c.dividends + a.dividends
        capitalGains := c.capitalGains + a.capitalGains
        rentalIncome := c.rentalIncome + a.rentalIncome }
      some ((Compare26.Us.compute c).agi)
  else if g.year == 2025 then
    match Compare.parseCanon g.raw with
    | .error _ => none
    | .ok c =>
      let c := { c with
        interest := c.interest + a.interest
        dividends := c.dividends + a.dividends
        capitalGains := c.capitalGains + a.capitalGains
        rentalIncome := c.rentalIncome + a.rentalIncome }
      some ((Compare.Us.compute c).agi)
  else none

def gaProof (a : Json) (keys : List String) : Bool :=
  keys.all (fun k => match a.getObjVal? k with | .ok (.bool true) => true | _ => false)

def gaTipsKnown (a : Json) : Bool :=
  --48-7-27(a)(17)(D):cash/charged/shared tips,voluntary,payor determined,
  --not negotiated;Treasury-designated eligible occupation excludingIRC63occupations.
  gaProof a ["gaTipsCashDefinitionMet","gaTipsTreasuryOccupationEligible","gaTipsEmployerReportingComplete"]

def gaOvertimeKnown (a : Json) : Bool :=
  --48-7-27(a)(16)(A),(C):full-time/hourly,IRC225-qualified compensation,
  --employer department reporting;the railway collective-agreement alternative remains unresolved.
  gaProof a ["gaOvertimeFullTimeHourlyEmployee","gaOvertimeSection225Qualified","gaOvertimeEmployerReportingComplete"]

def gaCompensationExclusion (g : CanonGlobal) : Int :=
  if g.year != 2026 then 0 else
  (arr ((hr g).getObjValD TaxKernel.K.«adults».name)).foldl (fun total a => total
    --HB463sec2-4,48-7-27(a)(16)(A)/(17)(A):each category "up to $1,750.00";
    --sec5-1 appliesfrom2026;both paragraphs sunsetDecember31,2028.
    + (if gaTipsKnown a then min 1750 (pos (TaxKernel.K.«tips».int a)) else 0)
    + (if gaOvertimeKnown a then min 1750 (pos (TaxKernel.K.«overtimePremium».int a)) else 0)) 0

def gaPitNotes (g : CanonGlobal) : List String :=
  if TaxKernel.K.«usState».str (hr g) != "GA" then [] else
  if !(g.year == 2025 || g.year == 2026) then
    [s!"1100 grade C: Georgia {g.year} amount unresolved;HB463sections2-1/2-2/2-3 impose year-specific future changes and December1 OfficeofPlanningandBudget revenue/reserve delay determinations;only2025/2026 figures are read,no future-year rate/deduction/dependent amount is projected"]
  else if (gaFederalAgi? g).isNone then
    ["1100 grade C: Georgia amount unresolved because the matching-year federal AGI cannot be parsed;no gross-income fallback is used"]
  else
    (arr ((hr g).getObjValD TaxKernel.K.«adults».name)).zipIdx.flatMap fun (a,i) =>
      when (g.year == 2026 && TaxKernel.K.«tips».int a > 0 && !gaTipsKnown a)
        s!"1100 grade C: Georgia adult{i+1} cash-tip exclusion unresolved;retain tips in federal AGI unless gaTipsCashDefinitionMet,gaTipsTreasuryOccupationEligible,gaTipsEmployerReportingComplete=true establish48-7-27(a)(17) voluntary/nonnegotiated/payor-determined cash/charged/shared tip definition,eligible Treasury occupation excludingIRC63and employer reporting;maximum1750 perworker" ++
      when (g.year == 2026 && TaxKernel.K.«overtimePremium».int a > 0 && !gaOvertimeKnown a)
        s!"1100 grade C: Georgia adult{i+1} overtime exclusion unresolved;retain compensation in federal AGI unless gaOvertimeFullTimeHourlyEmployee,gaOvertimeSection225Qualified,gaOvertimeEmployerReportingComplete=true establish48-7-27(a)(16)(A),(C);maximum1750 perworker;railway collective-agreement alternative under(B) requires its separate facts" ++
      when (g.year == 2026 && (TaxKernel.K.«tips».int a > 0 || TaxKernel.K.«overtimePremium».int a > 0))
        s!"1100 grade C: Georgia2026 statutory regular tax starts with federal AGI{(gaFederalAgi? g).getD 0},qualified compensation exclusion{gaCompensationExclusion g};4.99percent applies after elected standard/qualified dependent/retirement deductions;wholeUSD display is a convention,2026 settlement rounding not read;standard-versus-itemized election/dependent claim facts and other modifications retain their separate limits"


/-- Alabama 2026 PIT extensions (Ala. Code § 40-18-15(a)(13), (a)(23), (a)(28), (a)(29) as amended by
2026RS HB 527 Enrolled, eff. Oct 1, 2026, operative for tax years beginning on and after Jan 1, 2026).
Delegates to `StateParams26.charges26 "AL"` unchanged when none of the AL-specific extension keys are present. -/
def alStdDed26 (fs : String) (agi : Int) : Int :=
  if fs == "mfj" then
    if agi ≤ 25999 then 8500
    else if agi ≥ 35500 then 5000
    else max 5000 (8500 - 175 * ((agi - 25500) / 500))
  else if fs == "hof" || fs == "hoh" then
    if agi ≤ 25999 then 5200
    else if agi ≥ 35500 then 2500
    else max 2500 (5200 - 135 * ((agi - 25500) / 500))
  else if fs == "mfs" then
    if agi ≤ 12999 then 4250
    else if agi ≥ 17750 then 2500
    else max 2500 (4250 - 88 * ((agi - 12750) / 250))
  else
    if agi ≤ 25999 then 3000
    else if agi ≥ 35500 then 2500
    else max 2500 (3000 - 25 * ((agi - 25500) / 500))

/-- Alabama 2026 rate schedule (Ala. Code § 40-18-5): 2% on first $500 ($1,000 MFJ), 4% on next $2,500 ($5,000 MFJ), 5% over $3,000 ($6,000 MFJ). -/
def alBracketTax26 (isMfj : Bool) (taxable : Int) : Int :=
  let t := pos taxable
  if isMfj then
    divR .halfUp (min t 1000 * 200 + min (pos (t - 1000)) 5000 * 400 + pos (t - 6000) * 500) BP
  else
    divR .halfUp (min t 500 * 200 + min (pos (t - 500)) 2500 * 400 + pos (t - 3000) * 500) BP

/-- Alabama 2026 AGI-tiered dependent exemption (Ala. Const. Amend. 25; Ala. Code § 40-18-19(a)(9)):
$1,000 if AGI <= $50,000; $500 if $50,001-$100,000; $300 minimum if AGI > $100,000. -/
def alDepExemptionPer26 (agi : Int) : Int :=
  if agi ≤ 50000 then 1000
  else if agi ≤ 100000 then 500
  else 300

/-- Compute 2026 federal income tax paid/accrued for Alabama Form 40 Line 12 deduction (Ala. Const. Amend. 225; Ala. Code § 40-18-15(c)):
Form 1040 Line 22 + NIIT - refundable credits, floored at $0. -/
def alFedTaxDed26 (h : Json) (isMfj : Bool) (wages : Int) (nDeps : Int) : Int :=
  if TaxKernel.K.«federalIncomeTax».has h then pos (TaxKernel.K.«federalIncomeTax».int h)
  else if TaxKernel.K.«federalTaxPaid».has h then pos (TaxKernel.K.«federalTaxPaid».int h)
  else
    let synthKids : List Compare26.Child := List.replicate nDeps.toNat { age := 5 }
    let c1 : Compare26.Canon :=
      { id := "al", year := 2026, married := isMfj,
        adults := if isMfj then [{ age := 35, wages := wages }, { age := 35, wages := 0 }] else [{ age := 35, wages := wages }],
        children := synthKids }
    let o := Compare26.Us.out c1
    let niit := isum (o.surtaxes.map (·.2))
    pos (o.incomeTax + niit)

def alCharges26 (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := hr g
  let married := g.household.married
  let adults := g.household.adults
  let filers := if married then adults.take 2 else adults.take 1
  let adWages := isum (filers.map (fun a => pos a.wages))
  let topWages := pos (TaxKernel.K.«wages».int h)
  let addWages := if adWages == 0 then topWages else 0
  let medExp := pos (TaxKernel.K.«medicalExpenses».int h)
  let empBizExp := pos (TaxKernel.K.«employeeBusinessExpenses».int h) + pos (TaxKernel.K.«unreimbursedEmployeeBusinessExpenses».int h)
  let al529 := pos (TaxKernel.K.«al529Contribution».int h) + pos (TaxKernel.K.«alPactContribution».int h)
  let al529Nq := pos (TaxKernel.K.«al529NonqualifiedWithdrawal».int h)
  let qualOt := pos (TaxKernel.K.«qualifiedOvertime».int h) + pos (TaxKernel.K.«alQualifiedOvertime».int h)
  let hasAlExt := medExp > 0 || empBizExp > 0 || al529 > 0 || al529Nq > 0 || qualOt > 0
  let et := (TaxKernel.K.«entityType».str h).toLower
  -- Ala. Code § 40-18-25 (2026): Fiduciary & estate income tax (Form 41): filing threshold $1,500, exemption $1,500, 2%/4%/5% brackets
  if (et == "trust" || et == "estate") && (TaxKernel.K.«netIncome».has h || TaxKernel.K.«alNetIncome».has h) then
    let inc := if TaxKernel.K.«netIncome».has h then pos (TaxKernel.K.«netIncome».int h) else pos (TaxKernel.K.«alNetIncome».int h)
    if inc < 1500 then [] else
    let taxable := pos (inc - 1500)
    let tax := alBracketTax26 false taxable
    [charge .pit "Alabama fiduciary income tax" inc (fun _ => taxable) (fun _ => tax) (level := .state)
      (statute := "Ala. Code § 40-18-25 (2026): fiduciary/estate income tax (Form 41); $1,500 filing threshold, $1,500 exemption, 2%/4%/5% brackets")]
  -- Suppress PIT on pure employer withholding calls (handled by alWithholdingCharges)
  else if adWages == 0 && (TaxKernel.K.«withholding».bool h || TaxKernel.K.«alWithholdingExemptions».has h || TaxKernel.K.«overtimeWages».has h) then
    []
  -- Explicit statutory Form 40 PIT inputs (top-level wages without adults-array wages, not HB 527 extension):
  -- Ala. Code § 40-18-27 (filing thresholds), § 40-18-19(a)(8)-(9) (personal & AGI-tiered dependent exemptions),
  -- § 40-18-15(c) (federal income tax deduction), § 40-18-15(b) (standard deduction), § 40-18-5 (2%/4%/5% brackets).
  else if !hasAlExt && adWages == 0 && topWages > 0 then
    let rawFs := (TaxKernel.K.«filingStatus».str h).toLower
    let fs :=
      if rawFs == "mfj" || rawFs == "married_joint" || (rawFs == "" && married) then "mfj"
      else if rawFs == "mfs" || rawFs == "married_separate" then "mfs"
      else if rawFs == "hof" || rawFs == "hoh" || rawFs == "head_of_family" || rawFs == "head_of_household" then "hof"
      else "single"
    let threshold :=
      if fs == "mfj" then 11500
      else if fs == "hof" then 8200
      else if fs == "mfs" then 5750
      else 4500
    if topWages < threshold then
      [charge .pit "Alabama income tax" topWages (fun _ => 0) (fun _ => 0) (level := .state)
        (statute := s!"Ala. Code § 40-18-27 (2026): below Alabama filing threshold ({threshold} for {fs})")]
    else
      let isMfj := fs == "mfj"
      let nDeps := if TaxKernel.K.«dependents».has h then pos (TaxKernel.K.«dependents».int h) else Int.ofNat g.household.children.length
      let stdDed := alStdDed26 fs topWages
      let fedDed := alFedTaxDed26 h isMfj topWages nDeps
      let persEx := if fs == "mfj" || fs == "hof" then 3000 else 1500
      let depEx := nDeps * alDepExemptionPer26 topWages
      let taxable := pos (topWages - stdDed - fedDed - persEx - depEx)
      let tax := alBracketTax26 isMfj taxable
      [charge .pit "Alabama income tax" topWages (fun _ => taxable) (fun _ => tax) (level := .state)
        (statute := s!"Ala. Const. Amends. 25, 225; Ala. Code §§ 40-18-5, 40-18-15(b),(c), 40-18-19(a)(8)-(9), 40-18-27 (2026): filing {fs}, stdDed {stdDed}, fedDed {fedDed}, persEx {persEx}, depEx {depEx}, taxable {taxable}")]
  else if !hasAlExt then UsGlobal.StateParams26.charges26 "AL" g else
  let p := UsGlobal.StateParams26.pAL
  let (filing, baseStAgi, exDed) :=
    match UsGlobal.StateEngine26.engineCompute p g with
    | some b => (b.filing, b.stAgi, b.exemptions)
    | none => (if married then UsGlobal.StateEngine26.StFiling.mfj else UsGlobal.StateEngine26.StFiling.single, 0, 0)
  let rawAgi := baseStAgi + addWages
  -- Ala. Code § 40-18-15(a)(28): PACT/529 contribution deduction up to $5,000/yr; nonqualified withdrawal + 10% addback
  let al529Ded := min 5000 al529
  let al529Add := al529Nq + divR .halfUp (al529Nq * 10) 100
  -- Ala. Code § 40-18-15(a)(29) (2026RS HB 527 Enrolled): qualified overtime deduction up to $1,000/taxpayer, 2026-2028
  let otCap := if married then 2000 else 1000
  let otDed := min otCap qualOt
  let stAgi := pos (rawAgi + al529Add - al529Ded - otDed)
  -- Optional standard deduction from pAL.stdTable (Ala. Code § 40-18-15(b))
  let stdAmt :=
    match p.stdTable.find? (fun r => stAgi < r.1) with
    | some r =>
      if filing == UsGlobal.StateEngine26.StFiling.mfj then r.2.2.1
      else if filing == UsGlobal.StateEngine26.StFiling.hoh then r.2.2.2.1
      else if filing == UsGlobal.StateEngine26.StFiling.mfs then r.2.2.2.2
      else r.2.1
    | none => 0
  -- Itemized deductions: medical excess over 4.0% of AGI (§ 40-18-15(a)(13)); unreimbursed employee business expenses excess over 2.0% of AGI (§ 40-18-15(a)(23))
  let baseItem := if (h.getObjVal? TaxKernel.K.«itemizedDeductions».name).toOption.isSome then pos (TaxKernel.K.«itemizedDeductions».int h) else 0
  let medDed := pos (medExp - divR .halfUp (stAgi * 400) BP)
  let empBizDed := pos (empBizExp - divR .halfUp (stAgi * 200) BP)
  let itemTot := baseItem + medDed + empBizDed
  let ded := max stdAmt itemTot
  let taxable := pos (stAgi - ded - exDed)
  let gross := divR .halfUp (UsGlobal.StateEngine26.taxBp p filing taxable) BP
  [charge .pit "Alabama income tax" stAgi (fun _ => taxable) (fun _ => gross) (level := .state)
    (statute := s!"Alabama income tax, tax year 2026 (Ala. Code §§ 40-18-5, 40-18-15(a)(13),(23),(28),(29), 2026RS HB 527 Enrolled); filing {filing}, AL AGI {stAgi}, ded {ded}, taxable {taxable}")]

/-- Parse a decimal share in [0, 1] from JSON into basis points [0, 10000]. -/
def alShareBp (j : Json) (k : String) (defaultBp : Int := 10000) : Int :=
  match j.getObjVal? k with
  | .ok (.num n) => min 10000 (pos (divR .halfUp (n.mantissa * 10000) ((10 : Int) ^ n.exponent)))
  | _ => defaultBp

/-- Alabama 2026 Corporate Income Tax (6.5%, single sales factor apportionment, apportioned federal income tax
deduction; Ala. Const. Amend. 662; Ala. Code §§ 40-18-1 to 40-18-59, 40-27-1 to 40-27-6) and Financial Institution
Excise Tax (6.5%; Ala. Code §§ 40-16-1 to 40-16-11). -/
def alCompanyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.year != 2026 then [] else
  let c := co g
  if TaxKernel.K.«usState».str c != "AL" then [] else
  if TaxKernel.K.«ptetElection».bool c || TaxKernel.K.«alPtetElected».bool c || TaxKernel.K.«nonresidentPartnerShare».has c then [] else
  let hasAlCo := ["netIncome", "alNetIncome", "fedTax", "federalIncomeTax", "alSalesShare", "alSales"].any (has c ·)
  if !hasAlCo then [] else
  let et := TaxKernel.K.«entityType».str c
  let inc := if TaxKernel.K.«netIncome».has c then pos (TaxKernel.K.«netIncome».int c) else pos (TaxKernel.K.«alNetIncome».int c)
  let sBp :=
    if TaxKernel.K.«alSalesShare».has c then alShareBp c "alSalesShare" 10000
    else if pos (TaxKernel.K.«totalSales».int c) > 0 && TaxKernel.K.«alSales».has c then
      min 10000 (pos (divR .halfUp (pos (TaxKernel.K.«alSales».int c) * 10000) (pos (TaxKernel.K.«totalSales».int c))))
    else 10000
  if et == "financial_institution" || et == "bank" || et == "fiet" then
    let alInc := divR .halfUp (inc * sBp) BP
    let tax := divR .halfUp (alInc * 650) BP
    [charge .cit "Alabama financial institution excise tax" inc (fun _ => alInc) (fun _ => tax) (level := .state)
      (statute := "Ala. Code §§ 40-16-1 to 40-16-11 (2026): Financial Institution Excise Tax at 6.5% of taxable net income")]
  else if et == "c_corp" || et == "corporation" || et == "" then
    let alInc := divR .halfUp (inc * sBp) BP
    let fedTax := if TaxKernel.K.«fedTax».has c then pos (TaxKernel.K.«fedTax».int c) else pos (TaxKernel.K.«federalIncomeTax».int c)
    let fedDed := divR .halfUp (fedTax * sBp) BP
    let taxable := pos (alInc - fedDed)
    let tax := divR .halfUp (taxable * 650) BP
    [charge .cit "Alabama corporate income tax" inc (fun _ => taxable) (fun _ => tax) (level := .state)
      (statute := "Ala. Const. Amend. 662; Ala. Code §§ 40-18-1 to 40-18-59, 40-27-1 to 40-27-6 (2026): 6.5% corporate income tax with single sales factor apportionment and apportioned federal income tax deduction")]
  else []

/-- Alabama 2026 employer income tax withholding formula (Ala. Code § 40-18-71; ALDOR Withholding Tax Tables &
Instructions for Employers, Revised Jan 2026, p. 7; Act 2026-604 / Ala. Code § 40-18-15(a)(29) Box 12 Code TT
overtime reporting does not reduce W-2 withholding wages). -/
def alWithholdingCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 || g.entity != .household then [] else
  let h := hr g
  if TaxKernel.K.«usState».str h != "AL" then [] else
  if !(TaxKernel.K.«withholding».bool h || TaxKernel.K.«alWithholdingExemptions».has h || TaxKernel.K.«overtimeWages».has h) then [] else
  let gi := pos (TaxKernel.K.«wages».int h)
  if gi ≤ 0 then [] else
  let rawFs := (TaxKernel.K.«filingStatus».str h).toLower
  let exCode := (TaxKernel.K.«alWithholdingExemptions».str h).toLower
  let fs :=
    if exCode == "m" || rawFs == "mfj" || (rawFs == "" && exCode == "" && g.household.married) then "mfj"
    else if exCode == "h" || rawFs == "hof" || rawFs == "hoh" then "hof"
    else if exCode == "ms" || rawFs == "mfs" then "mfs"
    else "single"
  let isMfj := fs == "mfj"
  let stdDed := alStdDed26 fs gi
  let nDeps := if TaxKernel.K.«dependents».has h then pos (TaxKernel.K.«dependents».int h) else Int.ofNat g.household.children.length
  let fedWh :=
    if TaxKernel.K.«federalWithholding».has h then pos (TaxKernel.K.«federalWithholding».int h)
    else alFedTaxDed26 h isMfj gi nDeps
  let persEx :=
    if exCode == "0" then 0
    else if fs == "mfj" || fs == "hof" then 3000
    else 1500
  let depEx := nDeps * alDepExemptionPer26 gi
  let taxable := pos (gi - stdDed - fedWh - persEx - depEx)
  let tax := alBracketTax26 isMfj taxable
  let otNote := if pos (TaxKernel.K.«overtimeWages».int h) > 0 then s!"; Box 12 Code TT overtime {pos (TaxKernel.K.«overtimeWages».int h)} reported without reducing W-2 withholding wages (Act 2026-604)" else ""
  [charge .payroll "Alabama employer income tax withholding" gi (fun _ => taxable) (fun _ => tax) (level := .state)
    (statute := s!"Ala. Code § 40-18-71; ALDOR Jan 2026 Withholding Formula p.7{otNote}: stdDed {stdDed}, fedWh {fedWh}, persEx {persEx}, depEx {depEx}, taxable {taxable}")]

/-- Alabama 2026 Electing Pass-Through Entity Tax (PTET, 5%; Ala. Code §§ 40-18-1, 40-18-24, 40-18-160, 40-18-161;
Act 2021-1 / Act 2021-423) and Nonresident Composite Return (Form PTE-C, 5%; Ala. Code §§ 40-18-24.2, 40-18-176). -/
def alPtetCompositeCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let j := if g.entity == .company then co g else hr g
  if TaxKernel.K.«usState».str j != "AL" then [] else
  let ptet := TaxKernel.K.«ptetElection».bool j || TaxKernel.K.«alPtetElected».bool j
  if ptet then
    let inc := if TaxKernel.K.«netIncome».has j then pos (TaxKernel.K.«netIncome».int j) else pos (TaxKernel.K.«alNetIncome».int j)
    if inc ≤ 0 then [] else
    let tax := divR .halfUp (inc * 500) BP
    [charge .cit "Alabama electing pass-through entity tax" inc id (fun _ => tax) (level := .state)
      (statute := "Ala. Code §§ 40-18-1, 40-18-24, 40-18-160, 40-18-161; Act 2021-1 / Act 2021-423 (2026): Electing Pass-Through Entity Tax at 5% of Alabama net income (exempt from Form PTE-C composite return)")]
  else if TaxKernel.K.«nonresidentPartnerShare».has j then
    let share := pos (TaxKernel.K.«nonresidentPartnerShare».int j)
    if share ≤ 0 then [] else
    let tax := divR .halfUp (share * 500) BP
    [charge .cit "Alabama pass-through entity nonresident composite tax" share id (fun _ => tax) (level := .state)
      (statute := "Ala. Code §§ 40-18-24.2, 40-18-176 (2026): Form PTE-C composite return tax at 5% of nonresident owners' distributive share")]
  else []


/-- Missouri 2026 individual income tax brackets (RSMo §§ 143.011, 143.021; MO DOR 2026 Withholding Tax Formula):
0% on first $1,348, then 2.0%/2.5%/3.0%/3.5%/4.0%/4.5% in $1,348 steps, 4.7% over $9,436. -/
def moBrackets26 : List (Int × Int) :=
  [(1348, 0), (2696, 200), (4044, 250), (5392, 300), (6740, 350), (8088, 400), (9436, 450), (1000000000000, 470)]

/-- 2026 federal EITC formula (IRC § 32; Rev. Proc. 2025-32 § 4.06(1)), used as fallback for RSMo § 143.177
Missouri Working Family Tax Credit when top-level earnedIncome/dependents are supplied without adults/children. -/
def moEic26 (kids : Nat) (joint : Bool) (earned agi : Int) : Int :=
  let (cp, pp, eia, thrS, thrJ) : Int × Int × Int × Int × Int :=
    match kids with
    | 0 => (765, 765, 8680, 10860, 18140)
    | 1 => (3400, 1598, 13020, 23890, 31160)
    | 2 => (4000, 2106, 18290, 23890, 31160)
    | _ => (4500, 2106, 18290, 23890, 31160)
  let thr := if joint then thrJ else thrS
  let scaled := pos (min (cp * min (pos earned) eia) (cp * eia - pp * pos (max agi earned - thr)))
  divR .halfUp scaled 10000

/-- IRC § 86 federal taxable Social Security benefits for top-level socialSecurity inputs without adults. -/
def moTaxableSs (joint : Bool) (otherInc ss : Int) : Int :=
  if ss <= 0 then 0 else
  let prov := pos otherInc + ss / 2
  let (b1, b2) := if joint then (32000, 44000) else (25000, 34000)
  if prov <= b1 then 0
  else if prov <= b2 then min (ss / 2) ((prov - b1) / 2)
  else
    let tier1 := min (ss / 2) ((b2 - b1) / 2)
    min (divR .halfUp (ss * 85) 100) (divR .halfUp ((prov - b2) * 85) 100 + tier1)

/-- Missouri 2026 Personal Income Tax extensions (RSMo Ch. 143):
- § 143.011, § 143.021: 2026 indexed brackets (0% up to $1,348; 2.0%-4.5% in $1,348 steps; 4.7% top rate)
- § 143.031: Married filing combined separate-spouse taxable income apportionment
- §§ 143.041, 143.051: Nonresident and part-year resident MO-source ratio apportionment
- § 143.081: Credit for income tax paid to another state (and § 143.081.2 other-state PTET credit)
- § 143.121.2(1)-(6), .3(1), .3(11), .3(14)(a): MO AGI additions and subtractions
- §§ 143.124, 143.125: 100% Social Security exemption (age 62+/disabled), public pension up to max SS ($47,633), private pension up to $6,000 phased out over $25k/$32k/$16k
- §§ 143.131, 143.141: MO standard deduction (federal) and MO itemized deductions (less state tax, + FICA + cultural)
- §§ 143.151, 143.161: $0 regular exemptions while IRC § 151 is $0; $1,400 HOH/QW exemption (§ 143.161.2); $1,000 senior 65+ dependent exemption (§ 143.161.1)
- § 143.171: Partial federal income tax deduction (35%/25%/15%/5%/0%, capped $5,000 / $10,000 MFC)
- § 143.177: Missouri Working Family Tax Credit (20% of federal EIC, nonrefundable, after other credits, inv <= $4,400)
- § 143.436.8-.10: Nonrefundable individual PTET member credit.
- § 143.022 (official text https://revisor.mo.gov/main/OneSection.aspx?section=143.022, eff. 2023-08-28,
  sha256 ab459b93f114cae1bbdf75d218e01986e3ee04e2c38e4e61abd7042b5cfa5bc7; MO DOR 2025 Form MO-1040
  Instructions p. 16): 20% business income deduction (maximum 20% reached and continues in effect for
  2025-2026); conditions: MO business income input (`businessIncome`/`moBusinessIncome`, or
  `applyMoBusinessDeduction` with `selfEmployment`), positive net business income modelled, passive/S-corp
  apportionment detail not modelled.
- §§ 143.174, 143.175 (official text https://revisor.mo.gov/main/OneSection.aspx?section=143.174,
  eff. 2024-08-28, sha256 593ebc63a10ef2444eabe1e20b9d2e735a676d905423209c27dc1e555a37d49d;
  § 143.175 eff. 2024-08-28, sha256 4a58d393eb39c5073b346faa967f49d62cf505a8c1f9da83df146fcf57bcfd3d):
  100% deduction for active-duty Armed Forces pay and National Guard/Reserve pay included in federal AGI
  (2024 and thereafter, including 2026); conditions: `militaryPay`/`activeDutyMilitaryPay`/
  `reserveMilitaryPay`/`nationalGuardPay` input flag, capped at `moAgi`.
- §§ 143.1150, 143.1160 (official texts https://revisor.mo.gov/main/OneSection.aspx?section=143.1150
  and 143.1160, sha256 5fb5c521... and e4e0741b...): First-Time Home Buyer and Long-Term Dignity Savings
  Account deductions sunset 2024-12-31 and terminated 2025-09-01 (§ 143.1150.7, § 143.1160.6), so $0 in 2026.
- § 143.1170 (official text https://revisor.mo.gov/main/OneSection.aspx?section=143.1170, eff. 2021-08-28,
  no sunset, sha256 c13d6ace775bfbcba7e38c055d40e5aded636dc53fc840d9087a1da84c51794c; MO DOR Form 5870
  https://dor.mo.gov/forms/5870.pdf, sha256 cd03e718...): Foster parent direct care expenses deduction up to
  $5,000 ($2,500 MFS) for >= 183 days (6 months), prorated by whole percent of `days / 183` (Form 5870)
  or `months / 6` when < 6 months; conditions: `fosterParentExpenses`/`fosterCareExpenses`, optional
  `fosterDays`/`fosterMonths` input flags, agency-verification affidavit not modelled.
Plain household inputs fall through unchanged to UsGlobal.StateParams26.charges26 "MO". -/
def moCharges26 (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := hr g
  let extKeys : List String := [
    "combinedReturn", "marriedFilingCombined", "spouseAgi", "spouse1Agi", "spouse2Agi", "spouseWages",
    "resident", "nonresident", "residency", "partYear", "moSourceAgi", "moSourceIncome", "moWages", "electFullYearResident",
    "otherStateTax", "otherStateIncome", "otherStatePtetCredit",
    "federalRefundPriorYear", "covidRefundPortion",
    "nonMoMuniInterest", "otherStateMuniInterest", "municipalBondInterestOutOfState", "muniBondExpenses265",
    "bonusDepreciation2002Addback", "nolCarryback", "excessNol", "nonresidentPropertyTaxDeducted",
    "irc163jCarryforward", "irc163jDisallowed",
    "socialSecurity", "pension", "privatePension", "publicPension", "spousePublicPension", "spousePrivatePension",
    "ssdi", "disabled", "maxSsBenefit", "applyMoRetirement",
    "stateIncomeTaxDeducted", "otherStateIncomeTaxDeducted", "ficaTaxPaid", "culturalContributions",
    "dependents", "dependentsAge65", "seniorDependents", "headOfHousehold", "survivingSpouse", "irc151Amount",
    "federalTaxPaid", "federalIncomeTax", "deductFederalTax",
    "federalEic", "federalEitc", "earnedIncome", "investmentIncome", "claimedAsDependent", "applyMoWftc",
    "ptetCredit", "moPtetCredit", "filingStatus", "agi",
    "businessIncome", "moBusinessIncome", "applyMoBusinessDeduction",
    "militaryPay", "activeDutyMilitaryPay", "reserveMilitaryPay", "nationalGuardPay",
    "fosterParentExpenses", "fosterCareExpenses", "fosterDays", "fosterMonths"
  ]
  let hasMoExt :=
    extKeys.any (has h ·)
    || (TaxKernel.K.«wages».has h && g.household.gross == 0)
    || (TaxKernel.K.«otherStateTaxPaid».has h && g.household.gross == 0)
  if !hasMoExt then UsGlobal.StateParams26.charges26 "MO" g else
  let adults := g.household.adults
  let married := g.household.married
  let fs := (TaxKernel.K.«filingStatus».str h).toLower
  let isMfs := fs == "mfs" || fs == "married_separate" || fs == "marriedseparate"
  let isMfc := !isMfs && (married || TaxKernel.K.«combinedReturn».bool h || TaxKernel.K.«marriedFilingCombined».bool h
    || fs == "mfj" || fs == "mfc" || fs == "marriedjoint" || fs == "married_joint"
    || fs == "married_combined" || fs == "marriedfilingcombined"
    || TaxKernel.K.«spouseWages».has h || TaxKernel.K.«spouseAgi».has h || TaxKernel.K.«spouse2Agi».has h)
  let isQw := !isMfc && !isMfs && (TaxKernel.K.«survivingSpouse».bool h || fs == "qw" || fs == "surviving_spouse" || fs == "widowed")
  let isHoh := !isMfc && !isMfs && !isQw && (TaxKernel.K.«headOfHousehold».bool h || fs == "hoh" || fs == "headofhousehold" || fs == "head_of_household")
  let filers := if isMfc then adults.take 2 else adults.take 1
  let fedOpt := UsGlobal.StateEngine26.fed26? g g.raw
  let fAgi := match fedOpt with | some f => f.agi | none => 0
  let fStd := match fedOpt with | some f => f.std | none => 0
  let fEitc := match fedOpt with | some f => f.eitc | none => 0
  let topWages := pos (TaxKernel.K.«wages».int h) + pos (TaxKernel.K.«spouseWages».int h)
  let topEarned := pos (TaxKernel.K.«earnedIncome».int h)
  let topMoWages := pos (TaxKernel.K.«moWages».int h)
  let topPubPen := pos (TaxKernel.K.«publicPension».int h) + pos (TaxKernel.K.«spousePublicPension».int h)
  let topPrivPen := pos (TaxKernel.K.«pension».int h) + pos (TaxKernel.K.«privatePension».int h) + pos (TaxKernel.K.«spousePrivatePension».int h)
  let topSs := pos (TaxKernel.K.«socialSecurity».int h)
  let topInt := pos (TaxKernel.K.«interest».int h) + pos (TaxKernel.K.«usTreasuryInterest».int h) + pos (TaxKernel.K.«usBondInterest».int h)
  let topDiv := pos (TaxKernel.K.«dividends».int h)
  let topCg := pos (TaxKernel.K.«capitalGains».int h)
  let topInv := pos (TaxKernel.K.«investmentIncome».int h)
  let topWork := if topWages > 0 then topWages else if topEarned > 0 then topEarned else topMoWages
  let topBiz := pos (TaxKernel.K.«moBusinessIncome».int h) + pos (TaxKernel.K.«businessIncome».int h)
  let topMil := pos (TaxKernel.K.«militaryPay».int h) + pos (TaxKernel.K.«activeDutyMilitaryPay».int h)
    + pos (TaxKernel.K.«reserveMilitaryPay».int h) + pos (TaxKernel.K.«nationalGuardPay».int h)
  let otherForSs := topWork + topBiz + (if topWork == 0 then topMil else 0)
    + topPubPen + topPrivPen + topInt + topDiv + topCg + topInv
  let topTaxableSs := moTaxableSs isMfc otherForSs topSs
  let rawAdults := (arr (h.getObjValD TaxKernel.K.«adults».name)).take (if isMfc then 2 else 1)
  let adSsGross := isum (rawAdults.map (fun a => pos (TaxKernel.K.«socialSecurity».int a)))
  let adOtherForSs := pos (fAgi - adSsGross)
  let adTaxableSs := if adSsGross > 0 then moTaxableSs isMfc adOtherForSs adSsGross else 0
  let fedAgi :=
    if TaxKernel.K.«agi».has h then pos (TaxKernel.K.«agi».int h)
    else if g.household.gross > 0 && fAgi > 0 then fAgi
    else otherForSs + topTaxableSs
  let isNonres := (TaxKernel.K.«resident».has h && !TaxKernel.K.«resident».bool h) || TaxKernel.K.«nonresident».bool h
    || (TaxKernel.K.«residency».str h).toLower == "nonresident"
  let isPartYear := !isNonres && (TaxKernel.K.«partYear».bool h || (TaxKernel.K.«residency».str h).toLower == "part_year")
    && !TaxKernel.K.«electFullYearResident».bool h
  -- RSMo § 143.121.2(1)-(6) additions
  let fedRefAdd := pos (pos (TaxKernel.K.«federalRefundPriorYear».int h) - pos (TaxKernel.K.«covidRefundPortion».int h))
  let nonMoMuniRaw := pos (TaxKernel.K.«nonMoMuniInterest».int h) + pos (TaxKernel.K.«otherStateMuniInterest».int h)
    + pos (TaxKernel.K.«municipalBondInterestOutOfState».int h) + pos (TaxKernel.K.«muniInterest».int h)
  let muniExp := pos (TaxKernel.K.«muniBondExpenses265».int h)
  let muniAdd := pos (nonMoMuniRaw - (if muniExp >= 500 then muniExp else 0))
  let otherAdd := pos (TaxKernel.K.«bonusDepreciation2002Addback».int h) + pos (TaxKernel.K.«nolCarryback».int h)
    + pos (TaxKernel.K.«excessNol».int h)
    + (if isNonres then pos (TaxKernel.K.«nonresidentPropertyTaxDeducted».int h) else 0)
    + pos (TaxKernel.K.«irc163jCarryforward».int h)
  -- RSMo § 143.121.3(1), (11), (14)(a) subtractions
  let usObligSub := pos (TaxKernel.K.«usTreasuryInterest».int h) + pos (TaxKernel.K.«usBondInterest».int h)
  let capGainSub := max topCg (pos g.household.capitalGains)
  let sec163jSub := pos (TaxKernel.K.«irc163jDisallowed».int h)
  let moAgiBeforeRet := pos (fedAgi + fedRefAdd + muniAdd + otherAdd - usObligSub - capGainSub - sec163jSub)
  -- RSMo §§ 143.124, 143.125 Social Security and public/private pension exemptions
  let age1 := if TaxKernel.K.«age».has h then TaxKernel.K.«age».int h else (match adults.head? with | some a => a.age | none => 0)
  let age2 := match adults.drop 1 |>.head? with | some a => a.age | none => 0
  let ssEligible := age1 >= 62 || age2 >= 62 || TaxKernel.K.«disabled».bool h || pos (TaxKernel.K.«ssdi».int h) > 0
  let ssTaxable := if adSsGross > 0 then adTaxableSs else topTaxableSs
  let ssExcl := if ssEligible then min ssTaxable moAgiBeforeRet else 0
  let maxSs := if TaxKernel.K.«maxSsBenefit».has h then pos (TaxKernel.K.«maxSsBenefit».int h) else 47633
  let pub1 := pos (TaxKernel.K.«publicPension».int h)
  let pub2 := pos (TaxKernel.K.«spousePublicPension».int h)
  let pubExcl := min pub1 (pos (maxSs - ssExcl)) + min pub2 maxSs
  let priv1 := pos (TaxKernel.K.«pension».int h) + pos (TaxKernel.K.«privatePension».int h)
    + (if adults.isEmpty then 0 else isum (rawAdults.map (fun a => pos (TaxKernel.K.«pension».int a))))
  let priv2 := pos (TaxKernel.K.«spousePrivatePension».int h)
  let privThresh := if isMfc then 32000 else if isMfs then 16000 else 25000
  let agiForPriv := pos (moAgiBeforeRet - ssExcl)
  let privPhase := pos (agiForPriv - privThresh)
  let privExcl := pos (min 6000 priv1 + min 6000 priv2 - privPhase)
  let moAgi := pos (moAgiBeforeRet - ssExcl - pubExcl - privExcl)
  -- RSMo §§ 143.131, 143.141 Missouri standard and itemized deductions
  let std26Base := if isMfc || isQw then 32200 else if isHoh then 24150 else 16100
  let extra65 := (if age1 >= 65 then (if isMfc || isQw || isMfs then 1650 else 2050) else 0)
    + (if isMfc && age2 >= 65 then 1650 else 0)
  let moStd :=
    if !TaxKernel.K.«filingStatus».has h && !TaxKernel.K.«age».has h && !TaxKernel.K.«headOfHousehold».has h && !TaxKernel.K.«survivingSpouse».has h
       && !TaxKernel.K.«combinedReturn».has h && !TaxKernel.K.«marriedFilingCombined».has h && !TaxKernel.K.«spouseWages».has h
       && !TaxKernel.K.«spouseAgi».has h && !TaxKernel.K.«spouse2Agi».has h && !adults.isEmpty && fStd > 0
    then fStd else std26Base + extra65
  let rawItem := pos (TaxKernel.K.«itemizedDeductions».int h)
  let stTaxDed := pos (TaxKernel.K.«stateIncomeTaxDeducted».int h) + pos (TaxKernel.K.«otherStateIncomeTaxDeducted».int h)
  let moItem := pos (rawItem - stTaxDed) + pos (TaxKernel.K.«ficaTaxPaid».int h) + pos (TaxKernel.K.«culturalContributions».int h)
  let moDed := max moStd moItem
  -- RSMo §§ 143.151, 143.161 exemptions ($0 regular while IRC § 151 is $0; $1,400 HOH/QW; $1,000 senior 65+ dependent)
  let irc151 := pos (TaxKernel.K.«irc151Amount».int h)
  let nDeps : Int := if TaxKernel.K.«dependents».has h then pos (TaxKernel.K.«dependents».int h) else (g.household.children.length : Int)
  let regEx := if irc151 > 0 then
      (if isMfc then 4200 else 2100) + (if moAgi < 20000 then (if isMfc then 1000 else 500) else 0) + 1200 * nDeps
    else 0
  let hohQwEx := if isHoh || isQw then 1400 else 0
  let srDepEx := 1000 * (pos (TaxKernel.K.«dependentsAge65».int h) + pos (TaxKernel.K.«seniorDependents».int h))
  let moEx := regEx + hohQwEx + srDepEx
  -- RSMo § 143.171 partial federal income tax deduction
  let fedTax := pos (TaxKernel.K.«federalTaxPaid».int h) + pos (TaxKernel.K.«federalIncomeTax».int h)
  let fedPct := if moAgi <= 25000 then 35 else if moAgi <= 50000 then 25 else if moAgi <= 100000 then 15 else if moAgi <= 125000 then 5 else 0
  let fedCap := if isMfc then 10000 else 5000
  let fedTaxDed := min fedCap (divR .halfUp (fedTax * fedPct) 100)
  -- RSMo § 143.022 20% business income deduction (maximum 20% in effect for 2025-2026)
  let bizInc := topBiz + (if TaxKernel.K.«applyMoBusinessDeduction».bool h then
    pos (TaxKernel.K.«selfEmployment».int h) + isum (adults.map (fun a => pos a.selfEmployment)) else 0)
  let bizDed := min moAgi (divR .halfUp (bizInc * 20) 100)
  -- RSMo §§ 143.174, 143.175 100% active-duty, National Guard, and Reserve military pay deduction
  let milDed := min moAgi topMil
  -- RSMo § 143.1170 foster parent direct care expenses deduction (up to $5,000 / $2,500 MFS; Form 5870 proration)
  -- Note: RSMo §§ 143.1150 (first-time home buyer) and 143.1160 (long-term dignity) sunset 2024-12-31 ($0 in 2026).
  let fosterExp := pos (TaxKernel.K.«fosterParentExpenses».int h) + pos (TaxKernel.K.«fosterCareExpenses».int h)
  let fosterBaseCap := if isMfs then 2500 else 5000
  let fosterCap :=
    if TaxKernel.K.«fosterDays».has h then
      let d := pos (TaxKernel.K.«fosterDays».int h)
      if d >= 183 then fosterBaseCap
      else
        let pct := divR .halfUp (d * 100) 183
        divR .halfUp (fosterBaseCap * pct) 100
    else if TaxKernel.K.«fosterMonths».has h then
      let m := pos (TaxKernel.K.«fosterMonths».int h)
      if m >= 6 then fosterBaseCap else divR .halfUp (fosterBaseCap * m) 6
    else fosterBaseCap
  let fosterDed := min fosterCap fosterExp
  let taxable := pos (moAgi - moDed - moEx - fedTaxDed - bizDed - milDed - fosterDed)
  -- RSMo § 143.031 married filing combined separate-spouse tax computation
  let resTax :=
    if isMfc && (TaxKernel.K.«spouseWages».has h || TaxKernel.K.«spouseAgi».has h || TaxKernel.K.«spouse1Agi».has h || TaxKernel.K.«spouse2Agi».has h) then
      let sp2 := if TaxKernel.K.«spouse2Agi».has h then pos (TaxKernel.K.«spouse2Agi».int h)
        else if TaxKernel.K.«spouseAgi».has h then pos (TaxKernel.K.«spouseAgi».int h)
        else pos (TaxKernel.K.«spouseWages».int h)
      let sp1 := if TaxKernel.K.«spouse1Agi».has h then pos (TaxKernel.K.«spouse1Agi».int h)
        else if TaxKernel.K.«wages».has h then pos (TaxKernel.K.«wages».int h)
        else pos (moAgi - sp2)
      let totSp := sp1 + sp2
      if totSp > 0 then
        let ti1 := divR .halfUp (taxable * sp1) totSp
        let ti2 := pos (taxable - ti1)
        divR .halfUp (UsGlobal.StateEngine26.bracketBp moBrackets26 ti1) BP
          + divR .halfUp (UsGlobal.StateEngine26.bracketBp moBrackets26 ti2) BP
      else divR .halfUp (UsGlobal.StateEngine26.bracketBp moBrackets26 taxable) BP
    else divR .halfUp (UsGlobal.StateEngine26.bracketBp moBrackets26 taxable) BP
  -- RSMo §§ 143.041, 143.051 nonresident / part-year resident MO-source ratio apportionment
  let taxBeforeCr :=
    if isNonres || isPartYear then
      let moSrc := if TaxKernel.K.«moSourceAgi».has h then pos (TaxKernel.K.«moSourceAgi».int h)
        else if TaxKernel.K.«moSourceIncome».has h then pos (TaxKernel.K.«moSourceIncome».int h)
        else if TaxKernel.K.«moWages».has h then pos (TaxKernel.K.«moWages».int h)
        else moAgi
      if moAgi <= 0 then 0 else divR .halfUp (resTax * min moSrc moAgi) moAgi
    else resTax
  -- RSMo § 143.081 resident credit for income tax / PTET paid to another state
  let otherTaxIn := pos (TaxKernel.K.«otherStateTax».int h) + pos (TaxKernel.K.«otherStatePtetCredit».int h)
    + (if g.household.gross == 0 then pos (TaxKernel.K.«otherStateTaxPaid».int h) else 0)
  let otherInc := if TaxKernel.K.«otherStateIncome».has h then pos (TaxKernel.K.«otherStateIncome».int h) else moAgi
  let otherCap := if moAgi <= 0 then 0 else divR .halfUp (taxBeforeCr * min otherInc moAgi) moAgi
  let otherCr := if isNonres || isPartYear then 0 else min taxBeforeCr (min otherTaxIn otherCap)
  let afterOther := pos (taxBeforeCr - otherCr)
  -- RSMo § 143.436.8-.10 nonrefundable individual PTET member credit
  let ptetCrIn := pos (TaxKernel.K.«ptetCredit».int h) + pos (TaxKernel.K.«moPtetCredit».int h)
  let ptetCr := min afterOther ptetCrIn
  let afterPtet := pos (afterOther - ptetCr)
  -- RSMo § 143.177 Missouri Working Family Tax Credit (20% of federal EIC, nonrefundable, after all other credits, inv <= $4,400)
  let wftcEligible := !isNonres && !isPartYear && !isMfs && !TaxKernel.K.«claimedAsDependent».bool h && topInv <= 4400
  let fedEicVal :=
    if TaxKernel.K.«federalEic».has h || TaxKernel.K.«federalEitc».has h then pos (TaxKernel.K.«federalEic».int h) + pos (TaxKernel.K.«federalEitc».int h)
    else if !adults.isEmpty && fEitc > 0 then fEitc
    else if TaxKernel.K.«earnedIncome».has h || TaxKernel.K.«applyMoWftc».bool h then
      moEic26 nDeps.toNat isMfc (if topEarned > 0 then topEarned else topWages) moAgi
    else 0
  let wftc := if wftcEligible then min afterPtet (divR .halfUp (fedEicVal * 20) 100) else 0
  let netTax := pos (afterPtet - wftc)
  let label := if isNonres then "Missouri income tax (nonresident)"
    else if isPartYear then "Missouri income tax (part-year resident)"
    else "Missouri income tax"
  [charge .pit label moAgi (fun _ => taxable) (fun _ => netTax) (level := .state)
    (statute := s!"Missouri income tax, tax year 2026 (RSMo §§ 143.011, 143.021, 143.031, 143.041, 143.051, 143.081, 143.121, 143.124, 143.125, 143.131, 143.141, 143.151, 143.161, 143.171, 143.177, 143.436); MO AGI {moAgi}, ded {moDed}, ex {moEx}, fedDed {fedTaxDed}, taxable {taxable}, credits {otherCr + ptetCr + wftc}")]

/-- Missouri 2026 SALT Parity Act elective PTET (RSMo § 143.436, 4.7% top individual rate after 20% § 143.022
business income deduction, opt-out exclusion, §§ 143.121/143.141 mods, and PTET loss carryforward) and
corporate PTET member credit against 4% MO CIT (RSMo §§ 143.071, 143.436.9-.10). -/
def moCompanyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.year != 2026 then [] else
  let c := co g
  if TaxKernel.K.«usState».str c != "MO" then [] else
  let ptetElected := TaxKernel.K.«ptetElection».bool c || TaxKernel.K.«moPtetElected».bool c || TaxKernel.K.«moPtet».bool c
  let et := (TaxKernel.K.«entityType».str c).toLower
  if ptetElected then
    if et == "c_corp" || et == "corporation" || TaxKernel.K.«publiclyTradedPartnership».bool c then [] else
    let inc := if TaxKernel.K.«passThroughIncome».has c then pos (TaxKernel.K.«passThroughIncome».int c)
      else if TaxKernel.K.«businessIncome».has c then pos (TaxKernel.K.«businessIncome».int c)
      else pos (TaxKernel.K.«moNetIncome».int c)
    let optOut := pos (TaxKernel.K.«optOutMemberShare».int c)
    let afterOpt := pos (inc - optOut)
    -- RSMo § 143.436.3-.4, § 143.022.4: 20% Missouri business income deduction (after opt-out removal, Form MO-PTE Line 6)
    let sec143022 := if TaxKernel.K.«skip143022».bool c then 0 else divR .halfUp (afterOpt * 20) 100
    let base := pos (afterOpt - sec143022 + pos (TaxKernel.K.«moAdditions».int c) - pos (TaxKernel.K.«moSubtractions».int c)
      - pos (TaxKernel.K.«ptetLossCarryforward».int c))
    let tax := divR .halfUp (base * 470) BP
    [charge .cit "Missouri pass-through entity tax (SALT Parity Act)" inc (fun _ => base) (fun _ => tax) (level := .state)
      (statute := s!"RSMo §§ 143.436.1-.7, 143.022, 143.011 (2026): elective PTET at 4.7% top individual rate on MO net income {base} after 20% § 143.022 deduction ({sec143022})")]
  else if TaxKernel.K.«moCorporateIncome».has c || TaxKernel.K.«ptetCredit».has c || TaxKernel.K.«moPtetCredit».has c then
    let corpInc := if TaxKernel.K.«moCorporateIncome».has c then pos (TaxKernel.K.«moCorporateIncome».int c) else pos (TaxKernel.K.«netIncome».int c)
    let grossCit := divR .halfUp (corpInc * 400) BP
    let cr := min grossCit (pos (TaxKernel.K.«ptetCredit».int c) + pos (TaxKernel.K.«moPtetCredit».int c))
    let netCit := pos (grossCit - cr)
    [charge .cit "Missouri corporate income tax" corpInc (fun _ => corpInc) (fun _ => netCit) (level := .state)
      (statute := s!"RSMo §§ 143.071, 143.436.9-.10 (2026): 4.0% Missouri corporate income tax less nonrefundable PTET member credit ({cr})")]
  else []

/-- Guam Territorial Income Tax and Wage Withholding (2026).
Sources (fetched 2026-12-04):
- 48 U.S.C. § 1421i(a)-(b), (d)(1), (d)(3) (LII https://www.law.cornell.edu/uscode/text/48/1421i, sha256 13b3b6ca2ca366ef):
  "(a) The income-tax laws in force in the United States of America ... shall be held to be likewise in force in Guam"
  "(d)(1) ... Subtitle A (not including chapter 2 and section 931); chapters 24 and 25 of subtitle C ..."
  "(d)(3) ... the rate of tax under sections 871, 881, 884, 1441, 1442, 1443, 1445, and 1446 ... shall be the same as the rate which would apply ... were Guam treated as part of the United States for purposes of the treaty obligations of the United States. The preceding sentence shall not apply ... if, for any taxable year, the taxes of the Guam payor were rebated under Guam law."
- 26 U.S.C. §§ 871(a)(1), 1441(a) (sha256 be746021f3e8789d, 95f50c20b557ecac): 30% statutory withholding on FDAP income.
- 26 U.S.C. § 935; 26 CFR § 1.935-1(a)(2)(i); IRS Pub. 570 (sha256 83a581d18f09f610, 76f166adeb2b6630, f4b6074e0fd7b027):
  bona fide residents of Guam file a single Form 1040 with Guam DRT reporting worldwide income; non-residents file with IRS.
- 26 U.S.C. § 3402(a)(1) (sha256 b915da9d8ff52ef0); IRS Pub. 15-T (2026) Worksheet 1A Standard Withholding Rate Schedules
  (https://www.irs.gov/publications/p15t, sha256 e4cc7add72d2afa9): 2026 annual percentage method (Single std $16,100; MFJ $32,200; HOH $24,150). -/
def guWithholdTax26 (status : String) (wages : Int) : Int :=
  let (stdDed, sched) : Int × Schedule :=
    if status == "mfj" || status == "marriedJoint" || status == "married" then
      (32200, Schedule.ofList [(0, 1000), (24800, 1200), (100800, 2200), (211400, 2400), (403550, 3200), (512450, 3500), (768700, 3700)])
    else if status == "hoh" || status == "headOfHousehold" then
      (24150, Schedule.ofList [(0, 1000), (17700, 1200), (67450, 2200), (105700, 2400), (201750, 3200), (256200, 3500), (640600, 3700)])
    else
      (16100, Schedule.ofList [(0, 1000), (12400, 1200), (50400, 2200), (105700, 2400), (201775, 3200), (256225, 3500), (640600, 3700)])
  let taxable := pos (pos wages - stdDed)
  sched.tax {} taxable

def guEmployerWithholdingCharges (_g : CanonGlobal) (j : Json) : List Charge :=
  let w := pos (TaxKernel.K.«wages».int j)
  let st := TaxKernel.K.«filingStatus».str j "single"
  [charge .pit "Guam wage withholding (Form W-1 / W-2GU)" w (fun b => b) (fun b => guWithholdTax26 st b) (level := .state)
    (statute := "48 U.S.C. § 1421i(d)(1); 26 U.S.C. § 3402(a)(1); IRS Pub. 15-T (2026) Worksheet 1A Standard Withholding Rate Schedule (Guam DRT Form W-1 / W-2GU)")]

/-- Idaho 2026 PIT, withholding, composite pass-through, and corporate income tax extensions
(Idaho Code §§ 63-3013, 63-3013A, 63-3014, 63-3022, 63-3022B, 63-3022C, 63-3022H, 63-3022I, 63-3022K,
63-3022L, 63-3022O, 63-3024, 63-3024A, 63-3025, 63-3026A, 63-3027, 63-3029, 63-3029A, 63-3029B,
63-3029C, 63-3029D, 63-3029G, 63-3029I, 63-3029K, 63-3029L [sunsetted 2026], 63-3029M, 63-3030,
63-3035, 63-3036, 63-3067A, 63-3067B, 63-3067D, 63-3082, 67-7439; IDAPA 35.01.01; ISTC Pub. EPB00744 rev. 07-23-2026).
Delegates to `StateParams26.charges26 "ID"` unchanged when none of the ID-specific extension keys are present. -/
def idCharges26 (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := hr g
  let married := g.household.married
  let adults := g.household.adults
  let filers := if married then adults.take 2 else adults.take 1
  let kids := g.household.children
  let entType := (TaxKernel.K.«entityType».str h).toLower
  let isEsbt := entType == "esbt"
  let isAbe := TaxKernel.K.«abeElection».bool h
  let abeCredit := pos (TaxKernel.K.«idahoAbeTaxCredit».int h) + pos (TaxKernel.K.«abeTaxCredit».int h)
  let otherStAbeTax := pos (TaxKernel.K.«otherStateAbeTaxPaid».int h)
  let isCorp := entType == "corporation" || TaxKernel.K.«apportionableIncome».has h || TaxKernel.K.«idahoCorporateIncome».has h
  let nrOwnerInc := pos (TaxKernel.K.«nonresidentOwnerIdahoIncome».int h)
  let isComposite := nrOwnerInc > 0
  let bonusDep := TaxKernel.K.«bonusDepreciationDiff».int h
  let usGovInt := pos (TaxKernel.K.«usGovInterest».int h)
  let lottery := pos (TaxKernel.K.«idahoLotteryPrize».int h)
  let stRefund := pos (TaxKernel.K.«stateTaxRefund».int h)
  let resInc := pos (TaxKernel.K.«reservationIncome».int h)
  let saltAdd := pos (TaxKernel.K.«itemizedSaltDeduction».int h) + pos (TaxKernel.K.«stateIncomeTaxDeducted».int h)
  let energyUpg := pos (TaxKernel.K.«energyUpgradeExpense».int h)
  let altEnergy := pos (TaxKernel.K.«altEnergyDeviceExpense».int h)
  let qualCapGain := pos (TaxKernel.K.«idahoQualCapGain».int h)
  let adoptExp := pos (TaxKernel.K.«adoptionExpenses».int h)
  let msaContrib := pos (TaxKernel.K.«idahoMsaContrib».int h)
  let residency := TaxKernel.K.«residency».str h
  let isPartYear := residency == "part_year"
  let isNonres := residency == "nonresident"
  let otherStTax := pos (TaxKernel.K.«otherStateTaxPaid».int h)
  let eduContrib := pos (TaxKernel.K.«idahoEduContrib».int h)
  let bizInv := pos (TaxKernel.K.«businessInvestment».int h)
  let muniExp := pos (TaxKernel.K.«muniBondExpenses».int h)
  -- 2026 additional credits, residency/thresholds, PBF, trust donations, and withholding keys
  let resExp := pos (TaxKernel.K.«idahoResearchExpense».int h)
  let resBase := pos (TaxKernel.K.«idahoResearchBaseAmount».int h)
  let resBasic := pos (TaxKernel.K.«idahoBasicResearchPayments».int h)
  let youthContrib := pos (TaxKernel.K.«idahoYouthFacilityContrib».int h)
  let broadbandCost := pos (TaxKernel.K.«broadbandEquipCost».int h)
  let organExp := pos (TaxKernel.K.«liveOrganDonationExpense».int h)
  let wasteEquip := pos (TaxKernel.K.«postconsumerWasteEquipCost».int h)
  let emp529 := pos (TaxKernel.K.«employer529Contrib».int h)
  let emp529N := max 1 (TaxKernel.K.«employer529Employees».int h 1)
  let hasQualKids := TaxKernel.K.«qualifyingChildren».has h
  let trustDon := pos (TaxKernel.K.«trustDonation».int h)
  let hasPbfTrigger := TaxKernel.K.«resident».has h || TaxKernel.K.«includePbf».bool h || TaxKernel.K.«pl86272Exempt».has h
  let scraSpouse := TaxKernel.K.«scraMilitarySpouse».bool h || TaxKernel.K.«militarySpouseNonresident».bool h
  let daysAbsent15 := pos (TaxKernel.K.«daysAbsent15Months».int h)
  let daysInId := TaxKernel.K.«daysInIdaho».int h 0
  let safeHarborNr := daysAbsent15 ≥ 445 && daysInId ≤ 60
  let explicitNonres := TaxKernel.K.«resident».has h && !TaxKernel.K.«resident».bool h
  let hasWh := TaxKernel.K.«idahoWorkdays».has h || TaxKernel.K.«totalWorkDays».has h || TaxKernel.K.«idahoWithholding».bool h
    || TaxKernel.K.«nonresidentMilitary».bool h || TaxKernel.K.«interstateCarrier».bool h
  let hasIdExt := isEsbt || isAbe || abeCredit > 0 || otherStAbeTax > 0 || isCorp || isComposite || bonusDep != 0 || usGovInt > 0 || lottery > 0
    || stRefund > 0 || resInc > 0 || saltAdd > 0 || energyUpg > 0 || altEnergy > 0 || qualCapGain > 0
    || adoptExp > 0 || msaContrib > 0 || isPartYear || isNonres || otherStTax > 0
    || eduContrib > 0 || bizInv > 0 || muniExp > 0
    || resExp > 0 || resBasic > 0 || youthContrib > 0 || broadbandCost > 0 || organExp > 0
    || wasteEquip > 0 || emp529 > 0 || hasQualKids || trustDon > 0 || hasPbfTrigger
    || scraSpouse || safeHarborNr || hasWh
  if !hasIdExt then UsGlobal.StateParams26.charges26 "ID" g
  else if isEsbt then
    -- Idaho Code § 63-3024; IDAPA 35.01.01.075, .078: ESBT S-corporation portion taxed separately at 5.3% flat rate
    let sCorp := pos (TaxKernel.K.«sCorpIncome».int h)
    let esbtTax := divR .halfUp (sCorp * 530) 10000
    [charge .pit "Idaho income tax (ESBT)" sCorp (fun _ => sCorp) (fun _ => esbtTax)
      (level := .state)
      (statute := s!"Idaho Code § 63-3024; IDAPA 35.01.01.075, .078 (2026): ESBT S-corporation portion {sCorp} taxed separately at 5.3% flat rate ({esbtTax}), no standard deduction, distribution deduction, or grocery credit")]
  else if isAbe then
    -- Idaho Code §§ 63-3026B(1)-(3), 63-3025(1)(h), 63-3082; IDAPA 35.01.01.700.04:
    -- Electing partnership or S corporation Affected Business Entity (ABE) pays 5.3% corporate rate
    -- on Idaho-source ABE income (excluding exempt entity members' share), less allowable entity credits,
    -- plus $10 Permanent Building Fund tax per nonresident individual member when stated.
    let rawAbeInc := pos (if TaxKernel.K.«idahoIncome».has h then TaxKernel.K.«idahoIncome».int h else TaxKernel.K.«abeIncome».int h)
    let exemptBp := min 10000 (pos (TaxKernel.K.«exemptMemberShareBp».int h))
    let exemptPart := divR .halfUp (rawAbeInc * exemptBp) 10000
    let abeMods := TaxKernel.K.«idahoModifications».int h
    let abeBase := pos (rawAbeInc - exemptPart + abeMods)
    let abeGross := divR .halfUp (abeBase * 530) 10000
    let abeEntCredits := pos (TaxKernel.K.«abeCredits».int h)
    let abeDue := pos (abeGross - abeEntCredits)
    let nrMembers := pos (TaxKernel.K.«nonresidentMembers».int h)
    let abePbf := nrMembers * 10
    [charge .cit "Idaho affected business entity (ABE) tax" rawAbeInc (fun _ => abeBase) (fun _ => abeDue)
      (level := .state)
      (statute := s!"Idaho Code §§ 63-3026B(1)-(3), 63-3025(1)(h) (2026): electing ABE taxed at 5.3% corporate rate on Idaho ABE income {abeBase} (gross {abeGross}, credits {abeEntCredits}) = {abeDue}")]
      ++ (if nrMembers > 0 then
        [charge .cit "Idaho Permanent Building Fund tax (ABE)" nrMembers (fun _ => nrMembers) (fun _ => abePbf)
          (level := .state)
          (statute := s!"Idaho Code §§ 63-3026B(2)(e), 63-3082 (2026): $10 PBF per nonresident ABE member ({nrMembers}) = {abePbf}")]
        else [])
  else if isCorp then
    -- Idaho Code §§ 63-3025(1)(h), 63-3025(3), 63-3027(10)(a)-(b), 63-3082(1); IDAPA 35.01.01.310.02, .600, .855
    if TaxKernel.K.«pl86272Exempt».bool h then
      [charge .cit "Idaho corporate income tax" 0 (fun _ => 0) (fun _ => 0) (level := .state)
        (statute := "15 U.S.C. §§ 381-384 (P.L. 86-272); Idaho Code § 63-3025; IDAPA 35.01.01.855.03 (2026): exempt from corporate income tax and PBF"),
       charge .cit "Idaho Permanent Building Fund tax" 0 (fun _ => 0) (fun _ => 0) (level := .state)
        (statute := "Idaho Code § 63-3082; IDAPA 35.01.01.855.03 (2026): P.L. 86-272 exempt")]
    else
      let appInc := pos (TaxKernel.K.«apportionableIncome».int h)
      let nonbizInc := pos (TaxKernel.K.«nonbusinessIdahoIncome».int h)
      let directCorpInc := pos (TaxKernel.K.«idahoCorporateIncome».int h)
      let idSales := pos (TaxKernel.K.«idahoSales».int h)
      let totSales := pos (TaxKernel.K.«totalSales».int h)
      let threeF := TaxKernel.K.«threeFactorElection».bool h
      let idTaxable :=
        if appInc > 0 then
          let appBp :=
            if threeF then
              let sHas := totSales > 0
              let sBp := if sHas then divR .halfUp (idSales * 10000) totSales else 0
              let idProp := pos (TaxKernel.K.«idahoProperty».int h)
              let totProp := pos (TaxKernel.K.«totalProperty».int h)
              let pHas := totProp > 0
              let pBp := if pHas then divR .halfUp (idProp * 10000) totProp else 0
              let idPay := pos (TaxKernel.K.«idahoPayroll».int h)
              let totPay := pos (TaxKernel.K.«totalPayroll».int h)
              let wHas := totPay > 0
              let wBp := if wHas then divR .halfUp (idPay * 10000) totPay else 0
              let nFac : Int := (if sHas then 1 else 0) + (if pHas then 1 else 0) + (if wHas then 1 else 0)
              if nFac > 0 then divR .halfUp (sBp + pBp + wBp) nFac else 10000
            else
              if totSales > 0 then divR .halfUp (idSales * 10000) totSales else 10000
          pos (divR .halfUp (appInc * appBp) 10000 + nonbizInc)
        else directCorpInc
      let corpTax := max 20 (divR .halfUp (idTaxable * 530) 10000)
      let unitaryN := max 1 (TaxKernel.K.«unitaryMembers».int h 1)
      let pbfDue := unitaryN * 10
      [charge .cit "Idaho corporate income tax" (if appInc > 0 then appInc else idTaxable) (fun _ => idTaxable) (fun _ => corpTax)
        (level := .state)
        (statute := s!"Idaho Code §§ 63-3025(1)(h), 63-3025(3), 63-3027(10)(a)-(b) (2026): 5.3% corporate rate, $20 minimum tax; apportionment={(if threeF then "3-factor election" else "single-sales-factor")}, Idaho taxable={idTaxable}, tax={corpTax}"),
       charge .cit "Idaho Permanent Building Fund tax" unitaryN (fun _ => unitaryN) (fun _ => pbfDue)
        (level := .state)
        (statute := s!"Idaho Code § 63-3082(1); IDAPA 35.01.01.855.01 (2026): $10 PBF per unitary member ({unitaryN}) = {pbfDue}")]
  else if isComposite then
    -- Idaho Code §§ 63-3022L(1), 63-3025(1)(h), 63-3082(2); IDAPA 35.01.01.291.02
    let compTax := divR .halfUp (nrOwnerInc * 530) 10000
    let nrOwners := max 1 (TaxKernel.K.«nonresidentOwners».int h 1)
    let compPbf := nrOwners * 10
    [charge .pit "Idaho pass-through composite tax" nrOwnerInc (fun _ => nrOwnerInc) (fun _ => compTax)
      (level := .state)
      (statute := s!"Idaho Code §§ 63-3022L(1), 63-3025(1)(h); IDAPA 35.01.01.291.02 (2026): nonresident owner Idaho-source income {nrOwnerInc} taxed at 5.3% corporate rate ({compTax}), no standard deduction, NOL, or capital loss carryover"),
     charge .pit "Idaho Permanent Building Fund tax" nrOwners (fun _ => nrOwners) (fun _ => compPbf)
      (level := .state)
      (statute := s!"Idaho Code § 63-3082(2) (2026): $10 PBF per nonresident individual included on composite return ({nrOwners}) = {compPbf}")]
  else if scraSpouse then
    -- 50 U.S.C. § 4001 (SCRA); Idaho Code § 63-3013; IDAPA 35.01.01.032: qualifying military spouse wages exempt from Idaho income tax
    [charge .pit "Idaho income tax (SCRA exempt military spouse)" 0 (fun _ => 0) (fun _ => 0)
      (level := .state)
      (statute := "50 U.S.C. § 4001 (SCRA); Idaho Code § 63-3013; IDAPA 35.01.01.032 (2026): nonresident military spouse Idaho wages exempt from Idaho income tax")]
  else
    let p := UsGlobal.StateParams26.pID
    match UsGlobal.StateEngine26.engineCompute p g with
    | none => []
    | some r =>
      let effNonres := !isPartYear && (isNonres || safeHarborNr || explicitNonres)
      let fedDed := match UsGlobal.StateEngine26.fed26? g g.raw with
        | some f => pos (f.agi - f.ti)
        | none => 0
      let interest := pos g.household.interest
      let prevUsEx := min (pos (TaxKernel.K.«usBondInterest».int h) + pos (TaxKernel.K.«usTreasuryInterest».int h)) interest
      -- Additions (Idaho Code §§ 63-3022, 63-3022O; IDAPA 35.01.01.105.02, .121.02; Form 39R Part A)
      let bonusAdd := if bonusDep > 0 then bonusDep else 0
      let itemDed := pos (TaxKernel.K.«itemizedDeductions».int h)
      let stdApprox := if married then 32200 else 16100
      let saltAddback := if itemDed > 0 then min saltAdd (pos (itemDed - stdApprox)) else saltAdd
      -- Subtractions (Idaho Code §§ 63-3022, 63-3022B, 63-3022C, 63-3022H, 63-3022I, 63-3022K, 63-3022O, 67-7439; Form 39R Part B)
      let bonusSub := if bonusDep < 0 then -bonusDep else 0
      let usGovSub := if interest > 0 then min usGovInt (pos (interest - prevUsEx)) else usGovInt
      let lotterySub := if lottery > 0 && lottery < 600 then lottery else 0
      let refundSub := stRefund
      let resSub := resInc
      let energySub := energyUpg
      let altYr := TaxKernel.K.«altEnergyYear».int h 1
      let altPct := if altYr == 1 then 40 else if 2 ≤ altYr && altYr ≤ 4 then 20 else 0
      let altEnergySub := min 5000 (divR .halfUp (altEnergy * altPct) 100)
      let capGainSub := divR .halfUp (qualCapGain * 60) 100
      let adoptSub := min 10000 (pos (adoptExp - pos (TaxKernel.K.«adoptionAid».int h)))
      let msaCap := if married then 20000 else 10000
      let msaSub := min msaCap msaContrib
      let muniTot := pos (TaxKernel.K.«otherStateMuniInterest».int h) + pos (TaxKernel.K.«municipalBondInterestOutOfState».int h)
      let muniExpSub := min muniTot muniExp
      let netAdj := bonusAdd + saltAddback - bonusSub - usGovSub - lotterySub - refundSub - resSub
        - energySub - altEnergySub - capGainSub - adoptSub - msaSub - muniExpSub
      let totalAdj := pos (r.stAgi + fedDed + netAdj)
      let idMonths := min 12 (pos (TaxKernel.K.«idahoMonths».int h))
      let (baseShow, taxable) :=
        if isPartYear || effNonres then
          -- Idaho Code § 63-3026A; IDAPA 35.01.01.250-.256 (Form 43): Idaho percentage rounded to 4 decimals (basis points)
          let idAdj :=
            if (h.getObjVal? TaxKernel.K.«idahoSourceIncome».name).toOption.isSome then pos (TaxKernel.K.«idahoSourceIncome».int h)
            else if isPartYear && idMonths > 0 then divR .halfUp (totalAdj * idMonths) 12
            else 0
          let pctBp := if totalAdj ≤ 0 then 0 else min 10000 (divR .halfUp (idAdj * 10000) totalAdj)
          let proratedDed := divR .halfUp (fedDed * pctBp) 10000
          (idAdj, pos (idAdj - proratedDed))
        else
          (pos (r.stAgi + netAdj), pos (r.stAgi + netAdj))
      let gross := divR .halfUp (taxable * 530) 10000
      -- Idaho Code §§ 63-3029, 63-3026B(7)(b); IDAPA 35.01.01.700.04: nonrefundable credit for income tax (including PTE/ABE entity tax) paid to another state
      let otherStInc := pos (TaxKernel.K.«otherStateIncome».int h)
      let otherStCap := if otherStInc > 0 && totalAdj > 0 then divR .halfUp (gross * min otherStInc totalAdj) totalAdj else gross
      let otherStTot := otherStTax + otherStAbeTax
      let otherStCr := if effNonres then 0 else min otherStTot (min otherStCap gross)
      let rem1 := pos (gross - otherStCr)
      -- Idaho Code § 63-3029A; IDAPA 35.01.01.705: nonrefundable credit for contributions to Idaho educational entities
      let eduCap := if married then 1000 else 500
      let eduCr := min (divR .halfUp eduContrib 2) (min (divR .halfUp gross 2) (min eduCap rem1))
      let rem2 := pos (rem1 - eduCr)
      -- Idaho Code § 63-3029B; IDAPA 35.01.01.710-.719 (Form 49): 3% investment tax credit capped at 50% of tax after other-state credit
      let itcRaw := divR .halfUp (bizInv * 3) 100
      let itcCap := divR .halfUp rem1 2
      let itcCr := min itcRaw (min itcCap rem2)
      let rem3 := pos (rem2 - itcCr)
      -- Idaho Code § 63-3029C; IDAPA 35.01.01.730: 50% credit for youth/rehab facility contributions, capped at lesser of 20% of tax or $100 (individuals)
      let youthCr := min (divR .halfUp youthContrib 2) (min (divR .halfUp (gross * 20) 100) (min 100 rem3))
      let rem4 := pos (rem3 - youthCr)
      -- Idaho Code § 63-3029D: 20% credit for postconsumer/postindustrial waste equipment, capped at $30,000/yr
      let wasteCr := min (divR .halfUp (wasteEquip * 20) 100) (min 30000 rem4)
      let rem5 := pos (rem4 - wasteCr)
      -- Idaho Code § 63-3029K; IDAPA 35.01.01.775: nonrefundable live organ donation expenses credit up to $5,000
      let organCr := min (min organExp 5000) rem5
      let rem6 := pos (rem5 - organCr)
      -- Idaho Code § 63-3029M: 20% credit for employer contributions to employee IDeal 529 accounts, up to $500/employee/yr
      let emp529Cr := min (divR .halfUp (emp529 * 20) 100) (min (emp529N * 500) rem6)
      let rem7 := pos (rem6 - emp529Cr)
      -- Idaho Code § 63-3029L: Idaho Child Tax Credit sunsetted for tax years beginning on or after Jan. 1, 2026 ($0)
      -- Idaho Code § 63-3029I; IDAPA 35.01.01.750: 3% broadband equipment credit, capped at lesser of tax due after other credits or $750,000
      let broadbandCr := min (divR .halfUp (broadbandCost * 3) 100) (min 750000 rem7)
      let rem8 := pos (rem7 - broadbandCr)
      -- Idaho Code § 63-3029G; IDAPA 35.01.01.720-.721: 5% Idaho research activities credit, capped at tax due after all other credits
      let researchCr := min (divR .halfUp ((pos (resExp - resBase) + resBasic) * 5) 100) rem8
      let rem9 := pos (rem8 - researchCr)
      -- Idaho Code § 63-3024A (am. 2025 ch. 56): $155/person grocery credit (refundable for full-year residents; prorated & nonrefundable for part-year; $0 for nonresidents)
      let nPersons : Int := filers.length + kids.length
      let grocCr :=
        if effNonres then 0
        else if isPartYear then min rem9 (divR .halfUp (nPersons * 155 * idMonths) 12)
        else nPersons * 155
      -- Idaho Code § 63-3026B(7)(a): refundable credit for non-exempt individual member's pro rata share of Idaho ABE tax paid
      let totCr := otherStCr + eduCr + itcCr + youthCr + wasteCr + organCr + emp529Cr + broadbandCr + researchCr + grocCr + abeCredit
      let pitName := if isPartYear then "Idaho income tax (part-year resident)"
        else if effNonres then "Idaho income tax (nonresident)"
        else "Idaho income tax"
      let pitCharge := charge .pit pitName baseShow (fun _ => taxable) (fun _ => gross)
        (credit := totCr) (refundable := (!isPartYear && !effNonres) || abeCredit > 0) (level := .state)
        (statute := s!"Idaho income tax, tax year 2026 (Idaho Code §§ 63-3013, 63-3022, 63-3024, 63-3024A, 63-3026A, 63-3029..63-3029M [63-3029L CTC sunsetted 2026]; IDAPA 35.01.01): base {baseShow}, taxable {taxable}, gross {gross}, credits {totCr}")
      -- Idaho Code §§ 63-3030, 63-3082..3087; IDAPA 35.01.01.855: $10 Permanent Building Fund tax when required to file return
      let pbfCharges :=
        if !hasPbfTrigger then []
        else
          let isHoh := !married && (kids.length > 0 || (TaxKernel.K.«filingStatus».str h).toLower == "hoh")
          let over65 : Int := (filers.filter (fun a => a.age ≥ 65)).length
          let resThresh := (if married then 32200 else if isHoh then 24150 else 16100)
            + (if married then over65 * 1650 else if over65 > 0 then 2050 else 0)
          let grossInc := pos g.household.gross
          let reqFile :=
            if TaxKernel.K.«pl86272Exempt».bool h then false
            else if isPartYear || effNonres then baseShow > 2500
            else grossInc ≥ resThresh
          let pbfDue : Int := if reqFile then 10 else 0
          [charge .pit "Idaho Permanent Building Fund tax" (if reqFile then 1 else 0) (fun x => x) (fun _ => pbfDue)
            (level := .state)
            (statute := s!"Idaho Code §§ 63-3030, 63-3082(1); IDAPA 35.01.01.855 (2026): $10 PBF tax if required to file (gross={grossInc}, thresh={resThresh}, reqFile={reqFile})")]
      -- Idaho Code §§ 63-3067A, 63-3067B, 63-3067D; IDAPA 35.01.01.860: irrevocable trust account donation
      let trustCharges :=
        if trustDon > 0 then
          [charge .pit "Idaho trust account donation" trustDon (fun x => x) (fun x => x)
            (level := .state)
            (statute := s!"Idaho Code §§ 63-3067A, 63-3067B, 63-3067D; IDAPA 35.01.01.860 (2026): irrevocable trust account donation {trustDon}")]
        else []
      -- Idaho Code §§ 63-3035, 63-3036; IDAPA 35.01.01.870-.871; ISTC Pub. EPB00744 (07-23-2026): employer withholding on Idaho-sourced wages
      let whCharges :=
        if !hasWh then []
        else
          let adultW := adults.foldl (fun acc a => acc + pos a.wages) 0
          let wTot := if TaxKernel.K.«wages».has h then pos (TaxKernel.K.«wages».int h) else adultW
          let idDays := pos (TaxKernel.K.«idahoWorkdays».int h)
          let totDays := pos (TaxKernel.K.«totalWorkDays».int h)
          let exemptCarrier := TaxKernel.K.«nonresidentMilitary».bool h || TaxKernel.K.«interstateCarrier».bool h
          let idWages :=
            if exemptCarrier then 0
            else if totDays > 0 then divR .halfUp (wTot * min idDays totDays) totDays
            else wTot
          let whExempt := if married then 32200 else 16100
          let whTax := divR .halfUp (pos (idWages - whExempt) * 530) 10000
          [charge .pit "Idaho wage withholding" idWages (fun x => pos (x - whExempt)) (fun _ => whTax)
            (level := .state)
            (statute := s!"Idaho Code §§ 63-3035, 63-3036; IDAPA 35.01.01.871; ISTC Pub. EPB00744 rev. 07-23-2026 (2026): Idaho-sourced wages {idWages}, exempt {whExempt}, 5.3% withholding = {whTax}")]
      [pitCharge] ++ pbfCharges ++ trustCharges ++ whCharges


def guCharges26 (g : CanonGlobal) : List Charge :=
  let h := hr g
  -- Guam Real Property Tax (11 GCA Ch. 24 §§ 24102(f), 24103(a)-(b), 24105(b), 24110, 24112, 24401.1, 24401.2, 24402(a)):
  -- Value = 90% of appraised value (§ 24102(f)); rates 7/72% land & 7/18% improvements (§ 24103(a)),
  -- plus additional 7/18% on improvements with value >= $1,000,000 (§ 24103(b));
  -- $50,000 Home Tax Exemption on appraised improvements then land (§ 24402(a));
  -- 20% reduced tax rate for qualifying seniors age >= 55 (§ 24110) or disabled citizens (§ 24112);
  -- 100% exemption for 100% disabled veterans (§ 24401.1) and Gold Star spouses/parents (§ 24401.2).
  let rptCharges : List Charge :=
    let propVal := pos (TaxKernel.K.«propertyValue».int h)
    let landIn := pos (TaxKernel.K.«landValue».int h)
    let imprIn := pos (TaxKernel.K.«improvementValue».int h) + pos (TaxKernel.K.«buildingValue».int h)
    if propVal == 0 && landIn == 0 && imprIn == 0 then []
    else
      let solarExcl := pos (TaxKernel.K.«solarValue».int h) + pos (TaxKernel.K.«photovoltaicValue».int h)
      let landOnly := TaxKernel.K.«landOnly».bool h
      let rawImpr := if imprIn > 0 then imprIn else if landOnly then 0 else propVal
      let rawLand := if landIn > 0 then landIn else if landOnly then propVal else 0
      let apprImpr := pos (rawImpr - solarExcl)
      let apprLand := rawLand
      let totalAppr := apprImpr + apprLand
      let isHome := TaxKernel.K.«homestead».bool h || TaxKernel.K.«primaryResidence».bool h || TaxKernel.K.«ownerOccupied».bool h
      let fullExempt := isHome && (TaxKernel.K.«disabledVeteran».bool h || TaxKernel.K.«disabledVeteran100».bool h || TaxKernel.K.«goldStar».bool h)
      let imprValFull := divR .halfUp (apprImpr * 90) 100
      let landValFull := divR .halfUp (apprLand * 90) 100
      let imprNum : Int := if imprValFull ≥ 1000000 then 14 else 7
      let effImpr := if isHome then pos (apprImpr - 50000) else apprImpr
      let unusedHome := if isHome then pos (50000 - apprImpr) else 0
      let effLand := pos (apprLand - unusedHome)
      -- 7/72% * 90% = 7/8000 of appraised land; (imprNum/18)% * 90% = imprNum/2000 of appraised improvements
      let landTax := divR .halfUp (effLand * 7) 8000
      let imprTax := divR .halfUp (effImpr * imprNum) 2000
      let baseTax := landTax + imprTax
      let isReduced20 := isHome && (TaxKernel.K.«senior».bool h || TaxKernel.K.«seniorCitizen».bool h || TaxKernel.K.«disabled».bool h || TaxKernel.K.«disabledCitizen».bool h)
      let rptDue :=
        if fullExempt then 0
        else if isReduced20 then divR .halfUp (baseTax * 20) 100
        else baseTax
      [charge .propertyRecurrent "Guam real property tax" totalAppr (fun _ => imprValFull + landValFull) (fun _ => rptDue) (level := .state)
        (statute := "11 GCA Ch. 24 §§ 24102(f), 24103(a)-(b), 24105(b), 24110, 24112, 24401.1, 24401.2, 24402(a) (2026): value = 90% of appraised value; 7/72% land, 7/18% improvements (+7/18% when improvement value >= $1,000,000); $50,000 Home Tax Exemption; 20% reduced rate for qualifying seniors/disabled; 100% exemption for 100% disabled veterans and Gold Star families")]
  let pitCharges : List Charge :=
    if TaxKernel.K.«guEmployerWithholding».bool h then
      let w := pos (TaxKernel.K.«wages».int h (if g.household.gross > 0 then g.household.gross else 0))
      let st := TaxKernel.K.«filingStatus».str h (if g.household.married then "mfj" else "single")
      [charge .pit "Guam wage withholding (Form W-1 / W-2GU)" w (fun b => b) (fun b => guWithholdTax26 st b) (level := .state)
        (statute := "48 U.S.C. § 1421i(d)(1); 26 U.S.C. § 3402(a)(1); IRS Pub. 15-T (2026) Worksheet 1A Standard Withholding Rate Schedule (Guam DRT Form W-1 / W-2GU)")]
    else if TaxKernel.K.«nonresidentAlien».bool h then
      let fdap := pos (TaxKernel.K.«guamSourceDividends».int h) + pos (TaxKernel.K.«guamSourceFdap».int h) + pos (TaxKernel.K.«guamSourceInterest».int h) + pos (TaxKernel.K.«guamSourceRoyalties».int h)
      let rebated := TaxKernel.K.«guamPayorRebated».bool h
      let treatyBp := TaxKernel.K.«treatyRateBp».int h (-1)
      let rateBp : Int := if !rebated && treatyBp ≥ 0 && treatyBp < 3000 then treatyBp else 3000
      [charge .pit "Guam nonresident alien FDAP withholding" fdap (fun b => b) (fun b => bp b rateBp) (level := .state)
        (statute := if !rebated && treatyBp ≥ 0 && treatyBp < 3000 then
          s!"48 U.S.C. § 1421i(d)(3); 26 U.S.C. §§ 871(a)(1), 1441(a): U.S. treaty rate ({rateBp} bp) applies to Guam-source FDAP from non-rebated Guam payor"
        else if rebated && treatyBp ≥ 0 && treatyBp < 3000 then
          "48 U.S.C. § 1421i(d)(3); 26 U.S.C. §§ 871(a)(1), 1441(a): 30% statutory rate (treaty reduction inapplicable where Guam payor taxes were rebated under Guam law)"
        else
          "48 U.S.C. § 1421i(d)(3); 26 U.S.C. §§ 871(a)(1), 1441(a): 30% statutory rate on Guam-source FDAP income")]
    else if (TaxKernel.K.«bonaFideResident».has h && !TaxKernel.K.«bonaFideResident».bool h && !TaxKernel.K.«resident».bool h)
        || (TaxKernel.K.«resident».has h && !TaxKernel.K.«resident».bool h && !TaxKernel.K.«bonaFideResident».bool h) then
      []
    else
      let topW := pos (TaxKernel.K.«wages».int h)
      let topSe := pos (TaxKernel.K.«selfEmploymentIncome».int h) + pos (TaxKernel.K.«selfEmployment».int h)
      let nKids := pos (TaxKernel.K.«children@count».int h)
      let synthKids : List Compare26.Child := List.replicate nKids.toNat { age := 5 }
      let cOpt : Option Compare26.Canon :=
        match Compare26.parseCanon g.raw with
        | .ok c0 =>
          let hasAdultInc := c0.adults.any (fun a => a.wages > 0 || a.selfEmployment > 0 || a.pension > 0)
          let kids := if c0.children.isEmpty && nKids > 0 then synthKids else c0.children
          if !hasAdultInc && (topW > 0 || topSe > 0) then
            some { c0 with year := 2026, adults := [{ wages := topW, selfEmployment := topSe }], children := kids }
          else
            some { c0 with year := 2026, children := kids }
        | .error _ =>
          if topW > 0 || topSe > 0 then
            some { id := "gu", year := 2026, married := g.household.married, adults := [{ wages := topW, selfEmployment := topSe }], children := synthKids }
          else none
      match cOpt with
      | none => []
      | some c1 =>
        let o := Compare26.Us.out c1
        let niit := isum (o.surtaxes.map (·.2))
        -- Allow negative mirrorTax for refundable EITC (11 GCA Ch. 42 §§ 42101-42104; 26 U.S.C. § 32;
        -- IRS Rev. Proc. 2025-32 § 3.06) and refundable ACTC (26 U.S.C. § 24(d); 48 U.S.C. § 1421i(a)).
        let mirrorTax := o.incomeTax + niit
        -- 11 GCA Ch. 43 §§ 43102(b), 43103, 43108 (Educator Appreciation Act): rebate up to $500 of Guam PIT paid
        -- on qualified classroom expenses exceeding $250, "less any unreimbursed employee expenses upon which a
        -- deduction from adjusted gross income is based" (IRC § 62(a)(2)(D) deduction applied in Compare26.Us.out:
        -- up to $300 single / $600 MFJ).
        let educExp := pos (TaxKernel.K.«educatorExpenses».int h)
        let fedEducDed := min educExp (if c1.married then 600 else 300)
        let qualEducExp := pos (educExp - max 250 fedEducDed)
        let educRebate :=
          if qualEducExp > 0 && (!TaxKernel.K.«eligibleEducator».has h || TaxKernel.K.«eligibleEducator».bool h) && mirrorTax > 0 then
            min (min 500 qualEducExp) mirrorTax
          else 0
        -- 11 GCA Ch. 34 §§ 34101-34104 (Tax Rebates): 75% PIT rebate on foreign-source earned income
        -- derived outside Guam, the U.S., its states, territories, or possessions.
        let fei := pos (TaxKernel.K.«guForeignEarnedIncome».int h)
        let totEarned := isum (c1.adults.map (fun a => pos a.wages + pos a.selfEmployment))
        let afterEduc := mirrorTax - educRebate
        let feiRebate :=
          if fei > 0 && afterEduc > 0 && totEarned > 0 then
            let shareTax := divR .halfUp (afterEduc * min fei totEarned) totEarned
            min afterEduc (divR .halfUp (shareTax * 75) 100)
          else 0
        let netTax := afterEduc - feiRebate
        let seInc := isum (c1.adults.map (·.selfEmployment))
        [flatCharge .pit "Guam Territorial income tax" netTax (level := .state)
          (statute := "48 U.S.C. § 1421i(a)-(b), (d)(1); 26 U.S.C. § 935; 11 GCA Ch. 42 §§ 42101-42104 (EITC mirror, Rev. Proc. 2025-32), Ch. 43 §§ 43102-43103 (Educator rebate <= $500 on expenses > $250), Ch. 34 §§ 34101-34104 (75% foreign earned income PIT rebate)")]
        ++ (if seInc > 0 then
          [charge .sscEmployee "Guam Territorial self-employment tax (excluded under 48 U.S.C. § 1421i(d)(1))" seInc (fun b => b) (fun _ => 0) (level := .state)
            (statute := "48 U.S.C. § 1421i(d)(1): IRC Chapter 2 (26 U.S.C. §§ 1401-1403) self-employment tax excluded from Guam Territorial Income Tax; paid to IRS")]
        else [])
  pitCharges ++ rptCharges


/-- CNMI Chapter 2 Wage and Salary Tax cliff rate schedule (4 CMC §§ 1201, 1202, 1204;
CNMI Form 1040NMI (2026)): rate applies to total wages and salaries, not marginally. -/
def mpWageTax26 (wages : Int) : Int :=
  let w := pos wages
  let pct : Int :=
    if w <= 1000 then 0
    else if w <= 5000 then 2
    else if w <= 7000 then 3
    else if w <= 15000 then 4
    else if w <= 22000 then 5
    else if w <= 30000 then 6
    else if w <= 40000 then 7
    else if w <= 50000 then 8
    else 9
  divR .halfUp (w * pct) 100

/-- CNMI Chapter 7 NMTIT Rebate Offset schedule (4 CMC § 1708(b)(1)(i), amended through PL 24-05 § 3;
CNMI Form 1040CM Schedule OS-3405A (2026)): 90% up to $20,000; $18,000 + 70% over $20,000 up to $100,000;
$74,000 + 50% over $100,000. -/
def mpRebateOffset26 (rebateBase : Int) : Int :=
  let rb := pos rebateBase
  if rb <= 0 then 0
  else if rb <= 20000 then divR .halfUp (rb * 90) 100
  else if rb <= 100000 then 18000 + divR .halfUp ((rb - 20000) * 70) 100
  else 74000 + divR .halfUp ((rb - 100000) * 50) 100

/-- Northern Mariana Islands (MP) 2026 territorial taxes (4 CMC Div. 1, Ch. 2, Ch. 7, Ch. 8):
- Chapter 2 Wage and Salary Tax (4 CMC §§ 1201, 1204, 1205) with optional Education Tax Credit (max $5,000);
- Chapter 7 NMTIT mirror IRC Subtitle A (4 CMC §§ 1701, 1702), less nonrefundable § 1206 wage tax credit
  (and optional § 1307 BGRT credit), less § 1708(b)-(c) rebate offset (90%/70%/50%);
- Employer payroll withholding mode (`mpEmployerWithholding` / `employerWithholding`):
  Chapter 2 wage withholding (4 CMC § 1821), Chapter 7 NMTIT withholding (4 CMC § 1702(a)(2);
  26 U.S.C. § 3402; IRS Pub. 15-T Worksheet 1A), and $0 UI (excluded from FUTA under 26 U.S.C. § 3306(j)). -/
def mpCharges26 (g : CanonGlobal) : List Charge :=
  let h := hr g
  let topW := pos (TaxKernel.K.«wages».int h)
  let adultW := isum (g.household.adults.map (fun a => pos a.wages))
  let wagesTot := if adultW > 0 then adultW else topW
  let fSt := TaxKernel.K.«filingStatus».str h (if g.household.married then "mfj" else "single")
  let isMarried := g.household.married || fSt == "mfj" || fSt == "marriedJoint" || fSt == "married"
  if TaxKernel.K.«mpEmployerWithholding».bool h || TaxKernel.K.«employerWithholding».bool h then
    let w := if wagesTot > 0 then wagesTot else pos g.household.gross
    [ charge .pit "CNMI Chapter 2 wage withholding (4 CMC § 1821)" w (fun b => b) (fun b => mpWageTax26 b) (level := .state)
        (statute := "4 CMC §§ 1201, 1204, 1821(a); CNMI Form OS-3710 Col. 1A (2026): employer withholding of Chapter 2 Wage and Salary Tax (0%/2%/3%/4%/5%/6%/7%/8%/9% cliff rate on total wages)")
    , charge .pit "CNMI Chapter 7 NMTIT wage withholding (4 CMC § 1702)" w (fun b => b) (fun b => guWithholdTax26 fSt b) (level := .state)
        (statute := "4 CMC § 1702(a)(2); 26 U.S.C. § 3402(a)(1); IRS Pub. 15-T (2026) Worksheet 1A; CNMI Form OS-3710 Col. 1B: employer withholding of Chapter 7 NMTIT")
    , charge .sscEmployer "CNMI unemployment insurance (not levied)" w (fun _ => 0) (fun _ => 0) (level := .state)
        (statute := "26 U.S.C. § 3306(j)(1)-(2); 4 CMC Div. 1 (2026): CNMI is excluded from FUTA definition of State and levies no territorial unemployment insurance tax")
    ]
  else
    let wageTaxGross := mpWageTax26 wagesTot
    let eduCr := min 5000 (pos (TaxKernel.K.«educationTaxCredit».int h))
    let eduCrApplied := min eduCr wageTaxGross
    let wageTaxNet := wageTaxGross - eduCrApplied
    let wageCharges : List Charge :=
      if wagesTot > 0 then
        [charge .pit "CNMI Wage and Salary Tax (4 CMC § 1201)" wagesTot (fun b => b) (fun _ => wageTaxGross)
          (credit := eduCrApplied) (level := .state)
          (statute := s!"4 CMC §§ 1201, 1202, 1204, 1205; CNMI Form 1040NMI (2026): cliff tax on total CNMI wages ({wagesTot}), gross={wageTaxGross}, § 1205 education credit={eduCrApplied}, net={wageTaxNet}")]
      else []
    let topSe := pos (TaxKernel.K.«selfEmploymentIncome».int h) + pos (TaxKernel.K.«selfEmployment».int h)
    let nKids := pos (TaxKernel.K.«children@count».int h)
    let synthKids : List Compare26.Child := List.replicate nKids.toNat { age := 5 }
    let cOpt : Option Compare26.Canon :=
      match Compare26.parseCanon g.raw with
      | .ok c0 =>
        let hasAdultInc := c0.adults.any (fun a => a.wages > 0 || a.selfEmployment > 0 || a.pension > 0)
        let kids := if c0.children.isEmpty && nKids > 0 then synthKids else c0.children
        if !hasAdultInc && (topW > 0 || topSe > 0) then
          some { c0 with year := 2026, married := isMarried, adults := [{ wages := topW, selfEmployment := topSe }], children := kids }
        else
          some { c0 with year := 2026, married := isMarried, children := kids }
      | .error _ =>
        if topW > 0 || topSe > 0 then
          some { id := "mp", year := 2026, married := isMarried, adults := [{ wages := topW, selfEmployment := topSe }], children := synthKids }
        else none
    let nmtitCharges : List Charge :=
      match cOpt with
      | none => []
      | some c1 =>
        let o := Compare26.Us.out c1
        let niit := isum (o.surtaxes.map (·.2))
        let grossNmtit := o.incomeTax + niit
        let nonCnmiBp := min 10000 (pos (TaxKernel.K.«nonCnmiSourceRatioBp».int h))
        let bgrtCr := pos (TaxKernel.K.«bgrtCredit».int h)
        let nonrefCr := wageTaxNet + bgrtCr
        let (crApplied, rebateBase, rebateAmt, netNmtit) :=
          if grossNmtit <= 0 then (0, 0, 0, grossNmtit)
          else
            let nonCnmiTax := if nonCnmiBp > 0 then divR .halfUp (grossNmtit * nonCnmiBp) 10000 else 0
            let cnmiGrossTax := grossNmtit - nonCnmiTax
            let crApp := min cnmiGrossTax nonrefCr
            let rb := cnmiGrossTax - crApp
            let reb := mpRebateOffset26 rb
            (crApp, rb, reb, (rb - reb) + nonCnmiTax)
        let seInc := isum (c1.adults.map (·.selfEmployment))
        [flatCharge .pit "CNMI Territorial Income Tax (NMTIT, net of § 1206 credit and § 1708 rebate)" netNmtit (level := .state)
          (statute := s!"4 CMC §§ 1701, 1702, 1206, 1708(b)-(c); CNMI Form 1040CM / Sch. OS-3405A (2026): mirror IRC Subtitle A gross NMTIT={grossNmtit}, § 1206/1307 credit={crApplied}, rebate base={rebateBase}, § 1708 rebate (90%/70%/50%)={rebateAmt}, net NMTIT={netNmtit}")]
        ++ (if seInc > 0 then
          [charge .sscEmployee "CNMI Territorial self-employment tax (excluded under 4 CMC § 1702)" seInc (fun b => b) (fun _ => 0) (level := .state)
            (statute := "4 CMC § 1702(a)(1); 26 U.S.C. §§ 1401-1403: IRC Chapter 2 self-employment tax excluded from NMTIT; paid to IRS")]
        else [])
    wageCharges ++ nmtitCharges


/-- Minnesota 2026 Net Investment Income Tax (Minn. Stat. § 290.033, Laws 2026 c 128 art 1 s 21):
1% on net investment income of individuals, estates, and trusts in excess of $1,000,000 (unindexed);
class 2a agricultural land gain under § 273.13 subd. 23 excluded. -/
def mnNiitCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := hr g
  let niiBase :=
    if TaxKernel.K.«netInvestmentIncome».has h then pos (TaxKernel.K.«netInvestmentIncome».int h)
    else pos g.household.interest + pos g.household.dividends + pos g.household.capitalGains + pos g.household.rentalIncome
  let agExcl := pos (TaxKernel.K.«class2aAgGain».int h)
  let nii := pos (niiBase - agExcl)
  let excess := pos (nii - 1000000)
  if excess <= 0 then [] else
  let fullTax := divR .halfUp (excess * 100) BP
  let tax :=
    if TaxKernel.K.«mnNetInvestmentIncome».has h && nii > 0 then
      divR .halfUp (fullTax * min nii (pos (TaxKernel.K.«mnNetInvestmentIncome».int h))) nii
    else fullTax
  if tax <= 0 then [] else
  [charge .pit "Minnesota net investment income tax" nii (fun b => pos (b - 1000000)) (fun _ => tax) (level := .state)
    (statute := "Minn. Stat. § 290.033 (2026): 1% on net investment income over $1,000,000 (excluding class 2a agricultural land gain)")]

/-- Minnesota 2026 Alternative Minimum Tax on individuals (Minn. Stat. § 290.091, subd. 1 & 3;
TY 2026 indexed exemptions from MN House Research Short Subjects 'Minnesota Alternative Minimum Tax', Oct 2026):
6.75% of (AMTI - exemption) over regular tax; TY 2026 exemptions $97,470 MFJ / $73,100 Single or HoH / $48,740 MFS,
phased out at 25% of AMTI over unindexed IRC § 55(d)(2) thresholds ($150,000 MFJ / $112,500 Single or HoH / $75,000 MFS). -/
def mnAmtCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  match UsGlobal.StateEngine26.engineCompute UsGlobal.StateParams26.pMN g with
  | none => []
  | some r =>
    let h := hr g
    let rawFs := (TaxKernel.K.«filingStatus».str h).toLower
    let filing : UsGlobal.StateEngine26.StFiling :=
      if rawFs == "mfj" || rawFs == "marriedfilingjointly" || rawFs == "marriedjoint" then UsGlobal.StateEngine26.StFiling.mfj
      else if rawFs == "mfs" || rawFs == "marriedfilingseparately" then UsGlobal.StateEngine26.StFiling.mfs
      else if rawFs == "hoh" || rawFs == "headofhousehold" then UsGlobal.StateEngine26.StFiling.hoh
      else if rawFs == "single" then UsGlobal.StateEngine26.StFiling.single
      else r.filing
    let adults := g.household.adults
    let filers := if g.household.married then adults.take 2 else adults.take 1
    let adWages := isum (filers.map (fun a => pos a.wages))
    let addWages := if adWages == 0 then pos (TaxKernel.K.«wages».int h) else 0
    let stAgi := r.stAgi + addWages
    let amtDed :=
      (if pos (TaxKernel.K.«itemizedDeductions».int h) > 0 then pos g.household.charitable else 0)
      + pos (TaxKernel.K.«amtAllowableItemized».int h)
    let amti := pos (stAgi + pos (TaxKernel.K.«amtPreferences».int h) + pos (TaxKernel.K.«amtAdjustments».int h)
      + pos (TaxKernel.K.«privateActivityBondInterest».int h) - amtDed)
    let baseEx := if filing == UsGlobal.StateEngine26.StFiling.mfj then 97470 else if filing == UsGlobal.StateEngine26.StFiling.mfs then 48740 else 73100
    let poThresh := if filing == UsGlobal.StateEngine26.StFiling.mfj then 150000 else if filing == UsGlobal.StateEngine26.StFiling.mfs then 75000 else 112500
    let ex := pos (baseEx - divR .halfUp (pos (amti - poThresh) * 2500) BP)
    let tentative := divR .halfUp (pos (amti - ex) * 675) BP
    let regTax := pos r.taxLeft
    let amt := pos (tentative - regTax)
    if amt <= 0 then [] else
    [charge .pit "Minnesota alternative minimum tax" amti (fun b => pos (b - ex)) (fun _ => amt) (level := .state)
      (statute := s!"Minn. Stat. § 290.091 subd. 1, 3 (TY 2026): 6.75% of AMTI ({amti}) less exemption ({ex}) = {tentative} over regular tax ({regTax})")]

/-- Minnesota 2026 Refundable Child Tax Credit and Working Family Credit (Minn. Stat. §§ 290.0661 & 290.0671;
TY 2026 indexed amounts from MN House Research Short Subjects 'Minnesota Child Tax Credit and Working Family Credit', May 2026):
CTC $1,800 per qualifying child under 18; WFC 4% of first $9,690 earned income (max $388) plus $1,020/$2,330/$2,770 for 1/2/3+ older qualifying children;
joint phaseout of 12% (9% if only older qualifying children and no children under 18) of max(FAGI, earned) over $38,770 MFJ / $32,680 unmarried;
disqualified for MFS, nonresident, claimed as dependent, or investment income > $12,200. -/
def mnCtcWfcCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  match UsGlobal.StateEngine26.engineCompute UsGlobal.StateParams26.pMN g with
  | none => []
  | some r =>
    let h := hr g
    let rawFs := (TaxKernel.K.«filingStatus».str h).toLower
    let filing : UsGlobal.StateEngine26.StFiling :=
      if rawFs == "mfj" || rawFs == "marriedfilingjointly" || rawFs == "marriedjoint" then UsGlobal.StateEngine26.StFiling.mfj
      else if rawFs == "mfs" || rawFs == "marriedfilingseparately" then UsGlobal.StateEngine26.StFiling.mfs
      else if rawFs == "hoh" || rawFs == "headofhousehold" then UsGlobal.StateEngine26.StFiling.hoh
      else if rawFs == "single" then UsGlobal.StateEngine26.StFiling.single
      else r.filing
    let invInc := pos g.household.interest + pos g.household.dividends + pos g.household.capitalGains + pos g.household.rentalIncome
    if filing == UsGlobal.StateEngine26.StFiling.mfs || TaxKernel.K.«nonresident».bool h || TaxKernel.K.«claimedAsDependent».bool h || invInc > 12200 then [] else
    let adults := g.household.adults
    let filers := if g.household.married then adults.take 2 else adults.take 1
    let adWages := isum (filers.map (fun a => pos a.wages))
    let addWages := if adWages == 0 then pos (TaxKernel.K.«wages».int h) else 0
    let earned := isum (filers.map (fun a => pos a.wages + pos a.selfEmployment)) + addWages
    let youngKids : Nat :=
      if TaxKernel.K.«dependentsUnder18».has h || TaxKernel.K.«qualifyingOlderChildren».has h then (pos (TaxKernel.K.«dependentsUnder18».int h)).toNat
      else (g.household.children.filter (fun c => c.age < 18)).length
    let olderKids : Nat :=
      if TaxKernel.K.«dependentsUnder18».has h || TaxKernel.K.«qualifyingOlderChildren».has h then (pos (TaxKernel.K.«qualifyingOlderChildren».int h)).toNat
      else (g.household.children.filter (fun c => 18 <= c.age && c.age <= 23)).length
    let ctc : Int := Int.ofNat youngKids * 1800
    let hasEligibleAge := filers.any (fun a => 19 <= a.age && a.age < 65)
    let wfcElig := earned > 0 && (youngKids > 0 || olderKids > 0 || hasEligibleAge)
    let baseWfc := min 388 (divR .halfUp (min earned 9690 * 400) BP)
    let olderAdd : Int :=
      if olderKids == 0 then 0 else if olderKids == 1 then 1020 else if olderKids == 2 then 2330 else 2770
    let wfc := if wfcElig then baseWfc + olderAdd else 0
    let totalCredit := ctc + wfc
    if totalCredit <= 0 then [] else
    let thresh := if filing == UsGlobal.StateEngine26.StFiling.mfj then 38770 else 32680
    let rateBp := if olderKids > 0 && youngKids == 0 then 900 else 1200
    let fagi := r.fedAgi + addWages
    let poBase := max fagi earned
    let reduction := divR .halfUp (pos (poBase - thresh) * rateBp) BP
    let net0 := pos (totalCredit - reduction)
    let netCredit :=
      if TaxKernel.K.«mnSourceIncome».has h && fagi > 0 then
        divR .halfUp (net0 * min fagi (pos (TaxKernel.K.«mnSourceIncome».int h))) fagi
      else net0
    if netCredit <= 0 then [] else
    [charge .pit "Minnesota child and working family tax credit" poBase id (fun _ => 0)
      (credit := netCredit) (refundable := true) (level := .state)
      (statute := s!"Minn. Stat. §§ 290.0661, 290.0671 (TY 2026): CTC {ctc} + WFC {wfc} - phaseout {reduction} = {netCredit}")]

/-- Minnesota 2026 PIT wrapper combining StateParams26 regular income tax with NIIT (§ 290.033),
AMT (§ 290.091), and refundable Child & Working Family Credit (§§ 290.0661, 290.0671). -/
def mnCharges26 (g : CanonGlobal) : List Charge :=
  UsGlobal.StateParams26.charges26 "MN" g ++ mnNiitCharges g ++ mnAmtCharges g ++ mnCtcWfcCharges g

/-- Minnesota 2026 Elective Pass-Through Entity Tax (Minn. Stat. § 289A.08 subd. 7a, Laws 2026 c 128 art 2 s 17):
Qualifying partnership or S corporation electing PTET pays 9.85% (highest individual rate under § 290.06 subd. 2c)
on qualifying owners' Minnesota income plus 1% net investment income tax (§ 290.033) on NII over $1,000,000. -/
def mnCompanyCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 || g.entity != .company then [] else
  let c := co g
  if TaxKernel.K.«usState».str c != "MN" || !TaxKernel.K.«ptetElection».bool c then [] else
  let ent := (TaxKernel.K.«entity».str c).toLower
  if ent == "c_corp" || ent == "ccorp" || ent == "corporation" then [] else
  let inc := if TaxKernel.K.«qualifyingOwnerIncome».has c then pos (TaxKernel.K.«qualifyingOwnerIncome».int c) else pos (TaxKernel.K.«netIncome».int c)
  let niitEx := pos (pos (TaxKernel.K.«netInvestmentIncome».int c) - 1000000)
  let niitTax := if niitEx > 0 then divR .halfUp (niitEx * 100) BP else 0
  let tax := divR .halfUp (inc * 985) BP + niitTax
  if tax <= 0 then [] else
  [charge .cit "Minnesota pass-through entity tax" inc id (fun _ => tax) (level := .state)
    (statute := "Minn. Stat. § 289A.08 subd. 7a (Laws 2026 c 128 art 2 s 17): 9.85% (§ 290.06 subd. 2c) on qualifying owners' MN income plus § 290.033 NIIT")]

/-- American Samoa 2000 IRC Tax Rate Schedules (X, Y-1, Y-2, Z) rounded half-up to nearest dollar
(Form 390, Line 40; ASCA Title 11 § 11.0403 adopts the 2000 IRC; AS Treasury 2000 Tax Table & Schedules). -/
private def asRateSchedule2000 (status : String) (ti : Int) : Int :=
  if ti <= 0 then 0 else
  let (b1, b2, b3, b4) : Int × Int × Int × Int :=
    if status == "mfj" || status == "qss" then (43850, 105950, 161450, 288350)
    else if status == "mfs" then (21925, 52975, 80725, 144175)
    else if status == "hoh" then (35150, 90800, 147050, 288350)
    else (26250, 63550, 132600, 288350)
  let t1 := min ti b1 * 150
  let t2 := max 0 (min ti b2 - b1) * 280
  let t3 := max 0 (min ti b3 - b2) * 310
  let t4 := max 0 (min ti b4 - b3) * 360
  let t5 := max 0 (ti - b4) * 396
  (t1 + t2 + t3 + t4 + t5 + 500) / 1000

/-- American Samoa 2000 Tax Table (< $100,000) and Tax Rate Schedules (>= $100,000).
AS Treasury 2000 Tax Table: $5/$10/$25 brackets under $3,000; $50 bracket midpoint from $3,000 to $99,999. -/
private def asTax2000 (status : String) (ti : Int) : Int :=
  if ti <= 0 then 0
  else if ti < 5 then 0
  else if ti < 15 then 2
  else if ti < 25 then 3
  else if ti < 3000 then
    let lo := (ti / 25) * 25
    (15 * (2 * lo + 25) + 100) / 200
  else if ti < 100000 then
    let mid := (ti / 50) * 50 + 25
    asRateSchedule2000 status mid
  else
    asRateSchedule2000 status ti

/-- American Samoa territorial individual income tax (ASCA Title 11 § 11.0403; AS Form 390 & Schedule T8812;
PL 37-2 repealing the 2% wage tax). Guarded to tax year 2026. -/
def asCharges26 (g : CanonGlobal) : List Charge :=
  let h := hr g
  let topW := pos (TaxKernel.K.«wages».int h)
  let topSe := pos (TaxKernel.K.«selfEmploymentIncome».int h) + pos (TaxKernel.K.«selfEmployment».int h)
  let baseGross := if g.household.gross > 0 || !g.incomes.isEmpty then gross g else topW + topSe
  let seInc := isum (g.household.adults.map (·.selfEmployment)) + (if g.household.gross == 0 then topSe else 0)
  let earnedInc :=
    if g.household.gross > 0 then
      isum (g.household.adults.map (fun a => pos a.wages + pos a.selfEmployment))
    else topW + topSe
  -- 2000 IRC § 164(f); AS Form 390 Line 27: deduction for one-half of self-employment tax
  let halfSe :=
    if seInc <= 0 then 0 else
      let netSe := (seInc * 9235 + 5000) / 10000
      let seTax := (min netSe 184500 * 124 + netSe * 29 + 500) / 1000
      (seTax + 1) / 2
  let agi := pos (baseGross - halfSe)
  let nKids := g.household.children.length
  let nAdults := max 1 (if g.household.adults.isEmpty then (if g.household.married then 2 else 1) else g.household.adults.length)
  let defaultStatus :=
    if g.household.married then "mfj"
    else if nKids > 0 then "hoh"
    else "single"
  let status := TaxKernel.K.«filingStatus».str h defaultStatus
  -- AS Form 390 Line 36: Standard Deduction (Single $4,400, HoH $6,450, MFJ/QSS $7,350, MFS $3,675)
  let stdDed : Int :=
    if status == "mfj" || status == "qss" then 7350
    else if status == "mfs" then 3675
    else if status == "hoh" then 6450
    else 4400
  -- AS Form 390 Line 38: Personal exemptions $2,800 per exemption, 2000 IRC § 151(d)(3) phaseout
  let nExempt : Int := (nAdults + nKids : Nat)
  let rawExempt := nExempt * 2800
  let exThresh : Int :=
    if status == "mfj" || status == "qss" then 193400
    else if status == "mfs" then 96700
    else if status == "hoh" then 161200
    else 128950
  let exStep : Int := if status == "mfs" then 1250 else 2500
  let exempt :=
    if agi <= exThresh then rawExempt
    else
      let steps := (agi - exThresh + exStep - 1) / exStep
      let redPct := min 100 (2 * steps)
      (rawExempt * (100 - redPct) + 50) / 100
  let ti := pos (agi - stdDed - exempt)
  let regTax := asTax2000 status ti
  -- AS Form 390 Lines 43-45: American Samoa Minimum Tax = 4% of AGI (Line 34)
  let minTax := (agi * 4 + 50) / 100
  let preCreditTax := max regTax minTax
  -- AS Schedule T8812: NCTC ($2,200/child < 17), ODC ($500/other dep >= 17), phaseout $50 per $1,000 over $400k MFJ / $200k other; ACTC refundable up to $1,700/child (15% of earned income over $2,500)
  let nQual17 : Int := (g.household.children.filter (fun c => c.age < 17)).length
  let nOtherDep : Int := (g.household.children.filter (fun c => c.age >= 17)).length
  let ctcThresh : Int := if status == "mfj" || status == "qss" then 400000 else 200000
  let phaseRed : Int := if agi <= ctcThresh then 0 else ((agi - ctcThresh + 999) / 1000) * 50
  let rawCredits := nQual17 * 2200 + nOtherDep * 500
  let availCredits := pos (rawCredits - phaseRed)
  let nonrefCredit := min preCreditTax availCredits
  let afterNonref := preCreditTax - nonrefCredit
  let remNctc := min (nQual17 * 2200) (pos (availCredits - nonrefCredit))
  let actcEarned := (pos (earnedInc - 2500) * 15 + 50) / 100
  let actc := if nQual17 > 0 then min remNctc (min (nQual17 * 1700) actcEarned) else 0
  let netTax := afterNonref - actc
  [flatCharge .pit "American Samoa Territorial income tax" netTax (level := .state)
    (statute := "ASCA Title 11 § 11.0403; AS Form 390 (2025) & Schedule T8812; 2000 IRC rates (15%-39.6%), std ded $4,400/$6,450/$7,350/$3,675, exemption $2,800, 4% AGI minimum tax, NCTC $2,200/ODC $500/ACTC $1,700; 2% wage tax repealed PL 37-2")]

/-- Utah individual income tax (Utah Code §§ 59-10-104, 59-10-104.1, 59-10-114, 59-10-116,
    59-10-1018, 59-10-1019, 59-10-1042, 59-10-1043, 59-10-1045) and entity PTET (§ 59-10-1403.2). -/
def utCharges (g : CanonGlobal) : List Charge :=
  let y := g.year
  if y != 2025 && y != 2026 then [] else
  let h := hr g
  let f := (UsGlobal.StatePitB3.fed? g g.raw).getD
    { agi := 0, eitc := 0, regular := 0, itemized := 0, std := 0 }
  let fNoSs := (UsGlobal.StatePitB3.fed? g (UsGlobal.StatePitB2.zeroKeys ["socialSecurity"] g.raw)).getD f
  let fedTaxableSs := pos (f.agi - fNoSs.agi)
  let adWages := isum (g.household.adults.map (fun a => pos a.wages))
  let topWages := if adWages == 0 then pos (TaxKernel.K.«wages».int h) else 0
  let nAdults := max 1 g.household.adults.length
  let milPen := isum ((List.range nAdults).map (fun i =>
    pos (UsGlobal.StatePitB3.adultKey h i "militaryPension") +
    pos (UsGlobal.StatePitB3.adultKey h i "militaryRetirement")))
  let adPension := isum (g.household.adults.map (fun a => pos a.pension))
  let fagi := f.agi + topWages + (if adPension == 0 then milPen else 0)
  -- Filing status
  let fsRaw := (TaxKernel.K.«filingStatus».str h).toLower
  let fs :=
    if fsRaw == "mfs" || fsRaw == "married_separate" || fsRaw == "marriedfilingseparately" then "mfs"
    else if fsRaw == "hoh" || fsRaw == "head_of_household" || fsRaw == "headofhousehold" then "hoh"
    else if fsRaw == "mfj" || fsRaw == "qss" || fsRaw == "joint" || fsRaw == "married_joint" || fsRaw == "marriedfilingjointly" then "mfj"
    else if fsRaw == "single" then "single"
    else if g.household.married then "mfj"
    else if g.household.adults.length == 1 && g.household.children.any (·.age < 19) then "hoh"
    else "single"
  -- Dependents (Utah Code § 59-10-1018(1)(g), (2)(b))
  let nDeps := max (g.household.children.length : Int)
    (pos (TaxKernel.K.«dependents».int h) + pos (TaxKernel.K.«qualifyingDependents».int h))
  let birthYearDeps := pos (TaxKernel.K.«birthYearDependents».int h)
  -- PTET owner credit (Utah Code § 59-10-1045, TC-40A Part 4 Code AP) & addback (§ 59-10-114(1)(i))
  let ptetCreditIn := pos (TaxKernel.K.«ptetCredit».int h) + pos (TaxKernel.K.«utPtetCredit».int h)
  let hasExplicitPtetAdd := TaxKernel.K.«utPtetAddback».has h || TaxKernel.K.«ptetAddback».has h
  let ptetAddback :=
    if hasExplicitPtetAdd then pos (TaxKernel.K.«utPtetAddback».int h) + pos (TaxKernel.K.«ptetAddback».int h)
    else ptetCreditIn
  -- Additions (Utah Code § 59-10-114(1))
  let addLump := pos (TaxKernel.K.«lumpSumDistribution».int h)
  let add529 := pos (TaxKernel.K.«nonqualified529Withdrawal».int h)
  let addMuni := pos (TaxKernel.K.«otherStateMuniInterest».int h) +
    pos (TaxKernel.K.«municipalBondInterestOutOfState».int h) +
    pos (TaxKernel.K.«nonUtahMuniInterest».int h)
  let additions := addLump + add529 + addMuni + ptetAddback
  -- Subtractions (Utah Code § 59-10-114(2))
  let rawUsGov := pos (TaxKernel.K.«usGovInterest».int h) +
    pos (TaxKernel.K.«usBondInterest».int h) +
    pos (TaxKernel.K.«usTreasuryInterest».int h)
  let usGovSub :=
    if g.household.interest > 0 then min rawUsGov g.household.interest
    else min rawUsGov (pos fagi)
  let subRefund := pos (TaxKernel.K.«stateTaxRefund».int h)
  let subRr := pos (TaxKernel.K.«railroadRetirement».int h)
  let subMilSpouse := pos (TaxKernel.K.«utMilitarySpouseIncome».int h)
  let subTribal := pos (TaxKernel.K.«utTribalIncome».int h)
  let subtractions := usGovSub + subRefund + subRr + subMilSpouse + subTribal
  let utTaxable := pos (fagi + additions - subtractions)
  -- Modified Adjusted Gross Income (Utah Code §§ 59-10-104.1(1)(c), 59-10-1019(1)(b), 59-10-1042(1)(c))
  let taxExemptInt := pos (TaxKernel.K.«taxExemptInterest».int h) + pos (TaxKernel.K.«muniInterest».int h)
  let utMagi := pos (fagi + taxExemptInt + additions)
  -- Flat rate (Utah Code § 59-10-104(2)(b): 4.5% for 2025, 4.45% for 2026 Ch. 250)
  let rateBp : Int := if y == 2026 then 445 else 450
  -- Low-income exemption (Utah Code § 59-10-104.1(2): basic federal std deduction excl. age/blind add-on)
  let lowIncLimit : Int :=
    if y == 2026 then
      if fs == "mfj" then 32200 else if fs == "hoh" then 24150 else 16100
    else
      if fs == "mfj" then 31500 else if fs == "hoh" then 23625 else 15750
  -- Refundable Adoption Expense Credit (Utah Code § 59-10-1114, eff. 5/3/2023, TC-40A Code ME; 2026)
  -- Conditions: domestic adoption of qualifying child; not MFS; FAGI < $55,000 (MFJ) or < $27,500 (single/HOH); up to $3,500.
  let utAdoptExp := pos (TaxKernel.K.«utAdoptionExpenses».int h) + pos (TaxKernel.K.«adoptionExpenses».int h)
  let refAdoptCr : Int :=
    if y == 2026 && utAdoptExp > 0 && fs != "mfs" &&
      ((fs == "mfj" && fagi < 55000) || (fs != "mfj" && fagi < 27500)) then
      min 3500 utAdoptExp
    else 0
  -- Elective Pass-Through Entity Tax on household input (Utah Code § 59-10-1403.2(2), eff. 1/1/2026; rate 4.45%)
  let hhPtetInc := pos (TaxKernel.K.«passThroughIncome».int h)
  let hhPtetCharges : List Charge :=
    if y == 2026 && (TaxKernel.K.«ptetElection».bool h || TaxKernel.K.«utPtetElected».bool h) && hhPtetInc > 0 then
      [flatCharge .cit "Utah pass-through entity tax" (divR .halfUp (hhPtetInc * rateBp) 10000) (level := .state)
        (statute := s!"Utah Code § 59-10-1403.2(2) ({y}): elective PTET at {rateBp}bp on {hhPtetInc}")]
    else []
  let pitCharges : List Charge :=
    if utMagi <= lowIncLimit then
      [charge .pit "Utah income tax" utTaxable (fun _ => utTaxable) (fun _ => 0)
        (credit := refAdoptCr) (refundable := refAdoptCr > 0) (level := .state)
        (statute := s!"Utah Code §§ 59-10-104.1(2), 59-10-1114 ({y}): low-income exemption (MAGI {utMagi} ≤ {lowIncLimit}), refAdoptCr {refAdoptCr}")]
    else
      let grossTax := divR .halfUp (utTaxable * rateBp) 10000
      -- Taxpayer Tax Credit (Utah Code § 59-10-1018, Ch. 299 eff. 1/1/2026)
      let rawItemized := if TaxKernel.K.«itemizedDeductions».has h then pos (TaxKernel.K.«itemizedDeductions».int h) else f.itemized
      let stateIncTaxDed := pos (TaxKernel.K.«stateIncomeTax».int h) +
        pos (TaxKernel.K.«stateIncomeTaxDeducted».int h) +
        pos (TaxKernel.K.«saltIncomeTax».int h)
      let qbiDed := pos (TaxKernel.K.«qbiDeduction».int h)
      let fedStdBase := if f.std > 0 then f.std else lowIncLimit
      let utDedBase :=
        if rawItemized > fedStdBase then pos (rawItemized - stateIncTaxDed - qbiDed)
        else fedStdBase
      -- CPI-indexed per-dependent exemption (§ 59-10-1018(1)(g), (6)): 2025 $2,111; 2026 $2,167
      let perDepEx : Int := if y == 2026 then 2167 else 2111
      let ttcInit := divR .halfUp ((utDedBase + perDepEx * (nDeps + birthYearDeps)) * 600) 10000
      -- CPI-indexed phaseout threshold (§ 59-10-1018(4)-(5))
      let ttcThresh : Int :=
        if y == 2026 then
          if fs == "mfj" then 37392 else if fs == "hoh" then 28045 else 18696
        else
          if fs == "mfj" then 36426 else if fs == "hoh" then 27320 else 18213
      let ttc := pos (ttcInit - divR .halfUp (pos (utTaxable - ttcThresh) * 130) 10000)
      -- Retirement Tax Credit (Utah Code § 59-10-1019: $450 per claimant born ≤ 1952)
      let filers := if fs == "mfj" then g.household.adults.take 2 else g.household.adults.take 1
      let retMinAge : Int := if y == 2026 then 74 else 73
      let retCount : Int :=
        ((List.range filers.length).filter (fun i =>
          let byr := UsGlobal.StatePitB3.adultKey h i "birthYear"
          let ageI :=
            if i == 0 && TaxKernel.K.«age».has h then TaxKernel.K.«age».int h
            else (filers.getD i { age := 0 }).age
          if byr > 0 then byr <= 1952 else ageI >= retMinAge)).length
      let retThresh : Int :=
        if fs == "mfs" then 16000 else if fs == "single" then 25000 else 32000
      let retCr :=
        if retCount == 0 then 0
        else pos (450 * retCount - divR .halfUp (pos (utMagi - retThresh) * 250) 10000)
      -- Social Security Benefits Tax Credit (Utah Code § 59-10-1042)
      let ssThresh : Int :=
        if y == 2026 then
          if fs == "mfs" then 45000 else if fs == "single" then 54000 else 90000
        else
          if fs == "mfs" then 37500 else if fs == "single" then 45000 else 75000
      let ssCr :=
        if fedTaxableSs <= 0 then 0
        else pos (divR .halfUp (fedTaxableSs * rateBp) 10000 - divR .halfUp (pos (utMagi - ssThresh) * 250) 10000)
      -- Military Retirement Tax Credit (Utah Code § 59-10-1043, TC-40A Code AJ)
      let milCr := if milPen <= 0 then 0 else divR .halfUp (milPen * rateBp) 10000
      -- Mutual exclusion (§ 59-10-1019(3)(b)): cannot claim § 59-10-1019 if claiming § 59-10-1042 or § 59-10-1043
      let retireOrSsMil := max retCr (ssCr + milCr)
      -- 2026 Apportionable Nonrefundable Credits (Utah Code Title 59, Ch. 10, Part 10; TC-40A Part 3)
      -- Code AT: Nonrefundable Child Tax Credit (§ 59-10-1047, eff. 1/1/2026, Ch. 360 2026 GS):
      -- $1,000 per qualifying child under age 6, reduced by $0.10/$1 MAGI over $30,500 MFS / $49,000 SGL-HOH / $61,000 MFJ.
      let nChildU6FromList : Int := (g.household.children.filter (fun c => c.age < 6)).length
      let nChildU6FromKey : Int :=
        if nChildU6FromList == 0 && TaxKernel.K.«childAge».has h && TaxKernel.K.«childAge».int h >= 0 && TaxKernel.K.«childAge».int h < 6 then 1 else 0
      let nChildU6 : Int := max (max nChildU6FromList nChildU6FromKey) (pos (TaxKernel.K.«utQualifyingChildrenUnder6».int h))
      let ctcThresh : Int := if fs == "mfs" then 30500 else if fs == "mfj" then 61000 else 49000
      let utCtcCr : Int :=
        if y == 2026 && nChildU6 > 0 then
          pos (1000 * nChildU6 - divR .halfUp (pos (utMagi - ctcThresh) * 10) 100)
        else 0
      -- Code AM: Nonrefundable Earned Income Tax Credit (§ 59-10-1044, eff. 5/3/2023):
      -- Lesser of 20% of federal EITC (IRC § 32) and total Utah W-2 wages.
      let utW2 := adWages + topWages
      let invInc := pos g.household.interest + pos g.household.dividends + pos g.household.capitalGains
      let fedEitcEff : Int :=
        if f.eitc > 0 then f.eitc
        else if y == 2026 && adWages == 0 && topWages > 0 && fs != "mfs" && invInc <= 11950 then
          moEic26 nDeps.toNat (fs == "mfj") utW2 fagi
        else 0
      let utEitcCr : Int :=
        if y == 2026 && utW2 > 0 && fedEitcEff > 0 then
          min (divR .halfUp (fedEitcEff * 20) 100) utW2
        else 0
      -- Code 20: my529 Higher Education Savings Credit (§ 59-10-1017, § 53H-10-205(1)(e)-(f)):
      -- Qualified investment (up to Form TC-675H per-beneficiary CPI-indexed limit) * § 59-10-104(2) rate (4.45% in 2026).
      let my529In := pos (TaxKernel.K.«my529Contribution».int h) + pos (TaxKernel.K.«ut529Contribution».int h)
      let my529Cr : Int := if y == 2026 && my529In > 0 then divR .halfUp (my529In * rateBp) 10000 else 0
      -- Code AS: Nonrefundable Adoption Expense Credit (§ 59-10-1046, eff. 5/3/2023):
      -- Not MFS; FAGI >= $55,000 and < $110,000 (MFJ) or >= $27,500 and < $55,000 (single/HOH); up to $3,500.
      let nonrefAdoptCr : Int :=
        if y == 2026 && utAdoptExp > 0 && fs != "mfs" &&
          ((fs == "mfj" && fagi >= 55000 && fagi < 110000) || (fs != "mfj" && fagi >= 27500 && fagi < 55000)) then
          min 3500 utAdoptExp
        else 0
      -- Code 04: Utah Small Business Capital Gain Transactions Credit (§ 59-10-1022):
      -- 4.45% of qualifying capital gain reinvested >=70% in Utah small business stock within 12 months.
      let capGainIn := pos (TaxKernel.K.«utSmallBizCapitalGain».int h) + pos (TaxKernel.K.«utCapitalGainCreditBase».int h)
      let capGainCr : Int := if y == 2026 && capGainIn > 0 then divR .halfUp (capGainIn * rateBp) 10000 else 0
      -- Code 23: Health Benefit Plan Credit (§ 59-10-1023):
      -- 4.45% of premiums paid, capped at $300 (single), $600 (MFJ), or $900 (with dependents).
      let hbpIn := pos (TaxKernel.K.«utHealthBenefitPremiums».int h) + pos (TaxKernel.K.«healthBenefitPlanPremiums».int h)
      let hbpCap : Int := if nDeps > 0 then 900 else if fs == "mfj" then 600 else 300
      let hbpCr : Int := if y == 2026 && hbpIn > 0 then min hbpCap (divR .halfUp (hbpIn * rateBp) 10000) else 0
      -- Code 26: Gold and Silver Coin / Legal Tender Sale Credit (§ 59-10-1028, eff. 5/6/2026 Ch. 324):
      -- 4.45% of qualifying short/long-term capital gain from sale of legal tender.
      let coinIn := pos (TaxKernel.K.«utLegalTenderGain».int h) + pos (TaxKernel.K.«utGoldSilverCoinGain».int h)
      let coinCr : Int := if y == 2026 && coinIn > 0 then divR .halfUp (coinIn * rateBp) 10000 else 0
      -- Codes AW & AX: Employer Child Care Credits (§ 59-10-1048, eff. 1/1/2026):
      -- AW: 20% of child care facility expenditure; AX: 30% (small business) or 10% (other) of third-party child care cost.
      let ccFacCr : Int := if y == 2026 then divR .halfUp (pos (TaxKernel.K.«utChildcareFacilityExp».int h) * 20) 100 else 0
      let ccEmpRate : Int := if TaxKernel.K.«utSmallBusiness».bool h then 30 else 10
      let ccEmpCr : Int := if y == 2026 then divR .halfUp (pos (TaxKernel.K.«utEmployerChildcareExp».int h) * ccEmpRate) 100 else 0
      let appCr26 := utCtcCr + utEitcCr + my529Cr + nonrefAdoptCr + capGainCr + hbpCr + coinCr + ccFacCr + ccEmpCr
      -- Apportionable nonrefundable credits capped at grossTax (§ 59-10-1002.2, § 59-10-1018(3), etc.)
      let appCr := min grossTax (ttc + retireOrSsMil + appCr26)
      -- Part-year & nonresident apportionment (Utah Code § 59-10-116, TC-40B Line 25)
      let resStr := (TaxKernel.K.«residency».str h).toLower
      let isPartOrNon := resStr == "part_year" || resStr == "partyear" || resStr == "nonresident" ||
        UsGlobal.StatePitB.partYearAny h || UsGlobal.StatePitB.nonresidentAny h
      let ratioBp : Int :=
        if !isPartOrNon then 10000
        else if TaxKernel.K.«utApportionmentRatioBp».has h then min 10000 (pos (TaxKernel.K.«utApportionmentRatioBp».int h))
        else if (TaxKernel.K.«utSourceIncome».has h || TaxKernel.K.«utahSourceIncome».has h) && utTaxable > 0 then
          let utSrc := pos (TaxKernel.K.«utSourceIncome».int h) + pos (TaxKernel.K.«utahSourceIncome».int h)
          min 10000 (divR .halfUp (utSrc * 10000) utTaxable)
        else if TaxKernel.K.«utMonths».has h then
          min 10000 (divR .halfUp (min 12 (pos (TaxKernel.K.«utMonths».int h)) * 10000) 12)
        else 10000
      let taxAfterApp :=
        if ratioBp == 10000 then pos (grossTax - appCr)
        else divR .halfUp (pos (grossTax - appCr) * ratioBp) 10000
      -- 2026 Nonapportionable Nonrefundable Credits (TC-40A Part 4)
      -- Code 01: At-Home Parent Credit (§ 59-10-1005, eff. 5/6/2026 Ch. 155): $100/qualifying child <=12mo, FAGI <= $50,000, at-home parent income <= $3,000.
      let atHomeKids := pos (TaxKernel.K.«utAtHomeParentChildren».int h)
      let atHomeIncOk := !TaxKernel.K.«atHomeParentIncome».has h || pos (TaxKernel.K.«atHomeParentIncome».int h) <= 3000
      let atHomeCr : Int := if y == 2026 && atHomeKids > 0 && fagi <= 50000 && atHomeIncOk then 100 * atHomeKids else 0
      -- Code 17: Resident Credit for Income Tax Paid to Another State (§ 59-10-1003): residents only, capped at UT tax on out-of-state income.
      let otherTaxIn := pos (TaxKernel.K.«otherStateTax».int h) + pos (TaxKernel.K.«otherStateIncomeTax».int h)
      let otherIncIn := pos (TaxKernel.K.«otherStateIncome».int h)
      let otherStateCr : Int :=
        if y == 2026 && !isPartOrNon && otherTaxIn > 0 then
          if otherIncIn > 0 then min otherTaxIn (divR .halfUp (otherIncIn * rateBp) 10000) else otherTaxIn
        else 0
      -- Code 21: Residential Clean Energy Systems Credit (§ 59-10-1014, eff. 1/1/2025): 25% capped at $2,000 (non-PV systems installed before 1/1/2028; PV = $0 on/after 1/1/2024).
      let cleanEnergyIn := pos (TaxKernel.K.«utCleanEnergyCost».int h)
      let cleanEnergyCr : Int :=
        if y == 2026 && cleanEnergyIn > 0 && !TaxKernel.K.«utCleanEnergyPhotovoltaic».bool h then
          min 2000 (divR .halfUp (cleanEnergyIn * 25) 100)
        else 0
      -- Code 63: ABLE Account Contribution Credit (§ 59-10-1035): 4.45% of qualified ABLE contributions.
      let ableCr : Int :=
        if y == 2026 then divR .halfUp ((pos (TaxKernel.K.«utAbleContribution».int h) + pos (TaxKernel.K.«ableContribution».int h)) * rateBp) 10000 else 0
      -- Code AA: Military Survivor Benefits Credit (§ 59-10-1036): 4.45% of survivor benefit plan payments.
      let milSurvCr : Int :=
        if y == 2026 then divR .halfUp ((pos (TaxKernel.K.«utMilitarySurvivorBenefits».int h) + pos (TaxKernel.K.«militarySurvivorBenefits».int h)) * rateBp) 10000 else 0
      -- Code AG: Carson Smith Opportunity Scholarship Program Credit (§ 59-10-1041, eff. 1/1/2026 Ch. 217): 100% of qualified donation.
      let scholarCr : Int :=
        if y == 2026 then pos (TaxKernel.K.«utScholarshipDonation».int h) + pos (TaxKernel.K.«carsonSmithDonation».int h) else 0
      -- Total nonapportionable nonrefundable credits (including PTET Code AP § 59-10-1045)
      let nonAppCr := min taxAfterApp (ptetCreditIn + atHomeCr + otherStateCr + cleanEnergyCr + ableCr + milSurvCr + scholarCr)
      let chargeGross := if ratioBp == 10000 then grossTax else taxAfterApp
      let chargeCredit := (if ratioBp == 10000 then appCr + nonAppCr else nonAppCr) + refAdoptCr
      [charge .pit "Utah income tax" utTaxable (fun _ => utTaxable) (fun _ => chargeGross)
        (credit := chargeCredit) (refundable := refAdoptCr > 0) (level := .state)
        (statute := s!"Utah Code §§ 59-10-104(2)(b), 59-10-114, 59-10-116, 59-10-1003, 59-10-1005, 59-10-1014, 59-10-1017, 59-10-1018, 59-10-1019, 59-10-1022, 59-10-1023, 59-10-1028, 59-10-1035, 59-10-1036, 59-10-1041, 59-10-1042, 59-10-1043, 59-10-1044, 59-10-1045, 59-10-1046, 59-10-1047, 59-10-1048, 59-10-1114 ({y}): rate {rateBp}bp, taxable {utTaxable}, ttc {ttc}, appCr26 {appCr26}, nonAppCr {nonAppCr}, refAdoptCr {refAdoptCr}")]
  pitCharges ++ hhPtetCharges

/-- Utah Pass-Through Entity Tax (Utah Code § 59-10-1403.2(2)): voluntary entity-level tax on
Utah-source distributive income at the individual income tax rate under § 59-10-104(2)(b)
(4.5% for 2025; 4.45% for 2026 Ch. 250). -/
def utPtetCompanyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || (g.year != 2025 && g.year != 2026) then [] else
  let c := co g
  let rateBp : Int := if g.year == 2026 then 445 else 450
  if TaxKernel.K.«utPtet».has c then
    let j := c.getObjValD TaxKernel.K.«utPtet».name
    let elected := !TaxKernel.K.«elected».has j || TaxKernel.K.«elected».bool j
    let ti := if TaxKernel.K.«voluntaryTaxableIncome».has j then pos (TaxKernel.K.«voluntaryTaxableIncome».int j)
      else if TaxKernel.K.«passThroughIncome».has j then pos (TaxKernel.K.«passThroughIncome».int j)
      else pos (TaxKernel.K.«taxableIncome».int j)
    if !elected || ti == 0 then [] else
    [flatCharge .cit "Utah pass-through entity tax" (divR .halfUp (ti * rateBp) 10000) (level := .state)
      (statute := s!"Utah Code § 59-10-1403.2(2) ({g.year}): elective PTET at {rateBp}bp on {ti}")]
  else if TaxKernel.K.«usState».str c == "UT" then
    let elected := TaxKernel.K.«ptetElection».bool c || TaxKernel.K.«utPtetElected».bool c
    let ti := if TaxKernel.K.«voluntaryTaxableIncome».has c then pos (TaxKernel.K.«voluntaryTaxableIncome».int c)
      else if TaxKernel.K.«passThroughIncome».has c then pos (TaxKernel.K.«passThroughIncome».int c)
      else pos (TaxKernel.K.«taxableIncome».int c)
    if !elected || ti == 0 then [] else
    [flatCharge .cit "Utah pass-through entity tax" (divR .halfUp (ti * rateBp) 10000) (level := .state)
      (statute := s!"Utah Code § 59-10-1403.2(2) ({g.year}): elective PTET at {rateBp}bp on {ti}")]
  else []

structure WiEval26 where
  wiAgi : Int
  stdAmt : Int
  exemp : Int
  taxable : Int
  gross : Int
  nonrefCr : Int
  refCr : Int
  totalCr : Int
  netTax : Int
  usedLine16 : Bool

def wiCharges26 (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := hr g
  let ptetFlag := TaxKernel.K.«ptetElection».bool h false || TaxKernel.K.«wiPtet».bool h false
  let pInc := pos (TaxKernel.K.«partnershipIncome».int h)
  let sInc := pos (TaxKernel.K.«sCorpIncome».int h)
  let ptetCharges : List Charge :=
    (if ptetFlag && pInc > 0 then
      let pTax := divR .halfUp (pInc * 790) BP
      [charge .pit "Wisconsin partnership pass-through entity tax (PTET)" pInc id (fun _ => pTax) (level := .state)
        (statute := "Wis. Stat. § 71.21(6)(a) (tax year 2026): electing partnership entity-level tax at 7.9% of Wisconsin-reportable net income")]
    else [])
    ++ (if ptetFlag && sInc > 0 then
      let sTax := divR .halfUp (sInc * 790) BP
      [charge .pit "Wisconsin S-corporation pass-through entity tax (PTET)" sInc id (fun _ => sTax) (level := .state)
        (statute := "Wis. Stat. § 71.365(4m)(a) (tax year 2026): electing tax-option (S) corporation entity-level tax at 7.9% of Wisconsin-reportable net income")]
    else [])
  let p := UsGlobal.StateParams26.pWI
  if g.household.adults.isEmpty then ptetCharges else
  match UsGlobal.StateEngine26.fed26? g g.raw with
  | none => ptetCharges
  | some f =>
    let married := g.household.married
    let adults := g.household.adults
    let kids := g.household.children
    let fsRaw := (TaxKernel.K.«filingStatus».str h).toLower
    let filing : UsGlobal.StateEngine26.StFiling :=
      if fsRaw == "mfs" || fsRaw == "separate" || fsRaw == "marriedfilingseparately" || fsRaw == "married_filing_separately" then UsGlobal.StateEngine26.StFiling.mfs
      else if fsRaw == "hoh" || fsRaw == "headofhousehold" || fsRaw == "head_of_household" then UsGlobal.StateEngine26.StFiling.hoh
      else if fsRaw == "mfj" || fsRaw == "joint" || fsRaw == "marriedfilingjointly" || fsRaw == "married_filing_jointly" then UsGlobal.StateEngine26.StFiling.mfj
      else if fsRaw == "single" then UsGlobal.StateEngine26.StFiling.single
      else if married then UsGlobal.StateEngine26.StFiling.mfj
      else if adults.length == 1 && kids.any (fun c => c.age < 19) then UsGlobal.StateEngine26.StFiling.hoh
      else UsGlobal.StateEngine26.StFiling.single
    let filers := if filing == UsGlobal.StateEngine26.StFiling.mfj then adults.take 2 else adults.take 1
    let ssEx :=
      if (arr (h.getObjValD TaxKernel.K.«adults».name)).any (fun a => TaxKernel.K.«socialSecurity».int a > 0) then
        match UsGlobal.StateEngine26.fed26? g (UsGlobal.StatePitB2.zeroKeys ["socialSecurity"] g.raw) with
        | some f0 => pos (f.agi - f0.agi)
        | none => 0
      else 0
    let usOblig := pos (TaxKernel.K.«usGovInterest».int h) + pos (TaxKernel.K.«usTreasuryInterest».int h)
    let cg := pos g.household.capitalGains
    let farmCgRaw := pos (TaxKernel.K.«farmCapitalGains».int h) + pos (TaxKernel.K.«farmAssetCapitalGains».int h)
    let farmPortion := min cg farmCgRaw
    let cgEx := divR .halfUp ((cg - farmPortion) * 3000 + farmPortion * 6000) BP
    let both67 := filing == UsGlobal.StateEngine26.StFiling.mfj && filers.length >= 2 && filers.all (fun a => a.age >= 67)
    let pen16 :=
      if both67 then min 48000 (isum (filers.map (fun a => pos a.pension)))
      else isum (filers.map (fun a => if a.age >= 67 then min 24000 (pos a.pension) else 0))
    let pen17Lim := if filing == UsGlobal.StateEngine26.StFiling.mfj || filing == UsGlobal.StateEngine26.StFiling.mfs then 30000 else 15000
    let pen17 :=
      if f.agi < pen17Lim then
        isum (filers.map (fun a => if a.age >= 65 then min 5000 (pos a.pension) else 0))
      else 0
    let propTax := pos (TaxKernel.K.«propertyTaxPaid».int h) + pos (TaxKernel.K.«propertyTaxesPaid».int h) + pos (TaxKernel.K.«propertyTax».int h)
    let rentPaid := pos (TaxKernel.K.«rentPaid».int h)
    let rentEquiv := divR .halfUp (rentPaid * (if TaxKernel.K.«heatIncluded».bool h false then 20 else 25)) 100
    let propRentTotal := propTax + rentEquiv
    let wiItemAmt :=
      if TaxKernel.K.«wiItemizedDeductions».has h then pos (TaxKernel.K.«wiItemizedDeductions».int h)
      else if TaxKernel.K.«itemizedDeductions».has h then pos (TaxKernel.K.«itemizedDeductions».int h)
      else pos (TaxKernel.K.«mortgageInterest».int h) + pos (TaxKernel.K.«charitableContributions».int h) + pos g.household.charitable
    let earnedTot := isum (filers.map (fun a => pos a.wages + pos a.selfEmployment))
    let evalWi := fun (useLine16 : Bool) =>
      let penEx := if useLine16 then pen16 else pen17
      let wiAgi := pos (f.agi - ssEx - usOblig - cgEx - penEx)
      let stdAmt :=
        match p.stdTable.find? (fun r => wiAgi < r.1) with
        | some r =>
          if filing == UsGlobal.StateEngine26.StFiling.mfj then r.2.2.1
          else if filing == UsGlobal.StateEngine26.StFiling.hoh then r.2.2.2.1
          else if filing == UsGlobal.StateEngine26.StFiling.mfs then r.2.2.2.2
          else r.2.1
        | none => 0
      let exemp := p.exTaxpayer
        + (if filing == UsGlobal.StateEngine26.StFiling.mfj then p.exSpouse else 0)
        + kids.length * p.exDependent
        + (filers.filter (fun a => a.age >= 65)).length * p.exAge65
      let taxable := pos (wiAgi - stdAmt - exemp)
      let gross := divR .halfUp (UsGlobal.StateEngine26.taxBp p filing taxable) BP
      let nonrefCr : Int :=
        if useLine16 then 0 else
        let itemCr : Int := if wiItemAmt > stdAmt then divR .halfUp ((wiItemAmt - stdAmt) * 5) 100 else 0
        let sptCap : Int := if filing == UsGlobal.StateEngine26.StFiling.mfs || (married && filing == UsGlobal.StateEngine26.StFiling.hoh) then 150 else 300
        let sptCr : Int := min sptCap (divR .halfUp (min (2500 : Int) propRentTotal * 12) 100)
        let mccCr : Int :=
          if filing == UsGlobal.StateEngine26.StFiling.mfj && filers.length >= 2 then
            let e0 := pos (filers[0]!.wages + filers[0]!.selfEmployment)
            let e1 := pos (filers[1]!.wages + filers[1]!.selfEmployment)
            min (480 : Int) (divR .halfUp (min (16000 : Int) (min e0 e1) * 3) 100)
          else 0
        min gross (itemCr + sptCr + mccCr)
      let refCr : Int :=
        if useLine16 then 0 else
        let wiEitc : Int :=
          if filing != UsGlobal.StateEngine26.StFiling.mfs && kids.length >= 1 && f.eitc > 0 then
            let pct := if kids.length == 1 then 4 else if kids.length == 2 then 11 else 34
            divR .halfUp (f.eitc * pct) 100
          else 0
        let hhInc := pos (wiAgi + ssEx - 500 * kids.length)
        let homesteadElig := propRentTotal > 0 && hhInc < 24680
          && filers.any (fun a => a.age >= 18)
          && (filers.any (fun a => a.age >= 62) || TaxKernel.K.«disabled».bool h false || earnedTot > 0)
        let homesteadCr : Int :=
          if !homesteadElig then 0 else
          let propBase : Int := min (1460 : Int) propRentTotal
          let red := if hhInc <= 8060 then 0 else divR .halfUp ((hhInc - 8060) * 8785) 100000
          let diff := pos (propBase - red)
          if diff == 0 then 0 else max (10 : Int) (min (1168 : Int) (divR .halfUp (diff * 80) 100))
        wiEitc + homesteadCr
      let totalCr := nonrefCr + refCr
      ({ wiAgi, stdAmt, exemp, taxable, gross, nonrefCr, refCr, totalCr, netTax := gross - totalCr, usedLine16 := useLine16 } : WiEval26)
    let chosen :=
      if pen16 > 0 then
        let optA := evalWi true
        let optB := evalWi false
        if optA.netTax <= optB.netTax then optA else optB
      else evalWi false
    let pitCharges :=
      match UsGlobal.StateEngine26.partYearSource p g with
      | some src =>
        if chosen.wiAgi ≤ 0 then [] else
        let s := min src chosen.wiAgi
        let tax := divR .halfUp (pos chosen.gross * s) chosen.wiAgi
        [charge .pit "Wisconsin income tax (part-year resident)" s (fun _ => chosen.taxable) (fun _ => tax) (level := .state)
          (statute := s!"Wis. Stat. §§ 71.05, 71.06 (tax year 2026): part-year resident tax prorated {s}/{chosen.wiAgi}")]
      | none =>
        [charge .pit "Wisconsin income tax" chosen.wiAgi (fun _ => chosen.taxable) (fun _ => chosen.gross)
          (credit := chosen.totalCr) (refundable := true) (level := .state)
          (statute := s!"Wis. Stat. §§ 71.05, 71.06, 71.07, 71.51-.55 (tax year 2026): {filing} filing, WI AGI {chosen.wiAgi}, std ded {chosen.stdAmt}, exemp {chosen.exemp}, taxable {chosen.taxable}, gross {chosen.gross}, nonref credits {chosen.nonrefCr}, refundable credits {chosen.refCr}, Line16={chosen.usedLine16}")]
    pitCharges ++ ptetCharges

def wiCompanyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.year != 2026 then [] else
  let c := co g
  if TaxKernel.K.«usState».str c != "WI" then [] else
  let ptet := TaxKernel.K.«ptetElection».bool c false || TaxKernel.K.«wiPtet».bool c false
  if !ptet then [] else
  let et := (TaxKernel.K.«entityType».str c).toLower
  let pInc := pos (TaxKernel.K.«partnershipIncome».int c)
  let sInc := pos (TaxKernel.K.«sCorpIncome».int c)
  let genInc :=
    if TaxKernel.K.«wiNetIncome».has c then pos (TaxKernel.K.«wiNetIncome».int c)
    else if TaxKernel.K.«netIncome».has c then pos (TaxKernel.K.«netIncome».int c)
    else pos (TaxKernel.K.«taxableIncome».int c)
  if pInc > 0 || sInc > 0 then
    (if pInc > 0 then
      let pTax := divR .halfUp (pInc * 790) BP
      [charge .cit "Wisconsin partnership pass-through entity tax (PTET)" pInc id (fun _ => pTax) (level := .state)
        (statute := "Wis. Stat. § 71.21(6)(a) (tax year 2026): electing partnership entity-level tax at 7.9% of Wisconsin-reportable net income")]
    else [])
    ++ (if sInc > 0 then
      let sTax := divR .halfUp (sInc * 790) BP
      [charge .cit "Wisconsin S-corporation pass-through entity tax (PTET)" sInc id (fun _ => sTax) (level := .state)
        (statute := "Wis. Stat. § 71.365(4m)(a) (tax year 2026): electing tax-option (S) corporation entity-level tax at 7.9% of Wisconsin-reportable net income")]
    else [])
  else if genInc > 0 then
    let tax := divR .halfUp (genInc * 790) BP
    if et == "scorp" || et == "s_corp" || et == "s-corp" || et == "tax_option" then
      [charge .cit "Wisconsin S-corporation pass-through entity tax (PTET)" genInc id (fun _ => tax) (level := .state)
        (statute := "Wis. Stat. § 71.365(4m)(a) (tax year 2026): electing tax-option (S) corporation entity-level tax at 7.9% of Wisconsin-reportable net income")]
    else
      [charge .cit "Wisconsin partnership pass-through entity tax (PTET)" genInc id (fun _ => tax) (level := .state)
        (statute := "Wis. Stat. § 71.21(6)(a) (tax year 2026): electing partnership entity-level tax at 7.9% of Wisconsin-reportable net income")]
  else []



/-- D.C. Code § 47-1806.06 (tax year 2026; OTR Notice of Oct. 1, 2026 Tax Changes):
    District of Columbia Schedule H Homeowner and Renter Property Tax Credit.
    - Full-year DC resident homeowner (property tax paid) or renter (20% of rent paid), § 47-1806.06(a)(1),(b)(4),(b)(8)(B),(e).
    - Non-senior claimant (AGI <= $67,600 for 2026): 100% of property tax* exceeding 3% ($0-$24,999),
      4% ($25,000-$51,999), or 5% ($52,000-$67,600) of AGI of tax filing unit, § 47-1806.06(a)(2)(D),(b)(13)(C),(j)(1).
    - Eligible senior claimant (age >= 70, AGI <= $92,100 for 2026): 100% of property tax* exceeding 3% of AGI,
      § 47-1806.06(a)(2A),(b)(9),(b)(13)(C).
    - Maximum credit for 2026: $1,475, § 47-1806.06(b)(14)(C); reduced by Title III Rental Housing Act supplements, § 47-1806.06(a)(4).
    - Disallowed if claimed as a dependent unless age >= 65 (§ 47-1806.06(k)) or home is exempt from DC real property tax (§ 47-1806.06(n)).
    - Refundable credit against DC income tax (§ 47-1806.06(g)).
    Delegates unchanged to StateParams26.charges26 "DC" when neither rentPaid nor property tax is provided. -/
def dcCharges26 (g : CanonGlobal) : List Charge :=
  let h := hr g
  let rentPaid := pos (TaxKernel.K.«rentPaid».int h)
  let propTax := pos (TaxKernel.K.«propertyTaxPaid».int h) + pos (TaxKernel.K.«propertyTaxesPaid».int h) + pos (TaxKernel.K.«realEstateTax».int h)
  let isNonres := TaxKernel.K.«residency».str h == "nonresident" || TaxKernel.K.«nonresident».bool h false || !(TaxKernel.K.«resident».bool h true)
  let isPartYear := TaxKernel.K.«residency».str h == "partYear" || TaxKernel.K.«residency».str h == "part_year" || TaxKernel.K.«partYear».bool h false
  if g.year != 2026 || (rentPaid == 0 && propTax == 0) || isNonres || isPartYear then
    UsGlobal.StateParams26.charges26 "DC" g
  else
    match UsGlobal.StateEngine26.engineCompute UsGlobal.StateParams26.pDC g with
    | none => UsGlobal.StateParams26.charges26 "DC" g
    | some r =>
      let filers := if g.household.married then g.household.adults.take 2 else g.household.adults.take 1
      let isSenior := filers.any (fun a => a.age >= 70)
      let any65 := filers.any (fun a => a.age >= 65)
      let isDep := TaxKernel.K.«dependent».bool h false || TaxKernel.K.«claimedAsDependent».bool h false
      let exemptHome := TaxKernel.K.«exemptProperty».bool h false || TaxKernel.K.«publicHousing».bool h false || TaxKernel.K.«taxExemptHome».bool h false
      let unitAgi := pos r.fedAgi
      let limit := if isSenior then 92100 else 67600
      let eligible := !exemptHome && (!isDep || any65) && unitAgi <= limit
      let pct := if isSenior then 3 else if unitAgi <= 24999 then 3 else if unitAgi <= 51999 then 4 else 5
      let agiPct := divR .halfUp (unitAgi * pct) 100
      let taxBase := if propTax > 0 then propTax else divR .halfUp (rentPaid * 20) 100
      let rentalSupp := pos (TaxKernel.K.«rentalSupplements».int h)  -- L051: one concept, read once (alias declared)
      let schedH := if eligible then pos (min 1475 (pos (taxBase - agiPct)) - rentalSupp) else 0
      if schedH == 0 then
        UsGlobal.StateParams26.charges26 "DC" g
      else
        let totCr := r.credit + schedH
        [charge .pit "District of Columbia income tax" r.stAgi (fun _ => r.taxable) (fun _ => r.gross)
          (credit := totCr) (refundable := true) (level := .state)
          (statute := s!"District of Columbia income tax, tax year 2026 (D.C. Code §§ 47-1803.03, 47-1806.02, 47-1806.03, 47-1806.06; OTR Notice of Oct. 1, 2026 Tax Changes): {r.filing} filing, federal AGI {r.fedAgi}, taxable income {r.taxable}, tax before credits {r.gross}, base credits {r.credit}, Schedule H refundable property tax credit {schedH} (AGI {unitAgi}, {pct}% threshold {agiPct}, tax base {taxBase}, max $1,475)")]

/-- Nebraska 2026 individual income tax extensions beyond StateEngine26:
  1. Nonresident active-duty military pay exemption (50 U.S.C. § 4001 SCRA; Neb. Rev. Stat. § 77-2733;
     NE DOR Information Guide 8-364, Rev. 3-2023, p. 4) and nonresident military spouse wage exemption
     via Form 9N (50 U.S.C. § 4001 MSRRA/VBTA; NE Form 9N, Rev. 9-2021; DOR Military Spouses FAQ).
     Resident active-duty military pay remains taxable (Guide 8-364, p. 4).
  2. Military retirement benefit 100% exclusion (Neb. Rev. Stat. § 77-2716(15)/(17); Guide 8-364, p. 1-2).
  3. Volunteer Emergency Responders Incentive Act $250 refundable credit per qualifying certified volunteer
     member with >= 50 points in >= 2 qualifying years and no hourly wage compensation
     (Neb. Rev. Stat. §§ 77-3101 to 77-3106; NE DOR General Information Guide, updated 3/25/2026).
  Delegates directly to StateParams26.charges26 "NE" when no NE extension field is present. -/
def neCharges26 (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := hr g
  let extKeys : List String := [
    "military", "nonresidentMilitary", "militaryPay", "activeDutyMilitaryPay",
    "form9N", "militarySpouseExempt", "militarySpouse", "spouseLeftOrders",
    "militaryRetirement", "militaryPension",
    "nonresident", "residency", "neSourceIncome",
    "volunteerResponder", "neVolunteerResponders", "spouseVolunteerResponder",
    "volunteerQualifyingYears", "volunteerPoints", "volunteerCertified", "volunteerHourlyWage"
  ]
  let hasNeExt := extKeys.any (has h ·)
  if !hasNeExt then UsGlobal.StateParams26.charges26 "NE" g else
  let p := UsGlobal.StateParams26.pNE
  let adults := g.household.adults
  let kids := (g.household.children.filter (·.age < 19)).length
  let fs := (TaxKernel.K.«filingStatus».str h).toLower
  let isMfs := fs == "mfs" || fs == "married_separate" || fs == "marriedseparate"
  let isMfj := !isMfs && (g.household.married || fs == "mfj" || fs == "married_joint" || fs == "marriedjoint")
  let isHoh := !isMfj && !isMfs && (kids > 0 || fs == "hoh" || fs == "head_of_household" || fs == "headofhousehold")
  let filing : UsGlobal.StateEngine26.StFiling := if isMfj then UsGlobal.StateEngine26.StFiling.mfj else if isMfs then UsGlobal.StateEngine26.StFiling.mfs else if isHoh then UsGlobal.StateEngine26.StFiling.hoh else UsGlobal.StateEngine26.StFiling.single
  let filers := if isMfj then adults.take 2 else adults.take 1
  -- Income base: support both standard adults[] and top-level wages/military fields
  let adultWages := adults.foldl (fun s a => s + pos a.wages) 0
  let topWages := pos (TaxKernel.K.«wages».int h) + pos (TaxKernel.K.«spouseWages».int h)
  let wagesTotal := if adultWages > 0 then adultWages else topWages
  let explicitMilPay := pos (TaxKernel.K.«militaryPay».int h) + pos (TaxKernel.K.«activeDutyMilitaryPay».int h)
  let milRet := pos (TaxKernel.K.«militaryRetirement».int h) + pos (TaxKernel.K.«militaryPension».int h)
  let fedOpt := UsGlobal.StateEngine26.fed26? g g.raw
  let fEitc := match fedOpt with | some f => f.eitc | none => 0
  let baseAgi :=
    if g.household.gross > 0 then
      match fedOpt with
      | some f =>
        -- StateEngine26 NE starts at federal AGI minus Social Security + out-of-state muni - US Treasury interest
        let ssTaxed := pos (f.agi - g.household.gross)
        let outMuni := pos (TaxKernel.K.«otherStateMuniInterest».int h) + pos (TaxKernel.K.«municipalBondInterestOutOfState».int h)
        let usBond := pos (TaxKernel.K.«usBondInterest».int h) + pos (TaxKernel.K.«usTreasuryInterest».int h)
        pos (f.agi - ssTaxed + outMuni - usBond)
      | none => g.household.gross
    else
      let otherInc :=
        pos (TaxKernel.K.«interest».int h) + pos (TaxKernel.K.«dividends».int h) +
        pos (TaxKernel.K.«capitalGains».int h) + pos (TaxKernel.K.«businessIncome».int h) +
        pos (TaxKernel.K.«pension».int h) + pos (TaxKernel.K.«rentalIncome».int h)
      let outMuni := pos (TaxKernel.K.«otherStateMuniInterest».int h) + pos (TaxKernel.K.«municipalBondInterestOutOfState».int h)
      let usBond := pos (TaxKernel.K.«usBondInterest».int h) + pos (TaxKernel.K.«usTreasuryInterest».int h)
      pos (wagesTotal + (if wagesTotal == 0 then explicitMilPay else 0) + otherInc + outMuni - usBond)
  -- Ensure militaryRetirement passed as a standalone top-level field (not already in adults pension) is handled cleanly:
  -- If adults[].pension already includes it (or gross > 0 and milRet > 0 with pension >= milRet), subtract milRet from baseAgi;
  -- if milRet was supplied only as a top-level field alongside adults wages (so not in baseAgi), baseAgi already excludes it.
  let adultPen := adults.foldl (fun s a => s + pos a.pension) 0
  let penInBase := if g.household.gross > 0 then adultPen else pos (TaxKernel.K.«pension».int h)
  let milRetExcl := min milRet penInBase
  -- Nonresident & Form 9N military / spouse exemptions (50 U.S.C. § 4001; Neb. Rev. Stat. § 77-2733)
  let explicitRes := TaxKernel.K.«resident».bool h || (TaxKernel.K.«residency».str h).toLower == "resident"
  let isNonres := !explicitRes && (TaxKernel.K.«nonresident».bool h || (TaxKernel.K.«residency».str h).toLower == "nonresident" || TaxKernel.K.«nonresidentMilitary».bool h)
  let isMilActive := isNonres && (TaxKernel.K.«military».bool h || TaxKernel.K.«nonresidentMilitary».bool h || explicitMilPay > 0)
  let milActiveExcl :=
    if !isMilActive then 0
    else if explicitMilPay > 0 then min explicitMilPay baseAgi
    else min wagesTotal baseAgi
  let isForm9n := !explicitRes && !(TaxKernel.K.«spouseLeftOrders».bool h) && (TaxKernel.K.«form9N».bool h || TaxKernel.K.«militarySpouseExempt».bool h || (isNonres && TaxKernel.K.«militarySpouse».bool h))
  let spouseWages := pos (TaxKernel.K.«spouseWages».int h)
  let form9nExcl :=
    if !isForm9n then 0
    else if spouseWages > 0 then min spouseWages (pos (baseAgi - milActiveExcl))
    else min wagesTotal (pos (baseAgi - milActiveExcl))
  let adjAgi := pos (baseAgi - milRetExcl - milActiveExcl - form9nExcl)
  -- Standard / itemized deduction (Neb. Rev. Stat. § 77-2716.01, 2026 indexed amounts in pNE)
  let n65 := (filers.filter (·.age ≥ 65)).length
  let nBl := (filers.filter (fun _ => false)).length
  let extra65 := Int.ofNat n65 * (if isMfj then p.stdExtra65Mfj else p.stdExtra65Single)
  let extraBl := Int.ofNat nBl * (if isMfj then p.stdExtraBlindMfj else p.stdExtraBlindSingle)
  let stdBase := if isMfj then p.stdMfj else if isHoh then p.stdHoh else if isMfs then p.stdMfs else p.stdSingle
  let stdDed := stdBase + extra65 + extraBl
  let itemDed := pos (TaxKernel.K.«itemizedDeductions».int h)
  let ded := if itemDed > stdDed then itemDed else stdDed
  let taxable := pos (adjAgi - ded)
  -- Gross tax via 2026 NE brackets (StateParams26.pNE)
  let grossTaxFull := divR .halfUp (UsGlobal.StateEngine26.taxBp p filing taxable) 10000
  -- Personal exemption credit: $176 each (taxpayer, spouse, dependent; nonrefundable)
  let nEx := (if isMfj then 2 else 1) + Int.ofNat kids
  let exCreditFull := nEx * p.exTaxpayer
  let taxAfterExFull := pos (grossTaxFull - exCreditFull)
  -- Schedule III nonresident allocation when nonresident or Form 9N applies
  let (grossTax, exCreditApplied, taxAfterNonref) :=
    if isNonres || isForm9n then
      let neSrc := if TaxKernel.K.«neSourceIncome».has h then pos (TaxKernel.K.«neSourceIncome».int h) else adjAgi
      if neSrc == 0 || adjAgi == 0 then (0, 0, 0)
      else if neSrc ≥ adjAgi then (grossTaxFull, min grossTaxFull exCreditFull, taxAfterExFull)
      else
        let allocTax := divR .halfUp (taxAfterExFull * neSrc) adjAgi
        (allocTax, 0, allocTax)
    else
      (grossTaxFull, min grossTaxFull exCreditFull, taxAfterExFull)
  -- Refundable credits:
  -- 1. Nebraska EITC: 10% of federal EITC (Neb. Rev. Stat. § 77-2715.07(2)(a))
  let neEitc := if isNonres || isForm9n then 0 else divR .halfUp (fEitc * 1000) 10000
  -- 2. Volunteer Emergency Responders Incentive Act: $250 refundable credit per qualifying certified
  --    volunteer member (Neb. Rev. Stat. §§ 77-3101 to 77-3106; DOR General Information Guide, 3/25/2026)
  let volFlag := TaxKernel.K.«volunteerResponder».bool h || pos (TaxKernel.K.«neVolunteerResponders».int h) > 0 || TaxKernel.K.«spouseVolunteerResponder».bool h
  let hourlyDisq := TaxKernel.K.«volunteerHourlyWage».bool h
  let yearsOk := if TaxKernel.K.«volunteerQualifyingYears».has h then TaxKernel.K.«volunteerQualifyingYears».int h ≥ 2 else true
  let pointsOk := if TaxKernel.K.«volunteerPoints».has h then TaxKernel.K.«volunteerPoints».int h ≥ 50 else true
  let certOk := if TaxKernel.K.«volunteerCertified».has h then TaxKernel.K.«volunteerCertified».bool h else true
  let volCount : Int :=
    if !volFlag || hourlyDisq || !yearsOk || !pointsOk || !certOk then 0
    else if pos (TaxKernel.K.«neVolunteerResponders».int h) > 0 then
      min (pos (TaxKernel.K.«neVolunteerResponders».int h)) (if isMfj then 2 else 1)
    else
      (if TaxKernel.K.«volunteerResponder».bool h then 1 else 0) +
      (if isMfj && TaxKernel.K.«spouseVolunteerResponder».bool h then 1 else 0)
  let volCredit := volCount * 250
  let totalCredit := exCreditApplied + neEitc + volCredit
  [charge .pit "Nebraska income tax" adjAgi (fun _ => taxable) (fun _ => grossTax)
    (credit := totalCredit) (refundable := true) (level := .state)
    (statute := s!"Neb. Rev. Stat. §§ 77-2715, 77-2716(15), 77-2733, 77-3101 to 77-3106; 50 U.S.C. § 4001 (tax year 2026)")]

/-- Massachusetts 2026 individual income tax extensions beyond StateEngine26:
  1. College tuition deduction above 25% of MA AGI (M.G.L. c. 62, § 3(B)(a)(11), residents only)
     and MA 529 college savings / prepaid tuition deduction up to $1,000 ($2,000 MFJ)
     (M.G.L. c. 62, § 3(B)(a)(19)).
  2. Net Part A / Part C capital loss offset against Part A interest and dividends up to $2,000/yr
     (M.G.L. c. 62, § 2(c)(2), (4)).
  3. Resident credit for income taxes paid to another state, US territory, or Canadian province,
     net of any federal credit, capped at MA tax * (other-state MA income / total MA income)
     (M.G.L. c. 62, § 6(a)).
  4. Undergraduate student loan interest deduction (M.G.L. c. 62, § 3(B)(a)(12), full deduction,
     no income phase-out) and charitable contribution deduction (M.G.L. c. 62, § 3(B)(a)(13),
     allowed for TY 2026 since 2025 Part B rate was 5.0%; available to non-itemizers; excludes
     household goods/used clothing; IRC § 170 60% AGI cap; static Jan 1, 2024 IRC conformity
     per TIR 26-4). -/
def maCharges26 (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := hr g
  let extKeys : List String := [
    "maCollegeTuition", "collegeTuition", "tuitionPaid",
    "ma529Contribution", "collegeSavingsContribution", "maCollegeSavings",
    "shortTermCapitalGains", "maCapitalLoss", "capitalLoss", "netCapitalLoss",
    "otherStateTaxPaid", "otherStateIncomeTaxPaid", "foreignIncomeTaxPaid",
    "maStudentLoanInterest", "undergraduateStudentLoanInterest", "studentLoanInterest",
    "maCharitableContributions", "charitableContributions"
  ]
  if !(extKeys.any (has h ·)) then
    UsGlobal.StateParams26.charges26 "MA" g
  else
    match UsGlobal.StateEngine26.engineCompute UsGlobal.StateParams26.pMA g with
    | none => UsGlobal.StateParams26.charges26 "MA" g
    | some r =>
      let p := UsGlobal.StateParams26.pMA
      let isNonres := TaxKernel.K.«residency».str h == "nonresident" || TaxKernel.K.«nonresident».bool h false || !(TaxKernel.K.«resident».bool h true)
      let isPartYear := TaxKernel.K.«residency».str h == "partYear" || TaxKernel.K.«residency».str h == "part_year" || TaxKernel.K.«partYear».bool h false
      let isFullRes := !isNonres && !isPartYear
      -- Statutory MA AGI (M.G.L. c. 62, § 2(d)) is before the § 3(B)(a)(3) FICA deduction (payrollDedMax = $2,000/filer).
      let filers := if g.household.married && r.filing == UsGlobal.StateEngine26.StFiling.mfj then g.household.adults.take 2 else g.household.adults.take 1
      let payDed := isum (filers.map (fun a => min p.payrollDedMax (divR .halfUp (pos a.wages * 765) 10000)))
      let stAgi := pos (r.stAgi + payDed)
      -- 1a. College tuition deduction (M.G.L. c. 62, § 3(B)(a)(11)): residents only; excess over 25% of MA AGI.
      let rawTuition := pos (TaxKernel.K.«maCollegeTuition».int h) + pos (TaxKernel.K.«collegeTuition».int h) + pos (TaxKernel.K.«tuitionPaid».int h)
      let aid := pos (TaxKernel.K.«collegeScholarships».int h) + pos (TaxKernel.K.«scholarships».int h) + pos (TaxKernel.K.«financialAid».int h)
      let netTuition := pos (rawTuition - aid)
      let tuitionDed := if isFullRes && netTuition > 0 then pos (netTuition - divR .halfUp (stAgi * 25) 100) else 0
      -- 1b. MA 529 college savings / prepaid tuition deduction (M.G.L. c. 62, § 3(B)(a)(19)): $1,000 ($2,000 MFJ).
      let contrib529 := pos (TaxKernel.K.«ma529Contribution».int h) + pos (TaxKernel.K.«collegeSavingsContribution».int h) + pos (TaxKernel.K.«maCollegeSavings».int h)
      let cap529 := if r.filing == UsGlobal.StateEngine26.StFiling.mfj then 2000 else 1000
      let ded529 := min cap529 contrib529
      -- 2. Net capital loss offset against Part A interest & dividends (M.G.L. c. 62, § 2(c)(2), (4)): max $2,000/yr.
      let stcgLoss := pos (- (TaxKernel.K.«shortTermCapitalGains».int h))
      let explCapLoss := pos (TaxKernel.K.«maCapitalLoss».int h) + pos (TaxKernel.K.«capitalLoss».int h) + pos (TaxKernel.K.«netCapitalLoss».int h)
      let capLoss := stcgLoss + explCapLoss
      let partAIntDiv := pos g.household.interest + pos g.household.dividends
      let capLossDed := min 2000 (min capLoss partAIntDiv)
      -- 4a. Undergraduate student loan interest deduction (M.G.L. c. 62, § 3(B)(a)(12)): full amount paid.
      let stuLoanDed := pos (TaxKernel.K.«maStudentLoanInterest».int h) + pos (TaxKernel.K.«undergraduateStudentLoanInterest».int h) + pos (TaxKernel.K.«studentLoanInterest».int h)
      -- 4b. Charitable contribution deduction (M.G.L. c. 62, § 3(B)(a)(13)): allowed in 2026 (2025 Part B rate was 5.0%);
      -- non-itemizers eligible; excludes household goods & used clothing; IRC § 170(b)(1)(G) 60% AGI limit.
      let rawChar := pos (TaxKernel.K.«maCharitableContributions».int h) + pos (TaxKernel.K.«charitableContributions».int h)
      let exclChar := pos (TaxKernel.K.«householdGoodsCharitable».int h) + pos (TaxKernel.K.«usedClothingCharitable».int h)
      let charDed := min (pos (rawChar - exclChar)) (divR .halfUp (stAgi * 60) 100)
      let extraDed := tuitionDed + ded529 + capLossDed + stuLoanDed + charDed
      let adjTaxable := pos (r.taxable - extraDed)
      let adjGross := divR .halfUp (UsGlobal.StateEngine26.taxBp p r.filing adjTaxable) 10000
      -- 3. Resident credit for income taxes paid to other states/territories/Canada (M.G.L. c. 62, § 6(a)).
      let rawOtherTax := pos (TaxKernel.K.«otherStateTaxPaid».int h) + pos (TaxKernel.K.«otherStateIncomeTaxPaid».int h) + pos (TaxKernel.K.«foreignIncomeTaxPaid».int h)
      let fedFtc := pos (TaxKernel.K.«federalForeignTaxCredit».int h)
      let netOtherTax := pos (rawOtherTax - fedFtc)
      let otherIncRaw := pos (TaxKernel.K.«otherStateIncome».int h) + pos (TaxKernel.K.«otherStateWages».int h) + pos (TaxKernel.K.«otherStateSourceIncome».int h)
      let otherIncNum := if otherIncRaw > 0 then min otherIncRaw stAgi else stAgi
      let osCap := if stAgi > 0 then divR .down (adjGross * otherIncNum) stAgi else 0
      let osCr := if !isNonres && netOtherTax > 0 then min adjGross (min netOtherTax osCap) else 0
      if extraDed == 0 && osCr == 0 then
        UsGlobal.StateParams26.charges26 "MA" g
      else
        -- All credits in pMA.credits (EITC 40% and CFTC $440/dep) are refundable; osCr is capped at adjGross (nonrefundable).
        let totCr := osCr + r.credit
        [charge .pit "Massachusetts income tax" r.stAgi (fun _ => adjTaxable) (fun _ => adjGross)
          (credit := totCr) (refundable := true) (level := .state)
          (statute := s!"Massachusetts income tax, tax year 2026 (M.G.L. c. 62, §§ 2(c)(2),(4), 3(B)(a)(11),(12),(13),(19), 4, 6(a),(h),(x); TIR 26-4): {r.filing} filing, MA AGI {r.stAgi}, base taxable {r.taxable}, extra deductions {extraDed} (tuition {tuitionDed}, 529 {ded529}, capLoss {capLossDed}, stuLoan {stuLoanDed}, charity {charDed}), taxable {adjTaxable}, gross {adjGross}, other-state credit {osCr}, refundable credits {r.credit}")]

/-- Interstate individual income tax rules for tax year 2026 (uso69, 4 Neon, 2026-12-04):
  1. Cal. Rev. & Tax. Code §§ 17041(b),(i), 17951, 17952, 18002 (FTB Form 540NR / Pub. 1031 / Sched. S):
     nonresident California Method proration, intangible business-situs test (§ 17952), reverse credit
     for AZ/GU/OR/VA residents (§ 18002; IN removed eff. 2017), 4 U.S.C. § 114 retirement/10-yr NQDC ban,
     and 49 U.S.C. §§ 11502, 14503, 40116(f) interstate carrier crew (>50% airline duty threshold).
  2. Va. Code §§ 58.1-302, 58.1-325: 183-day statutory residency, nonresident allocation, DC/KY/MD/PA/WV reciprocity.
  3. Iowa Code §§ 422.5(1)(j), 422.8(1)-(2): nonresident workState sourcing with Illinois wage reciprocity.
  4. N.Y. Tax Law §§ 601(e), 605(b)(1)(B), 631; 20 NYCRR § 132.18(a): statutory residency (>11 mo abode +
     184+ days), nonresident worldwide-rate proration, convenience-of-the-employer rule, 4 U.S.C. § 114(b)(1)(I).
  5. N.J.S.A. § 54A:5-8(a)(3): nonresident sourcing, PA reciprocity, retaliatory convenience rule (DE, NE, NY).
  6. Conn. Gen. Stat. § 12-711(b)(2)(C): nonresident sourcing and reciprocal convenience rule (DE, NE, NY, PA).
  7. 30 Del. C. §§ 1103, 1121-1124: >183-day statutory residency and workState nonresident proration.
  8. Md. Code, Tax-Gen. §§ 10-101(k), 10-210: 183-day statutory residency, nonresident proration, DC/PA/VA/WV reciprocity.
  9. 72 P.S. §§ 7301(k), 7308, 7314: 183-day residency, nonresident 3.07% tax, IN/MD/NJ/OH/VA/WV reciprocity.
  10. 35 ILCS 5/301, 5/302(b), 5/601(b)(3): nonresident allocation and IA/KY/MI/WI wage reciprocity.
Guarded strictly to tax year 2026 so 2022-2025 rows are untouched. -/
def interstatePit26 (g : CanonGlobal) (effSt : String) (caBase x : Int) : List Charge :=
  if g.year != 2026 then [] else
  let h := hr g
  let workSt : String := (TaxKernel.K.«workState».str h).toUpper
  let empSt : String := (TaxKernel.K.«employerState».str h).toUpper
  let formerSt : String := (TaxKernel.K.«formerState».str h).toUpper
  let adultWages : Int := isum (g.household.adults.map (·.wages))
  let hhWages : Int := if adultWages > 0 then adultWages else pos (TaxKernel.K.«wages».int h)
  let worldX : Int := max x hhWages
  -- 49 U.S.C. §§ 11502, 14503, 40116(f): interstate rail/motor carrier crew exempt from nonresident wage tax;
  -- air carrier crew subject to nonresident tax only in a state where >50% of pay/duty is earned.
  let railOrMotor : Bool := TaxKernel.K.«railEmployee».bool h || TaxKernel.K.«motorCarrierEmployee».bool h
  let isAir : Bool := TaxKernel.K.«airlineCrew».bool h
  let nonresWagesOk : Bool := !railOrMotor && !isAir
  -- 4 U.S.C. § 114(b)(1)(I): nonqualified deferred compensation exempt from nonresident state tax when paid
  -- over life/life expectancy or substantially equal periodic payments for >= 10 years.
  let nqdcAmt : Int := pos (TaxKernel.K.«periodicDeferredComp».int h)
  let nqdcYears : Int := TaxKernel.K.«payoutYears».int h
  let nqdcTaxableNr : Bool := nqdcAmt > 0 && !TaxKernel.K.«lifeAnnuity».bool h && nqdcYears > 0 && nqdcYears < 10
  let bonaFide : Bool := TaxKernel.K.«bonaFideEmployerOffice».bool h
  let remDays : Int := pos (TaxKernel.K.«remoteDays».int h)
  -- 1. California nonresident (Cal. R&TC §§ 17041(b),(i), 17951, 17952, 18002; 4 U.S.C. § 114; 49 U.S.C. § 40116(f))
  let caNr : List Charge :=
    if effSt == "CA" then [] else
    let caDuty : Int := pos (TaxKernel.K.«caDutyPct».int h)
    let caAirWages : Int :=
      if isAir && caDuty > 50 then
        if TaxKernel.K.«caSourceWages».has h then pos (TaxKernel.K.«caSourceWages».int h)
        else divR .halfUp (hhWages * caDuty) 100
      else 0
    -- R&TC § 17952: income of nonresidents from intangible personal property (e.g., brokerage interest) is not
    -- CA-source unless the property has acquired a business situs in California (`businessSitusCA = true`).
    let caIntang : Int := if TaxKernel.K.«businessSitusCA».bool h then pos (TaxKernel.K.«caBrokerageInterest».int h) else 0
    -- 4 U.S.C. § 114(a): qualified pensions (`caSourcePension`) are completely exempt; NQDC only if <10 yr non-life.
    let caNqdc : Int := if formerSt == "CA" && nqdcTaxableNr then nqdcAmt else 0
    let caWagePart : Int := if nonresWagesOk then pos (TaxKernel.K.«caSourceWages».int h) else 0
    let caSrc : Int := pos (TaxKernel.K.«caSourceIncome».int h) + caWagePart + caAirWages + caIntang + caNqdc
    if caSrc ≤ 0 then [] else
    let caWorld : Int := max (max caBase worldX) caSrc
    let baseCharges := CaPit.charges g caWorld
    match baseCharges.find? (fun c => c.isId (UsGlobal.ChargeIds.statePit .CA)) with
    | none => []
    | some c =>
      let nrGross : Int := if caWorld ≤ 0 then 0 else divR .down (pos c.gross * min caSrc caWorld) caWorld
      let nrBaseCr : Int := if caWorld ≤ 0 then 0 else divR .down (pos c.credit * min caSrc caWorld) caWorld
      let nrNetBeforeRev : Int := pos (nrGross - nrBaseCr)
      -- R&TC § 18002 & FTB Schedule S Instructions: reverse credit for AZ, GU, OR, VA residents (IN ended 2017).
      let revEligible : Bool := ["AZ", "GU", "OR", "VA"].contains effSt
      let revCr : Int := if revEligible then min nrNetBeforeRev (pos (TaxKernel.K.«homeStateTaxPaid».int h)) else 0
      [charge .pit "California personal income tax (nonresident)" (chargeId := some UsGlobal.ChargeIds.caPitNonresident) caSrc (fun _ => min caSrc (pos c.relieved))
        (fun _ => nrGross) (credit := nrBaseCr + revCr) (level := .state)
        (statute := s!"Cal. R&TC §§ 17041(b),(i), 17951, 17952, 18002; 4 U.S.C. § 114; 49 U.S.C. § 40116(f) (2026): CA-source {caSrc} / worldwide {caWorld}, prorated gross {nrGross}, base credit {nrBaseCr}, reverse credit {revCr}")]
  -- 2. Virginia statutory residency & nonresident (Va. Code §§ 58.1-302, 58.1-325)
  let vaNr : List Charge :=
    if effSt == "VA" then [] else
    if TaxKernel.K.«vaDaysPresent».int h ≥ 183 then
      UsGlobal.StatePitB3.vaCharges g
    else
      let vaRecip : Bool := ["DC", "KY", "MD", "PA", "WV"].contains effSt
      let vaWageSrc : Int :=
        if vaRecip || !nonresWagesOk then 0
        else if TaxKernel.K.«vaSourceWages».has h then pos (TaxKernel.K.«vaSourceWages».int h)
        else if workSt == "VA" && !TaxKernel.K.«vaSourceIncome».has h then hhWages
        else 0
      let vaSrc : Int := pos (TaxKernel.K.«vaSourceIncome».int h) + vaWageSrc
      if vaSrc ≤ 0 then [] else
      match UsGlobal.StatePitB3.vaComputeRes g with
      | none => []
      | some r =>
        let denom : Int := max r.agi vaSrc
        if denom ≤ 0 || r.taxable ≤ 0 then [] else
        let tx : Int := divR .down (r.taxable * min vaSrc denom) denom
        let tax : Int := UsGlobal.StatePitB3.vaTax tx
        [charge .pit "Virginia income tax (nonresident)" vaSrc (fun _ => tx) (fun _ => tax) (level := .state)
          (statute := s!"Va. Code §§ 58.1-302, 58.1-325(A) (2026): VA-source {vaSrc} / AGI {denom}, prorated VA taxable {tx}, tax {tax}")]
  -- 3. New York statutory residency, nonresident & convenience rule (N.Y. Tax Law §§ 601(e), 605(b)(1)(B), 631; 20 NYCRR § 132.18(a))
  let nyNr : List Charge :=
    if effSt == "NY" then [] else
    if TaxKernel.K.«nyAbodeMonths».int h > 11 && TaxKernel.K.«nyDaysPresent».int h ≥ 184 then
      NyPit.charges g worldX
    else
      let nyCoeWages : Int :=
        if !nonresWagesOk || empSt != "NY" || TaxKernel.K.«nySourceWages».has h || TaxKernel.K.«nySourceIncome».has h then 0
        else if !bonaFide then hhWages
        else
          let nyDays : Int := pos (TaxKernel.K.«nyWorkDays».int h)
          let totDays : Int := nyDays + remDays
          if totDays > 0 then divR .halfUp (hhWages * nyDays) totDays else hhWages
      let nyWageSrc : Int := (if nonresWagesOk then pos (TaxKernel.K.«nySourceWages».int h) else 0) + nyCoeWages
      let nyNqdc : Int := if formerSt == "NY" && nqdcTaxableNr then nqdcAmt else 0
      let nySrc : Int := pos (TaxKernel.K.«nySourceIncome».int h) + nyWageSrc + nyNqdc
      if nySrc ≤ 0 then [] else
      let nyWorld : Int := max worldX nySrc
      let nyBase := NyPit.charges g nyWorld
      match nyBase.head? with
      | none => []
      | some c =>
        let resNet : Int := pos c.due
        let nrTax : Int := if nyWorld ≤ 0 then 0 else divR .halfUp (resNet * min nySrc nyWorld) nyWorld
        [charge .pit "New York personal income tax (nonresident)" nySrc (fun _ => min nySrc (pos c.relieved))
          (fun _ => nrTax) (level := .state)
          (statute := s!"N.Y. Tax Law §§ 601(e), 631; 20 NYCRR § 132.18(a); 4 U.S.C. § 114(b)(1)(I) (2026): NY-source {nySrc} / worldwide {nyWorld}, base tax {resNet}, prorated {nrTax}")]
  -- 4. New Jersey nonresident & retaliatory convenience rule (N.J.S.A. § 54A:5-8(a)(3); P.L. 2023, c. 125)
  let njNr : List Charge :=
    if effSt == "NJ" then [] else
    let njRecip : Bool := effSt == "PA"
    let njCoeStates : Bool := ["DE", "NE", "NY"].contains effSt
    let njCoeWages : Int :=
      if njRecip || !nonresWagesOk || empSt != "NJ" || TaxKernel.K.«njSourceWages».has h || TaxKernel.K.«njSourceIncome».has h then 0
      else if njCoeStates && !bonaFide then hhWages
      else
        let njDays : Int := pos (TaxKernel.K.«njWorkDays».int h)
        let totDays : Int := njDays + remDays
        if totDays > 0 then divR .halfUp (hhWages * njDays) totDays else hhWages
    let njWageSrc : Int := (if njRecip || !nonresWagesOk then 0 else pos (TaxKernel.K.«njSourceWages».int h)) + njCoeWages
    let njSrc : Int := pos (TaxKernel.K.«njSourceIncome».int h) + njWageSrc
    if njSrc ≤ 0 then [] else
    let njWorld : Int := max worldX njSrc
    let njBase := NjPit.charges g
    match njBase.head? with
    | none => []
    | some c =>
      let resNet : Int := pos c.due
      let nrTax : Int := if njWorld ≤ 0 then 0 else divR .halfUp (resNet * min njSrc njWorld) njWorld
      [charge .pit "New Jersey personal income tax (nonresident)" njSrc (fun _ => min njSrc (pos c.relieved))
        (fun _ => nrTax) (level := .state)
        (statute := s!"N.J.S.A. § 54A:5-8(a)(3), P.L. 2023, c. 125 (2026): NJ-source {njSrc} / worldwide {njWorld}, base tax {resNet}, prorated {nrTax}")]
  -- 5. Connecticut nonresident & reciprocal convenience rule (Conn. Gen. Stat. § 12-711(b)(2)(C))
  let ctNr : List Charge :=
    if effSt == "CT" then [] else
    let ctCoeStates : Bool := ["DE", "NE", "NY", "PA"].contains effSt
    let ctCoeWages : Int :=
      if !nonresWagesOk || empSt != "CT" || TaxKernel.K.«ctSourceWages».has h || TaxKernel.K.«ctSourceIncome».has h then 0
      else if ctCoeStates && !bonaFide then hhWages
      else
        let ctDays : Int := pos (TaxKernel.K.«ctWorkDays».int h)
        let totDays : Int := ctDays + remDays
        if totDays > 0 then divR .halfUp (hhWages * ctDays) totDays else hhWages
    let ctWageSrc : Int := (if !nonresWagesOk then 0 else pos (TaxKernel.K.«ctSourceWages».int h)) + ctCoeWages
    let ctSrc : Int := pos (TaxKernel.K.«ctSourceIncome».int h) + ctWageSrc
    if ctSrc ≤ 0 then [] else
    match UsGlobal.StateEngine26.engineCompute UsGlobal.StateParams26.pCT g with
    | none => []
    | some r =>
      let denom : Int := max r.stAgi ctSrc
      if denom ≤ 0 then [] else
      let resNet : Int := pos (r.gross - r.credit)
      let nrTax : Int := divR .halfUp (resNet * min ctSrc denom) denom
      [charge .pit "Connecticut income tax (nonresident)" ctSrc (fun _ => r.taxable) (fun _ => nrTax) (level := .state)
        (statute := s!"Conn. Gen. Stat. §§ 12-700(b), 12-711(b)(2)(C) (2026): CT-source {ctSrc} / AGI {denom}, base tax {resNet}, prorated {nrTax}")]
  -- 6. Iowa workState nonresident with Illinois reciprocity (Iowa Code §§ 422.5(1)(j), 422.8(1)-(2))
  -- (Explicit iaSourceWages/iaSourceIncome are already handled by StateParams26.nonres26.)
  let iaNr : List Charge :=
    if effSt == "IA" || effSt == "IL" || !nonresWagesOk then [] else
    if workSt != "IA" || TaxKernel.K.«iaSourceWages».has h || TaxKernel.K.«iaSourceIncome».has h || hhWages ≤ 0 then [] else
    match UsGlobal.StateEngine26.engineCompute UsGlobal.StateParams26.pIA g with
    | none => []
    | some r =>
      let denom : Int := max r.stAgi hhWages
      if denom ≤ 0 then [] else
      let resNet : Int := pos (r.gross - r.credit)
      let nrTax : Int := divR .halfUp (resNet * min hhWages denom) denom
      [charge .pit "Iowa income tax (nonresident)" hhWages (fun _ => r.taxable) (fun _ => nrTax) (level := .state)
        (statute := s!"Iowa Code §§ 422.5(1)(j), 422.8(2) (2026): IA-source {hhWages} / AGI {denom}, base tax {resNet}, prorated {nrTax}")]
  -- 7. Delaware statutory residency (>183 days) & workState nonresident (30 Del. C. §§ 1103, 1121-1124)
  -- (Explicit deSourceWages/deSourceIncome are already handled by StateParams26.nonres26.)
  let deNr : List Charge :=
    if effSt == "DE" then [] else
    if TaxKernel.K.«deDaysPresent».int h > 183 && !TaxKernel.K.«deSourceWages».has h && !TaxKernel.K.«deSourceIncome».has h then
      UsGlobal.DelawarePit26.charges g
    else if nonresWagesOk && workSt == "DE" && !TaxKernel.K.«deSourceWages».has h && !TaxKernel.K.«deSourceIncome».has h && hhWages > 0 then
      let deBase := UsGlobal.DelawarePit26.charges g
      match deBase.head? with
      | none => []
      | some c =>
        let denom : Int := max worldX hhWages
        let nrTax : Int := if denom ≤ 0 then 0 else divR .halfUp (pos c.due * min hhWages denom) denom
        [charge .pit "Delaware income tax (nonresident)" hhWages (fun _ => min hhWages (pos c.relieved))
          (fun _ => nrTax) (level := .state)
          (statute := s!"30 Del. C. §§ 1103, 1121-1124 (2026): DE-source {hhWages} / worldwide {denom}, prorated {nrTax}")]
    else []
  -- 8. Maryland statutory residency (183+ days + abode) & nonresident (Md. Code, Tax-Gen. §§ 10-101(k), 10-210)
  let mdNr : List Charge :=
    if effSt == "MD" then [] else
    if TaxKernel.K.«mdDaysPresent».int h ≥ 183 && (TaxKernel.K.«mdPlaceOfAbode».bool h || TaxKernel.K.«mdAbodeMonths».int h ≥ 6) then
      UsGlobal.StatePitA2.mdCharges g
    else
      let mdRecip : Bool := ["DC", "PA", "VA", "WV"].contains effSt
      let mdWageSrc : Int :=
        if mdRecip || !nonresWagesOk then 0
        else if TaxKernel.K.«mdSourceWages».has h then pos (TaxKernel.K.«mdSourceWages».int h)
        else if workSt == "MD" && !TaxKernel.K.«mdSourceIncome».has h then hhWages
        else 0
      let mdSrc : Int := pos (TaxKernel.K.«mdSourceIncome».int h) + mdWageSrc
      if mdSrc ≤ 0 then [] else
      let mdBase := UsGlobal.StatePitA2.mdCharges g
      match mdBase.head? with
      | none => []
      | some c =>
        let denom : Int := max worldX mdSrc
        let nrTax : Int := if denom ≤ 0 then 0 else divR .halfUp (pos c.due * min mdSrc denom) denom
        [charge .pit "Maryland income tax (nonresident)" mdSrc (fun _ => min mdSrc (pos c.relieved))
          (fun _ => nrTax) (level := .state)
          (statute := s!"Md. Code, Tax-Gen. §§ 10-101(k), 10-210 (2026): MD-source {mdSrc} / worldwide {denom}, prorated {nrTax}")]
  -- 9. Pennsylvania statutory residency (183+ days + abode) & nonresident + reciprocity (72 P.S. §§ 7301(k),(p), 7308, 7314)
  -- (Explicit paSourceIncome is already handled by PaPit.nonresCharges.)
  let paNr : List Charge :=
    if effSt == "PA" then [] else
    if TaxKernel.K.«paDaysPresent».int h ≥ 183 && (TaxKernel.K.«paPermanentAbode».bool h || TaxKernel.K.«paAbodeMonths».int h ≥ 6) then
      PaPit.charges g
    else
      let paRecip : Bool := ["IN", "MD", "NJ", "OH", "VA", "WV"].contains effSt
      let paWageSrc : Int :=
        if paRecip || !nonresWagesOk then 0
        else if TaxKernel.K.«paSourceWages».has h then pos (TaxKernel.K.«paSourceWages».int h)
        else if workSt == "PA" && !TaxKernel.K.«paSourceIncome».has h then hhWages
        else 0
      if paWageSrc ≤ 0 then [] else
      let nrTax : Int := divR .halfUp (paWageSrc * 307) 10000
      [charge .pit "Pennsylvania personal income tax (nonresident)" paWageSrc id (fun _ => nrTax) (level := .state)
        (statute := s!"72 P.S. §§ 7302(b), 7308, 7356 (2026): 3.07% on PA-source wages {paWageSrc} (non-reciprocal state {effSt})")]
  -- 10. Illinois nonresident & reciprocity (35 ILCS 5/301, 5/302(b), 5/601(b)(3); IA, KY, MI, WI)
  let ilNr : List Charge :=
    if effSt == "IL" then [] else
    let ilRecip : Bool := ["IA", "KY", "MI", "WI"].contains effSt
    let ilWageSrc : Int :=
      if ilRecip || !nonresWagesOk then 0
      else if TaxKernel.K.«ilSourceWages».has h then pos (TaxKernel.K.«ilSourceWages».int h)
      else if workSt == "IL" && !TaxKernel.K.«ilSourceIncome».has h then hhWages
      else 0
    let ilSrc : Int := pos (TaxKernel.K.«ilSourceIncome».int h) + ilWageSrc
    if ilSrc ≤ 0 then [] else
    let ilBase := UsGlobal.StatePitB.ilCharges g
    match ilBase.head? with
    | none => []
    | some c =>
      let denom : Int := max worldX ilSrc
      let nrTax : Int := if denom ≤ 0 then 0 else divR .halfUp (pos c.due * min ilSrc denom) denom
      [charge .pit "Illinois income tax (nonresident)" ilSrc (fun _ => min ilSrc (pos c.relieved))
        (fun _ => nrTax) (level := .state)
        (statute := s!"35 ILCS 5/301, 5/302(b) (2026): IL-source {ilSrc} / worldwide {denom}, prorated {nrTax}")]
  caNr ++ vaNr ++ nyNr ++ njNr ++ ctNr ++ iaNr ++ deNr ++ mdNr ++ paNr ++ ilNr

/-! ### Home-state credit for the nonresident taxes this model computes 

`interstatePit26` charges a resident of one state the nonresident income tax of another (CA, VA, NY, NJ, CT, IA, DE,
MD, PA, IL). The home states' own credits for taxes paid to other states read the tax from an input
(`otherStateTaxPaid` and the like), so a computed nonresident tax never reached them and the income was taxed twice.
When no such input is given, the home state now credits each computed nonresident tax, each limited as its statute
limits it:
* PA, 72 P.S. § 7314 (a): the credit "shall not exceed the proportion of the tax otherwise due" ... PA's own measure:
  3.07 % of the income the other state taxed (the PA tax on that income);
* every other home state (NY Tax Law § 620 (a)-(b); N.J.S. 54A:4-1; C.G.S. § 12-704 (a); N.C.G.S. § 105-153.9 (a);
  and the same rule elsewhere): the home-state tax times the income the other state taxed over the home state's total
  income;
and the credits together at most the home-state income tax. No credit is computed against California for a resident of
AZ, OR, VA or GU (California grants the reverse credit, R&TC § 18002). With an explicit `otherStateTaxPaid` (or
`otherStateTax`, `otherStateIncomeTaxPaid`, `otherStateIncomeTax`, `otherStateCredit`) the home module's own credit
applies and nothing is added here. -/

def nrStateOf (t : String) : String :=
  if t.startsWith "California" then "CA" else if t.startsWith "Virginia" then "VA"
  else if t.startsWith "New York" then "NY" else if t.startsWith "New Jersey" then "NJ"
  else if t.startsWith "Connecticut" then "CT" else if t.startsWith "Iowa" then "IA"
  else if t.startsWith "Delaware" then "DE" else if t.startsWith "Maryland" then "MD"
  else if t.startsWith "Pennsylvania" then "PA" else if t.startsWith "Illinois" then "IL" else ""

def otherStateCreditInputs : List String :=
  ["otherStateTaxPaid", "otherStateTax", "otherStateIncomeTaxPaid", "otherStateIncomeTax", "otherStateCredit"]

def computedOtherStateCredit (g : CanonGlobal) (home : String) (resPit nrPit : List Charge) (x : Int) : List Charge :=
  if g.year != 2026 then [] else
  let h := hr g
  if otherStateCreditInputs.any (fun k => has h k) then [] else
  let homeLines := resPit.filter (fun c => c.level == .state && c.oecd == .pit && c.due > 0)
  let homeTax : Int := isum (homeLines.map (·.due))
  match homeLines.head? with
  | none => []
  | some hl =>
    if homeTax ≤ 0 || x ≤ 0 then [] else
    let caReverse : Bool := ["AZ", "OR", "VA", "GU"].contains home
    let parts : List (String × Int × Int) := nrPit.filterMap fun c =>
      let s := nrStateOf c.tax
      if s == "" || s == home || c.due ≤ 0 || c.level != .state || (s == "CA" && caReverse) then none else
      let src : Int := min (pos c.base) x
      let lim : Int := if home == "PA" then divR .halfUp (src * 307) 10000 else divR .down (homeTax * src) x
      some (s, src, min c.due lim)
    let total : Int := min homeTax (isum (parts.map (fun p => p.2.2)))
    if total ≤ 0 then [] else
    let detail := ", ".intercalate (parts.map fun (s, src, cr) => s!"{s}: income {src}, credit {cr}")
    [flatCharge .pit s!"{hl.tax}: credit for income tax paid to other states (computed)" (0 - total) (level := .state)
      (base := isum (parts.map (fun p => p.2.1)))
      (statute := s!"{home} resident credit for income tax paid to other states on the nonresident taxes computed by interstatePit26 ({detail}; home tax {homeTax}, {if home == "PA" then "72 P.S. § 7314: limit 3.07 % of the income taxed by the other state" else "limit home tax x income taxed there / total income " ++ toString x}); 2026")]

def statePit (g : CanonGlobal) : List Charge :=
  let h := hr g
  let rawSt := TaxKernel.K.«usState».str h
  -- 50 U.S.C. § 4001(a)(2)-(3) (SCRA / MSRRA / VBTA 2022): military servicemember and spouse may elect
  -- domicile of servicemember, domicile of spouse, or permanent duty station (`electedTaxState` / `domicileState`).
  let st :=
    if g.year == 2026 && (TaxKernel.K.«militarySpouse».bool h || TaxKernel.K.«activeDutyMilitary».bool h) then
      let el := (TaxKernel.K.«electedTaxState».str h).toUpper
      let dom := (TaxKernel.K.«domicileState».str h).toUpper
      if el != "" then el else if dom != "" then dom else rawSt
    else rawSt
  let y := g.year
  let married := g.household.married
  let x := gross g
  let ing := pos (TaxKernel.K.«ingTrustIncome».int h)
  -- R&TC § 17082 (from 2023): income of an incomplete-gift non-grantor trust is the grantor's; before, the trust's
  let caBase := if TaxKernel.K.«ingRulesBefore2023».bool h || decide (TaxKernel.K.«lawAsOf».str g.raw (TaxKernel.K.«lawAsOf».str h "9999-12-31") < "2023-01-01") then x - ing else x
  let resPit : List Charge :=
   if g.year == 2026 && st == "DE" then UsGlobal.DelawarePit26.charges g
  else if g.year == 2026 && st == "ID" then idCharges26 g  -- uso31: ID 2026 extensions
  else if g.year == 2026 && st == "GU" then guCharges26 g  -- uso19 4 Dec 2026: Guam mirror PIT/NRA/withholding (48 U.S.C. § 1421i; 26 U.S.C. § 935)
  else if g.year == 2026 && st == "AS" then asCharges26 g  -- uso6 4 Dec 2026: American Samoa territorial PIT (ASCA Title 11; AS Form 390)
  else if g.year == 2026 && st == "MP" then mpCharges26 g  -- uso86 4 Dec 2026: CNMI Ch. 2 Wage & Salary Tax, Ch. 7 NMTIT + § 1708 rebate, Ch. 8 withholding (4 CMC Div. 1)
  else if st == "WV" then UsGlobal.WvPit.wvCharges g  -- uso4: WV 2025-2026 in UsGlobal/WvPit.lean
  else if g.year == 2026 && st == "IA" then []  -- uso8: IA 2026 PIT handled in UsGlobal/IaSurtaxes.lean
  else if g.year == 2026 && st == "AL" then alCharges26 g
  else if g.year == 2026 && st == "MO" then moCharges26 g  -- uso22: MO 2026 RSMo Ch. 143 extensions (falls back to StateParams26)
  else if g.year == 2026 && st == "LA" then laCharges26 g  -- uso25: LA 2026 extensions (falls back to StateParams26)
  else if g.year == 2026 && st == "MT" then mtCharges26 g
  else if g.year == 2026 && st == "MN" then mnCharges26 g
  else if st == "OK" then okCharges g
  else if g.year == 2026 && st == "HI" && hiNeedsCustom g then hiPitCustom g  -- uso24: HRS Ch. 235 rules beyond StateEngine26
  else if (g.year == 2025 || g.year == 2026) && st == "UT" then utCharges g  -- uso27: UT 2025-2026 PIT (Utah Code §§ 59-10-104 et seq.)
  else if g.year == 2026 && st == "WI" then wiCharges26 g  -- uso28: WI 2026 MFS, credits, Homestead, SB L5/L16/L17, PTET
  else if g.year == 2026 && st == "DC" then dcCharges26 g  -- uso73: DC 2026 Schedule H property tax credit (D.C. Code § 47-1806.06)
  else if g.year == 2026 && st == "NE" then neCharges26 g  -- uso82: NE 2026 military/Form 9N & Volunteer Emergency Responders credit
  else if g.year == 2026 && st == "MA" then maCharges26 g  -- uso63: MA 2026 tuition/529, cap-loss, other-state credit, student loan & charity
  else if g.year == 2026 && st == "VI" && (UsGlobal.StateParams26.lookup26 "VI").isNone then UsGlobal.StateParamsHand26.viCharges26 g  -- 4 Dec: uso20 VI rules restored (lost from the generated file)
  else if g.year >= 2026 && (UsGlobal.StateParams26.lookup26 st).isSome then UsGlobal.StateParamsHand26.charges st g  -- 4 Dec: MS/ME hand rules restored  -- engine26 30 Nov: 2026 states of stateparams/ENABLED.txt (UsGlobal/StateEngine26.lean)
  else if st == "CA" then
    -- usb1 30 Nov 2026: the California resident tax is in UsGlobal/CaPit.lean (R&TC credits, deductions, filing status)
    CaPit.charges g caBase
  else if st == "NY" then NyPit.charges g x  -- usb1 30 Nov 2026: UsGlobal/NyPit.lean (Tax Law art. 22)
  else if st == "PA" then PaPit.charges g  -- usb1 30 Nov 2026: UsGlobal/PaPit.lean (Tax Reform Code art. III)
  else if st == "NJ" then NjPit.charges g  -- usb1 30 Nov 2026: UsGlobal/NjPit.lean (N.J.S. 54A)
  else if st == "GA" then UsGlobal.StatePitB3.gaCharges g  -- usb2c 30 Nov: Georgia 2025-26 in UsGlobal/StatePitUsb2c.lean
  else if st == "VA" then UsGlobal.StatePitB3.vaCharges g  -- usb2c 30 Nov: Virginia 2025-26 in UsGlobal/StatePitUsb2c.lean
  else if st == "MD" then UsGlobal.StatePitA2.mdCharges g  -- usbaws2 30 Nov: Maryland in UsGlobal/StatePitUsbA2.lean
  else if st == "MS" then msPitCharges g
  else if st == "HI" then hiCharges g
  else if st == "SC" then scCharges g
  else if st == "IA" then iaCharges g
  else if st == "LA" then laCharges g
  else if st == "KS" then ksCharges g
  else if st == "MT" then mtCharges g
  else if st == "DE" then deCharges g
  else if st == "IL" then UsGlobal.StatePitB.ilCharges g  -- usb2 30 Nov: Illinois moved to UsGlobal/StatePitUsb2.lean
  else if st == "OH" then UsGlobal.StatePitB2.ohCharges g  -- usb2b 30 Nov: Ohio 2025-26 in UsGlobal/StatePitUsb2b.lean
  else if st == "NC" then UsGlobal.StatePitB2.ncCharges g  -- usb2b 30 Nov: North Carolina in UsGlobal/StatePitUsb2b.lean
  else if st == "MI" then UsGlobal.StatePitB3.miCharges g  -- usb2c 30 Nov: Michigan 2025-26 in UsGlobal/StatePitUsb2c.lean
  else if st == "AZ" then UsGlobal.StatePitB3.azCharges g  -- usb2c 30 Nov: Arizona 2025-26 in UsGlobal/StatePitUsb2c.lean
  else if st == "IN" then UsGlobal.StatePitB3.inCharges g  -- usb2c 30 Nov: Indiana 2025-26 in UsGlobal/StatePitUsb2c.lean
  else if g.year < 2026 && noWageTax.contains st && TaxKernel.K.«caSourceIncome».has h then
    let src := pos (TaxKernel.K.«caSourceIncome».int h)
    let t := caTax married x
    [charge .pit "California personal income tax (nonresident, California-source income)" (chargeId := some UsGlobal.ChargeIds.caPitNonresident) src id (fun _ => if x <= 0 then 0 else divR .down (t * min src x) x) (level := .state)
      (statute := "R&TC § 17041 (b), (i): a nonresident pays the tax on total income times California-source income over total income; § 17951 (sourcing)")]
  else []
  let nrPit := interstatePit26 g st caBase x
  resPit ++ nrPit ++ computedOtherStateCredit g st resPit nrPit x

def nyRates : Schedule := Schedule.ofList [(0, 306), (500000, 500), (1000000, 550), (1500000, 650), (2100000, 800), (2600000, 880),
  (3100000, 960), (3600000, 1040), (4100000, 1120), (5100000, 1200), (6100000, 1280), (7100000, 1360), (8100000, 1440), (9100000, 1520), (10100000, 1600)]

-- provenance: property (well-formedness of the parameter record)
theorem nyRates_valid : TaxKernel.Schedule.wf nyRates = true := by decide

/-- Tax Law § 952 (c): the basic exclusion amount ($7,160,000 for 2025; 2026 indexed to $7,350,000, B) removes the tax up to
it, phases out to 105 % and is lost above. -/
def nyEstateTax (y : Nat) (e : Int) : Int :=
  let bea : Int := if y ≥ 2026 then 7350000 else 7160000
  let t := nyRates.tax {} (pos e)
  if e ≤ bea then 0
  -- N.Y. Tax Law §952(c)(1), TSB-M-14(6)M p.3: tax on the phased exclusion amount (2025/2026).
  else if e * 100 ≤ bea * 105 then pos (t - nyRates.tax {} (bea * (bea * 105 - e * 100) / (bea * 5)))
  else t

/-! ## Sales and use taxes on purchases -/

def stateRate (st : String) : Int :=
  if st == "VA" then 530 else if st == "TX" then 625 else if st == "GA" then 400 else if st == "CA" then 725
  -- IowaCode2025/2026,423.2(1): "a tax of six percent";600bp, state retail component only.
  else if st == "IA" then 600
  -- 68O.S.1354(A)(1),2025/2026: "four and one-half percent (4.5%)".
  else if st == "OK" then 450
  -- R.S.47:302(A)(1),321(A)(1),321.1(A)(1)(a)-(b),331(A)(1),2025/2026:2+1+0.45+0.55+1percent.
  else if st == "LA" then 500
  -- K.S.A.79-3603 openingparagraph,(a),2025/2026:"a tax at the rate of6.5%".
  else if st == "KS" then 650
  -- Ala.Code40-23-2(1),HB479/HB386Section1,2025/2026:"four percent".
  else if st == "AL" then 400
  -- Ark. Code 26-52-301 (as amended by Act 1008 of 2025 s. 7, from 1 Jan 2026) and 26-52-302 levies 5.875 %, Ark. Const.
  -- Amendment 75 s. 2 conservation tax 0.125 % and the Amendment 91 / 101 highway tax 0.5 %: combined state rate 6.5 %
  -- (DFA "State Sales and Use Tax Rates", read 3 Dec 2026); groceries 0 % from 2026 (s. 26-52-457), not this class.
  else if st == "AR" then 650
  -- Miss.Code27-65-17(1)(a),HB1(2025)sec3: "seven percent (7%) of the gross proceeds";700bp,state only.
  else if st == "MS" then 700
  -- SDCL10-45-2,SL2023ch32sec1,2025/2026: "four and two-tenths percent";420bp,state only.
  else if st == "SD" then 420
  -- W.S.39-15-104(a)-(b),2025/2026: "three percent" plus "one percent",stateonly.
  else if st == "WY" then 400 else 0

def salesExempt (p : Json) (st : String) : Bool :=
  let ex := TaxKernel.K.«exemption».str p
  if ex == "dataCenter" then
    -- Va.Code58.1-609.3(18)(a), in force 2026 (through June 30,2035): "at least $150 million" and "at least 50 new jobs";
    -- "reduced to 10 new jobs if the data center is located in a distressed locality" and "$150 million ... reduced to $70 million".
    -- Input flags: exemption=dataCenter asserts computer equipment/enabling software, MOU with VEDP, 1.5x wage; distressedLocality per (18)(b).
    (st == "VA" && (if TaxKernel.K.«distressedLocality».bool p then TaxKernel.K.«investment».int p ≥ 70000000 && TaxKernel.K.«newJobs».int p ≥ 10
                    else TaxKernel.K.«investment».int p ≥ 150000000 && TaxKernel.K.«newJobs».int p ≥ 50))
    -- Tex.Tax Code 151.359 (in force 2025/2026; tcss.legis.texas.gov TX.151.htm read 2026-11-30, sha256 0c78e7560e88c502):
    -- (a)(2) "at least 100,000 square feet of space in a single building"; (a)(5) qualifying job "pays at least 120 percent
    -- of the county average weekly wage"; (d)(2) "at least 20 qualifying jobs" and "capital investment ... of at least $200 million";
    -- (f) exemption expires on the "10th anniversary" (investment below $250 million) or "15th anniversary" of certification;
    -- (k) not eligible if subject to a former Chapter 313 appraised-value agreement. Input flags: qualifyingWage, yearsSinceCertified, ch313Agreement.
    || (st == "TX" && TaxKernel.K.«investment».int p ≥ 200000000 && TaxKernel.K.«newJobs».int p ≥ 20
        && TaxKernel.K.«sqFt».int p ≥ 100000 && TaxKernel.K.«qualifyingWage».bool p
        && TaxKernel.K.«yearsSinceCertified».int p < (if TaxKernel.K.«investment».int p ≥ 250000000 then 15 else 10)
        && !TaxKernel.K.«ch313Agreement».bool p)
    || (st == "GA" && TaxKernel.K.«investment».int p ≥ 100000000)
  -- Tex.Tax Code 151.1551(b), 2025/2026: "a registration number issued by the comptroller must be stated on the exemption certificate".
  else if ex == "agriculture" then TaxKernel.K.«registered».bool p (st != "TX")
  else if st == "CA" && TaxKernel.K.«monthsOutsideCA».has p then TaxKernel.K.«monthsOutsideCA».int p ≥ 6
  else false

/-- IowaCode2025/2026,423.2(1): "sales of tangible personal property,
sold at retail in the state to consumers or users except as otherwise provided".
The ordinary purchase class supplies those facts; special classes/exemptions
and a nonzero local-rate component are outside this state-only calculation. -/
-- Iowa Code § 423.3(47),(57),(60),(68): 2026 statutory sales tax exemptions.
def iaSalesExempt26 (p : Json) : Bool :=
  let ex := (TaxKernel.K.«exemption».str p).toLower
  let k := (TaxKernel.K.«kind».str p).toLower
  let foodEx := TaxKernel.K.«preparedFood».bool p false || TaxKernel.K.«candy».bool p false || TaxKernel.K.«softDrink».bool p false
    || TaxKernel.K.«alcoholicBeverage».bool p false || TaxKernel.K.«dietarySupplement».bool p false
    || TaxKernel.K.«vendingMachine».bool p false || TaxKernel.K.«tobacco».bool p false
  ex == "grocery" || ex == "groceries" || ex == "food" || ex == "food_and_food_ingredients"
    || ex == "rx" || ex == "prescription" || ex == "prescription_drug" || ex == "prescription_drugs"
    || ex == "manufacturing" || ex == "manufacturing_machinery"
    || ((ex == "holiday" || ex == "clothing_holiday" || ex == "back_to_school" || ex == "sales_tax_holiday") && TaxKernel.K.«price».int p < 100)
    || (k == "food" && !foodEx)

def iaSalesKnown (p : Json) (year : Nat) : Bool :=
  if year == 2025 then
    TaxKernel.K.«region».str p == "IA" && TaxKernel.K.«kind».str p == "other"
    -- Iowa423.2(1): taxable ordinary retail event and nonexemption are input facts (QA3#81-85).
    && TaxKernel.K.«kind».has p && TaxKernel.K.«region».has p && TaxKernel.K.«exemption».has p
    && TaxKernel.K.«usOrdinaryTaxableRetail».bool p
    && TaxKernel.K.«price».has p && TaxKernel.K.«price».int p >= 0
    && TaxKernel.K.«exemption».str p == "" && TaxKernel.K.«localRateBp».int p == 0
    && mdOnlyKeys p [TaxKernel.K.«id».name, TaxKernel.K.«kind».name, TaxKernel.K.«price».name, TaxKernel.K.«region».name, TaxKernel.K.«salesTaxState».name, TaxKernel.K.«localRateBp».name, TaxKernel.K.«exemption».name, TaxKernel.K.«usOrdinaryTaxableRetail».name]
  else if year == 2026 then
    TaxKernel.K.«region».str p == "IA"
    && (TaxKernel.K.«kind».str p == "other" || TaxKernel.K.«kind».str p == "food")
    && TaxKernel.K.«kind».has p && TaxKernel.K.«region».has p
    && TaxKernel.K.«price».has p && TaxKernel.K.«price».int p >= 0
    && TaxKernel.K.«localRateBp».int p == 0
    && (if TaxKernel.K.«kind».str p == "other" && TaxKernel.K.«exemption».str p == "" then
          TaxKernel.K.«exemption».has p && TaxKernel.K.«usOrdinaryTaxableRetail».bool p
        else
          iaSalesExempt26 p || TaxKernel.K.«kind».str p == "food")
    && mdOnlyKeys p ["id", "kind", "price", "region", "salesTaxState", "localRateBp", "exemption", "usOrdinaryTaxableRetail",
      "preparedFood", "candy", "softDrink", "alcoholicBeverage", "dietarySupplement", "vendingMachine", "tobacco"]
  else false

def iaSalesNotes (g : CanonGlobal) : List String :=
  (arr (g.raw.getObjValD TaxKernel.K.«purchases».name)).zipIdx.flatMap fun (p, i) =>
    when (TaxKernel.K.«salesTaxState».str p == "IA" && !iaSalesKnown p g.year)
      s!"5112 grade C purchase {i + 1}: Iowa sales tax needs explicit taxable ordinary-retail event/class, region and exemption facts (usOrdinaryTaxableRetail=true); unresolved for the supplied facts; current2025/2026 state-only calculation covers ordinary nonexempt tangible retail purchases kind=other, region=IA, localRateBp=0. Special goods/services, exemption conditions, nonzero local rates and other years require their applicable provision; no zero-liability determination"

/-- 68O.S.1354(A)(1): "four and one-half percent (4.5%)" on
"Tangible personal property, except newspapers and periodicals".
1354rate is nonindexed and unchanged for2025/2026 in held currentTitle68:
https://www.oklegislature.gov/OK_Statutes/CompleteTitles/os68.pdf
Held exchange/law/US/ok_us_title68.pdf,read2026-11-28;
SHA256 bb2890857cdcb6657864ee29fa79eae59966a810563de329932d9a1e5067dadb.
The supplied ordinary in-state retail class excludes special goods and exemptions. -/
def okSalesKnown (p : Json) (year : Nat) : Bool :=
  (year == 2025 || year == 2026)
    && TaxKernel.K.«region».str p == "OK" && TaxKernel.K.«kind».str p == "other"
    
    -- 68O.S.1354(A)(1): taxable ordinary retail event and nonexemption are input facts (QA3#81-85).
    && TaxKernel.K.«kind».has p && TaxKernel.K.«region».has p && TaxKernel.K.«exemption».has p
    && TaxKernel.K.«usOrdinaryTaxableRetail».bool p
    && TaxKernel.K.«price».has p && TaxKernel.K.«price».int p >= 0
    && TaxKernel.K.«exemption».str p == "" && TaxKernel.K.«localRateBp».int p == 0
    && mdOnlyKeys p [TaxKernel.K.«id».name, TaxKernel.K.«kind».name, TaxKernel.K.«price».name, TaxKernel.K.«region».name, TaxKernel.K.«salesTaxState».name, TaxKernel.K.«localRateBp».name, TaxKernel.K.«exemption».name, TaxKernel.K.«usOrdinaryTaxableRetail».name]

/-- 68O.S.1362(B): "rounded to a whole cent"; "rounds up to the next
cent whenever the third decimal place is greater than four",bothyears.
Compute the statutory cents before the interface's integerUSD rounding. -/
def okSalesCents (price : Int) : Int := divR .halfUp (pos price * 450) 100

def okSalesNotes (g : CanonGlobal) : List String :=
  (arr (g.raw.getObjValD TaxKernel.K.«purchases».name)).zipIdx.flatMap fun (p, i) =>
    if TaxKernel.K.«salesTaxState».str p != "OK" then [] else
      when (!okSalesKnown p g.year)
        s!"5112 grade C purchase {i + 1}: Oklahoma sales tax needs explicit taxable ordinary-retail event/class, region and exemption facts (usOrdinaryTaxableRetail=true); unresolved for these facts; current2025/2026 state-only calculation covers ordinary nonexempt tangible retail kind=other, region=OK, localRateBp=0. Special goods/services, exemptions, local rates and other years require their provisions; no zero-liability determination" ++
      when (okSalesKnown p g.year && okSalesCents (TaxKernel.K.«price».int p) % 100 != 0)
        s!"5112 grade C purchase {i + 1}: Oklahoma statutory state sales tax is {okSalesCents (TaxKernel.K.«price».int p)} cents under68O.S.1354(A)(1),1362(B); charge fields use integerUSD half-up display rounding and do not preserve cents"

/-- Louisiana R.S.47:302(A)(1): "two percent of the sales price";
321(A)(1): "one percent of the sales price";321.1(A)(1)(a):
"forty-five hundredths of one percent"; (b):"Beginning January1,2025,
through December31,2029 ... fifty-five hundredths of one percent";
331(A)(1):"one percent". Combined ordinary state rate5percent in2025/2026.
Official current302 page fetched2026-11-28,version date unspecified:
https://legis.la.gov/Legis/Law.aspx?d=101816
Held jobs/ownus/la-rs302-official.html,
SHA25676181f1380379cc500053a154482b4217e3bcb4fac25a581ce79782be04d623a.
OfficialAct11(2024ThirdES),Sections2,6,enrolledoperativechangesread2026-11-28:
https://legis.la.gov/Legis/ViewDocument.aspx?d=1391418
Held exchange/law/US/la_us_act11_243es.pdf,
SHA256496851ee53f73119f2e4189fc5857ced29d45d9e96dda7334b30b7b3044ac664.
Only the declared ordinary nonexempt in-state tangible retail fixture is priced. -/
def laSalesKnown (p : Json) (year : Nat) : Bool :=
  (year == 2025 || year == 2026)
    && TaxKernel.K.«region».str p == "LA" && TaxKernel.K.«kind».str p == "other"
    
    -- Louisiana47:302(A)(1): taxable ordinary retail event and nonexemption are input facts (QA3#81-85).
    && TaxKernel.K.«kind».has p && TaxKernel.K.«region».has p && TaxKernel.K.«exemption».has p
    && TaxKernel.K.«usOrdinaryTaxableRetail».bool p
    && TaxKernel.K.«price».has p && TaxKernel.K.«price».int p >= 0
    && TaxKernel.K.«exemption».str p == "" && TaxKernel.K.«localRateBp».int p == 0
    && mdOnlyKeys p [TaxKernel.K.«id».name, TaxKernel.K.«kind».name, TaxKernel.K.«price».name, TaxKernel.K.«region».name, TaxKernel.K.«salesTaxState».name, TaxKernel.K.«localRateBp».name, TaxKernel.K.«exemption».name, TaxKernel.K.«usOrdinaryTaxableRetail».name]

def laSalesNotes (g : CanonGlobal) : List String :=
  (arr (g.raw.getObjValD TaxKernel.K.«purchases».name)).zipIdx.flatMap fun (p, i) =>
    if TaxKernel.K.«salesTaxState».str p != "LA" then [] else
      when (!laSalesKnown p g.year)
        s!"5112 grade C purchase {i + 1}: Louisiana sales tax needs explicit taxable ordinary-retail event/class, region and exemption facts (usOrdinaryTaxableRetail=true); unresolved for these facts; current2025/2026 state-only calculation covers ordinary nonexempt tangible retail kind=other,region=LA,localRateBp=0. Special goods/services,digital products,exemptions,local rates and other years need their provisions; no zero-liability determination" ++
      when (laSalesKnown p g.year && pos (TaxKernel.K.«price».int p) * 5 % 100 != 0)
        s!"5112 grade C purchase {i + 1}: Louisiana ordinary state sales tax is {pos (TaxKernel.K.«price».int p) * 5} cents under R.S.47:302(A)(1),321(A)(1),321.1(A)(1)(a)-(b),331(A)(1); integerUSD charge fields use half-up display rounding without a statutory whole-dollar rounding determination"

/-- K.S.A. 79-3603(c),(d),(e),(g),(h),(m),(p),(q),(s) (2026): enumerated taxable services at 6.5%. -/
def ksTaxableServiceType (svc : String) : Bool :=
  (["hotel", "lodging", "restaurant", "meals", "utilities", "admissions", "repairs", "repair", "installation", "prewrittenSoftware", "software", "telecommunications", "telecom", "dryCleaning", "laundry"] : List String).contains svc

/-- K.S.A. 79-3603(a),(d),(g),(p),(q),(s) and 79-3603d (2026): non-qualified/prepared food
(`kind="food"`, `ksQualifiedFood=false`) and enumerated taxable services (`kind="service"`) taxed at 6.5% state rate. -/
def ksSalesExtra26 (p : Json) (year : Nat) : Bool :=
  year == 2026 && TaxKernel.K.«salesTaxState».str p == "KS"
    && TaxKernel.K.«price».has p && TaxKernel.K.«price».int p >= 0
    && ((TaxKernel.K.«kind».str p == "food" && TaxKernel.K.«ksQualifiedFood».has p && !TaxKernel.K.«ksQualifiedFood».bool p && !TaxKernel.K.«usOrdinaryTaxableRetail».bool p)
      || (TaxKernel.K.«kind».str p == "service" && ksTaxableServiceType (TaxKernel.K.«serviceType».str p)))

/-- Kansas K.S.A.79-3603 opening paragraph and(a): "a tax at the rate
of6.5%"; "gross receipts ... tangible personal property at retail within
this state". Nonindexed rate unchanged for2025/2026; current history ends
L.2022ch89Section6,effective2023-01-01. Held officialRevisor copy read2026-11-28:
https://ksrevisor.gov/statutes/chapters/ch79/079_036_0003.html
exchange/law/US/ks_us_law3603.body,
SHA256db847a23ea7ed1e9017558b09d8a4d6f92c41165d9d06ff7eebccedeaac0372b.
79-3603d(a)(3): "commencing on January1,2025,and thereafter ...0%";
(b) prepared-food conditions are attested by ksQualifiedFood,not inferred.
https://ksrevisor.gov/statutes/chapters/ch79/079_036_0003d.html
exchange/law/US/ks_us_law3603d.body,
SHA256b42f3d6a05bfd5c9568cf3bbb878d84e09cc5f3fab06b594fcb9980ee37fb663.
The ordinary retail event, tangible item class and nonexempt status require
explicit usOrdinaryTaxableRetail=true; missing purchase facts stay unresolved. -/
def ksSalesKnown (p : Json) (year : Nat) : Bool :=
  let kind := TaxKernel.K.«kind».str p
  ((year == 2025 || year == 2026)
    && TaxKernel.K.«region».str p "KS" == "KS"
    -- K.S.A.79-3603(a): taxable ordinary retail event and nonexemption are input facts (QA3#81-85).
    && TaxKernel.K.«kind».has p && TaxKernel.K.«region».has p && TaxKernel.K.«exemption».has p
    && TaxKernel.K.«usOrdinaryTaxableRetail».bool p
    && TaxKernel.K.«price».has p && TaxKernel.K.«price».int p >= 0
    && TaxKernel.K.«exemption».str p == "" && TaxKernel.K.«localRateBp».int p == 0
    && ((kind == "other" && !TaxKernel.K.«ksQualifiedFood».bool p)
      || (kind == "food" && TaxKernel.K.«ksQualifiedFood».bool p))
    && mdOnlyKeys p [TaxKernel.K.«id».name,TaxKernel.K.«kind».name,TaxKernel.K.«price».name,TaxKernel.K.«region».name,TaxKernel.K.«salesTaxState».name,TaxKernel.K.«localRateBp».name,TaxKernel.K.«exemption».name,TaxKernel.K.«ksQualifiedFood».name,TaxKernel.K.«usOrdinaryTaxableRetail».name])
  || ksSalesExtra26 p year

/-- K.S.A.79-3603d(a)(3),(b): only a declared food item satisfying the full
statutory qualification uses the zero state rate; other classes remain unresolved. -/
def ksFoodQualified (p : Json) : Bool :=
  TaxKernel.K.«kind».str p == "food" && TaxKernel.K.«ksQualifiedFood».bool p

def ksSalesNotes (g : CanonGlobal) : List String :=
  (arr (g.raw.getObjValD TaxKernel.K.«purchases».name)).zipIdx.flatMap fun (p,i) =>
    if TaxKernel.K.«salesTaxState».str p != "KS" then [] else
      when (!ksSalesKnown p g.year)
        s!"5112 grade C purchase {i+1}: Kansas sales tax needs explicit taxable ordinary-retail event/class, region and exemption facts (usOrdinaryTaxableRetail=true); unresolved for these facts; calculation covers2025/2026 ordinary nonexempt tangible retail with localRateBp=0,or explicitly qualifying food. Food qualification,other special classes,exemptions,local rates and other years need their conditions; no zero-liability determination" ++
      when (ksSalesKnown p g.year && !ksFoodQualified p)
        s!"5112 grade C purchase {i+1}: Kansas ordinary6.5percent state component is priced; local taxes,exemptions and the additional redevelopment-district levy under79-3603 are not modelled; this is not a complete state/local liability determination" ++
      when (ksSalesKnown p g.year && !ksFoodQualified p && pos (TaxKernel.K.«price».int p) * 650 % BP != 0)
        s!"5112 grade C purchase {i+1}: Kansas ordinary state tax before display is {pos (TaxKernel.K.«price».int p) * 650}/10000 USD; charge fields use integerUSD half-up rounding without a statutory transaction-rounding determination"

/-- Ala.Code40-23-2(1): "an amount equal to four percent of the gross
proceeds of sales of the business except where a different amount is expressly
provided herein". Ordinary nonindexed general rate applies2025/2026.
OfficialHB479(2023RS)Section1 andHB386(2025RS)Section1 read2026-11-28:
https://alison.legislature.state.al.us/files/pdf/SearchableInstruments/2023RS/HB479-enr.pdf
Held exchange/law/US/al_us_hb479_2023.body,
SHA256345242db7e07c83c9b2cc4d7c623db237d7620a8c6092f26e64062b28e52e6ad.
https://alison.legislature.state.al.us/files/pdf/SearchableInstruments/2025RS/HB386-enr.pdf
Held exchange/law/US/al_us_hb386.body,
SHA256ef24d4559c098186eb0c4274c7bb6c2c925484f2544872ab458b82866f200a34.
2026HB527Section2 changes food taxation under40-23-2(6),notthisgeneralrate:
https://alison.legislature.state.al.us/files/pdf/SearchableInstruments/2026RS/HB527-enr.pdf
Held exchange/law/US/al_us_hb527.body,
SHA25666f49e9885f92fe434565f6abc9693794d0a3ecc17a87341612f52605e3ac04b.
Food,automotive,machinery and other special classes are not priced here. -/
def alSalesKnown (p : Json) (year : Nat) : Bool :=
  (year == 2025 || year == 2026)
    && TaxKernel.K.«kind».str p == "other" && TaxKernel.K.«region».str p "AL" == "AL"
    
    -- Ala.Code40-23-2(1): taxable ordinary retail event and nonexemption are input facts (QA3#81-85).
    && TaxKernel.K.«kind».has p && TaxKernel.K.«region».has p && TaxKernel.K.«exemption».has p
    && TaxKernel.K.«usOrdinaryTaxableRetail».bool p
    && TaxKernel.K.«price».has p && TaxKernel.K.«price».int p >= 0
    && TaxKernel.K.«exemption».str p == "" && TaxKernel.K.«localRateBp».int p == 0
    && mdOnlyKeys p [TaxKernel.K.«id».name,TaxKernel.K.«kind».name,TaxKernel.K.«price».name,TaxKernel.K.«region».name,TaxKernel.K.«salesTaxState».name,TaxKernel.K.«localRateBp».name,TaxKernel.K.«exemption».name,TaxKernel.K.«usOrdinaryTaxableRetail».name]

def alSalesNotes (g : CanonGlobal) : List String :=
  (arr (g.raw.getObjValD TaxKernel.K.«purchases».name)).zipIdx.flatMap fun (p,i) =>
    if TaxKernel.K.«salesTaxState».str p != "AL" then [] else
      when (!alSalesKnown p g.year)
        s!"5112 grade C purchase {i+1}: Alabama sales tax needs explicit taxable ordinary-retail event/class, region and exemption facts (usOrdinaryTaxableRetail=true); unresolved for these facts; calculation covers2025/2026 ordinary nonexempt tangible retail with localRateBp=0. Food,vehicles,machinery,special classes,trade-ins,exemptions,local rates and other years need their applicable provisions; no zero-liability determination" ++
      when (alSalesKnown p g.year && pos (TaxKernel.K.«price».int p) * 400 % BP != 0)
        s!"5112 grade C purchase {i+1}: Alabama general state sales tax before display is {pos (TaxKernel.K.«price».int p) * 400}/10000 USD under40-23-2(1); charge fields use integerUSD half-up display rounding without a statutory transaction-rounding determination"

/-- Miss.Code27-65-17(1)(a),HB1(2025)secs3/30,approved2025-03-27:
"selling any tangible personal property"; "seven percent (7%) of the gross proceeds of the retail sales".
Official signed act SHA25604726ec7396a303258c0550efd1ffebf34b7b966768520d6d79a18b06e4a6f19.
The ordinary nonexempt purchase class supplies the retail facts; no exemption claim is the native default.
Special categories, exemption claims and local levies require their separate provisions.
A year-only scenario uses its representative July1 date; explicit earlier2025dates are outside the held act. -/
def msSalesKnown (p : Json) (g : CanonGlobal) : Bool :=
  let date := TaxKernel.K.«purchaseDate».str p (TaxKernel.K.«eventDate».str g.raw s!"{g.year}-07-01")
  (g.year == 2025 || g.year == 2026)
    && date.startsWith s!"{g.year}-" && decide (date >= "2025-07-01")
    && TaxKernel.K.«region».str p == "MS" && TaxKernel.K.«kind».str p == "other"
    && TaxKernel.K.«region».has p && TaxKernel.K.«kind».has p && TaxKernel.K.«price».has p && TaxKernel.K.«price».int p >= 0
    && TaxKernel.K.«exemption».str p == "" && TaxKernel.K.«localRateBp».int p == 0
    && TaxKernel.K.«usOrdinaryTaxableRetail».bool p true
    && mdOnlyKeys p [TaxKernel.K.«id».name,TaxKernel.K.«kind».name,TaxKernel.K.«price».name,TaxKernel.K.«region».name,TaxKernel.K.«salesTaxState».name,TaxKernel.K.«localRateBp».name,TaxKernel.K.«exemption».name,TaxKernel.K.«purchaseDate».name,TaxKernel.K.«usOrdinaryTaxableRetail».name]

def msSalesNotes (g : CanonGlobal) : List String :=
  (arr (g.raw.getObjValD TaxKernel.K.«purchases».name)).zipIdx.flatMap fun (p,i) =>
    if TaxKernel.K.«salesTaxState».str p != "MS" then [] else
      when (!msSalesKnown p g)
        s!"5112 grade C purchase {i+1}: Mississippi ordinary state retail tax needs kind=other,region=MS,nonnegative price,no exemption claim and localRateBp=0 under27-65-17(1)(a). The held HB1sec3/30 applies from2025-07-01; earlier dates,other years,special goods,food/tender qualification,exemptions and local levies require their provisions. Missing charge does not determine zero liability" ++
      when (msSalesKnown p g && (TaxKernel.K.«price».int p * 7) % 100 != 0)
        s!"5112 grade C purchase {i+1}: Mississippi ordinary state liability before integerUSD display is {TaxKernel.K.«price».int p * 7} cents under27-65-17(1)(a); half-up dollar display is an interface convention,not a statutory transaction-rounding determination"

/-- Parse a non-negative decimal JSON number or string into hundredths (e.g., 80.74 -> 8074, 125 -> 12500). -/
def msParseHundredths (v : Json) : Int :=
  match v with
  | .num n =>
    if n.exponent == 0 then n.mantissa * 100
    else if n.exponent == 1 then n.mantissa * 10
    else if n.exponent == 2 then n.mantissa
    else divR .halfUp n.mantissa (10 ^ (n.exponent - 2))
  | .str s =>
    match s.splitOn "." with
    | [whole] => (whole.toInt?.getD 0) * 100
    | [whole, frac] =>
      let w := whole.toInt?.getD 0
      let cs := frac.toList
      let f2 :=
        match cs with
        | [] => 0
        | [c1] => ((String.ofList [c1, '0']).toInt?.getD 0)
        | c1 :: c2 :: _ => ((String.ofList [c1, c2]).toInt?.getD 0)
      if w < 0 then w * 100 - f2 else w * 100 + f2
    | _ => 0
  | _ => 0

/-- Attach propertyState = "MS" to a household-level MS property JSON object if absent. -/
def msAttachPropState (j : Json) : Json :=
  if TaxKernel.K.«propertyState».has j then j
  else match j with
  | .obj m => .obj (m.insert "propertyState" (.str "MS"))
  | _ => j

/-- Mississippi 2026 county, municipal, school, and special district property millage levies
outside DeSoto County county-wide (which has its own dedicated 80.74-mill branch).
Official sources (fetched 2026-12-04):
- Miss. Const. art. IV, § 112; Miss. Code Ann. §§ 27-35-1 to 27-35-167 (assessment ratios:
  Class I single-family owner-occupied residential 10%, Class II other real 15%,
  Class III personal except motor vehicles/Class IV 15%, Class IV public utility 30%,
  Class V motor vehicles 30%): https://www.dor.ms.gov/county-services/property-tax-frequently-asked-questions
- Miss. Code Ann. §§ 27-39-1 to 27-39-333 (county, municipal, school, and special district
  millage levies; 1 mill = 1/1,000 of a dollar; True value x Assessment Ratio x Millage Rate = Taxes):
  https://www.dor.ms.gov/county-services/local-property-appraisal
- Miss. Code Ann. §§ 27-33-1 to 27-33-79 (homestead exemptions: Tier 2 age 65+ or totally
  disabled exempts first $7,500 of assessed value = $75,000 Class I true value; Tier 3
  100% service-connected disabled veteran / age 90+ veteran / active-duty surviving spouse
  total exemption = $0 tax; Tier 1 under-65 credit schedule and local rate schedules are not
  hard-coded and local millage rates are supplied by input):
  https://www.dor.ms.gov/county-services/homestead-exemption -/
def msPropertyCharge (g : CanonGlobal) (j : Json) (ev : String) : Option Charge :=
  if g.year != 2026 then none else
  let h := hr g
  let region := if TaxKernel.K.«region».has j then TaxKernel.K.«region».str j else TaxKernel.K.«region».str h
  if region == "MS-DeSoto" then none else
  let cls := (if TaxKernel.K.«propertyClass».has j then TaxKernel.K.«propertyClass».str j else TaxKernel.K.«propertyClass».str h).toLower
  let kind := (if TaxKernel.K.«kind».has j then TaxKernel.K.«kind».str j else TaxKernel.K.«kind».str h).toLower
  let ownerOcc := TaxKernel.K.«ownerOccupied».bool j (TaxKernel.K.«ownerOccupied».bool h false)
  let isClass1 :=
    cls == "1" || cls == "i" || cls == "class1" || cls == "class i" || cls == "homestead" || cls == "residential"
    || (cls == "" && ownerOcc && (kind == "" || kind == "realestate"))
  -- Miss. Const. art. IV, § 112; Miss. Code Ann. § 27-35-4 assessment ratios (basis points).
  let ratioBp : Int :=
    if isClass1 then 1000
    else if cls == "2" || cls == "ii" || cls == "class2" || cls == "class ii" || cls == "otherreal" || cls == "commercial" then 1500
    else if cls == "3" || cls == "iii" || cls == "class3" || cls == "class iii" || cls == "personal" || cls == "personalproperty" then 1500
    else if cls == "4" || cls == "iv" || cls == "class4" || cls == "class iv" || cls == "utility" || cls == "publicutility" then 3000
    else if cls == "5" || cls == "v" || cls == "class5" || cls == "class v" || cls == "vehicle" || cls == "motorvehicle" then 3000
    else if kind == "vehicle" || kind == "motorvehicle" then 3000
    else 1500
  let trueVal : Int :=
    if TaxKernel.K.«trueValue».has j then pos (TaxKernel.K.«trueValue».int j)
    else if TaxKernel.K.«marketValue».has j then pos (TaxKernel.K.«marketValue».int j)
    else if TaxKernel.K.«homeValue».has j then pos (TaxKernel.K.«homeValue».int j)
    else if TaxKernel.K.«value».has j then pos (TaxKernel.K.«value».int j)
    else 0
  let rawAssessed : Int :=
    if TaxKernel.K.«assessmentValue».has j then pos (TaxKernel.K.«assessmentValue».int j)
    else divR .halfUp (trueVal * ratioBp) 10000
  if rawAssessed <= 0 && trueVal <= 0 then none else
  let baseVal := if trueVal > 0 then trueVal else rawAssessed
  let isHomestead := isClass1 || ownerOcc || TaxKernel.K.«homestead».bool j (TaxKernel.K.«homestead».bool h false)
  -- Miss. Code Ann. §§ 27-33-1 to 27-33-79: Tier 3 total exemption; Tier 2 first $7,500 assessed value exempt.
  let tier3 := isHomestead && (
    TaxKernel.K.«disabledVeteran100».bool j (TaxKernel.K.«disabledVeteran100».bool h)
    || TaxKernel.K.«veteran90Plus».bool j (TaxKernel.K.«veteran90Plus».bool h)
    || TaxKernel.K.«activeDutySurvivingSpouse».bool j (TaxKernel.K.«activeDutySurvivingSpouse».bool h)
    || TaxKernel.K.«homesteadTier3».bool j (TaxKernel.K.«homesteadTier3».bool h))
  let adultAge : Int :=
    if TaxKernel.K.«age».has h then TaxKernel.K.«age».int h
    else ((g.household.adults.head?.map (fun a => (a.age : Int))).getD 45)
  let tier2 := !tier3 && isHomestead && (
    TaxKernel.K.«seniorOrDisabled».bool j (TaxKernel.K.«seniorOrDisabled».bool h)
    || TaxKernel.K.«age65OrDisabled».bool j (TaxKernel.K.«age65OrDisabled».bool h)
    || TaxKernel.K.«totallyDisabled».bool j (TaxKernel.K.«totallyDisabled».bool h)
    || TaxKernel.K.«homesteadTier2».bool j (TaxKernel.K.«homesteadTier2».bool h)
    || (TaxKernel.K.«homestead».bool j (TaxKernel.K.«homestead».bool h) && adultAge >= 65))
  let taxableAssessed : Int :=
    if tier3 then 0
    else if tier2 then pos (rawAssessed - 7500)
    else rawAssessed
  -- Miss. Code Ann. §§ 27-39-1 to 27-39-333: sum local county, municipal, school, and special district millage (in hundredths of a mill).
  let hasComp :=
    TaxKernel.K.«countyMills».has j || TaxKernel.K.«municipalMills».has j || TaxKernel.K.«schoolMills».has j || TaxKernel.K.«specialDistrictMills».has j
  let countyM100 := pos (msParseHundredths (j.getObjValD TaxKernel.K.«countyMills».name))
  let muniM100 := pos (msParseHundredths (j.getObjValD TaxKernel.K.«municipalMills».name))
  let schoolM100 := pos (msParseHundredths (j.getObjValD TaxKernel.K.«schoolMills».name))
  let specialM100 := pos (msParseHundredths (j.getObjValD TaxKernel.K.«specialDistrictMills».name))
  let totalMills100 : Int :=
    if hasComp then countyM100 + muniM100 + schoolM100 + specialM100
    else if TaxKernel.K.«millageHundredths».has j then pos (TaxKernel.K.«millageHundredths».int j)
    else if TaxKernel.K.«millage».has j then pos (msParseHundredths (j.getObjValD TaxKernel.K.«millage».name))
    else 0
  if totalMills100 <= 0 && !tier3 then none else
  let tax := divR .halfUp (taxableAssessed * totalMills100) 100000
  let jurTag := if region != "" then s!" ({region})" else ""
  some (charge .propertyRecurrent s!"Property tax (MS){jurTag}" baseVal (fun _ => taxableAssessed) (fun _ => tax)
    (event := ev) (level := .local)
    (statute := s!"Miss. Code Ann. §§ 27-35-1 to 27-35-167, 27-39-1 to 27-39-333, 27-33-1 to 27-33-79; Miss. Const. art. IV, § 112 (2026): class ratio {ratioBp}/10000, assessed {rawAssessed}, taxable {taxableAssessed} (Tier2={tier2}, Tier3={tier3}), combined millage {totalMills100}/100 mills"))


/-- SDCL10-45-2,SL2023ch32secs1/19,signed2023-03-21:
"four and two-tenths percent upon the gross receipts";
"sold at retail in the state to consumers or users".
Official https://sdlegislature.gov/api/statutes/statute/10-45-2,
held exchange/law/US/sdcl_10_45_2.json,
SHA256703c725af938b3204fa4ec0c4ebbb97af7695fce9c555a5108e257a6dbe5ac63.
2025/2026 ordinary tangible retail; price is retailer gross receipts before tax.
The native ordinary purchase class supplies retail/nonexemption facts; explicit contrary facts exclude it.
Special goods,exemptions,special jurisdictions,municipal levies and use tax need separate rules. -/
-- SDCL §§ 10-45-11 (motor fuel taxed under ch. 10-47B), 10-45-12.1 (health services SIC 80,
-- educational services SIC 82 except 8299), 10-45-14 (qualifying educational institutions & nonprofit
-- hospitals), 10-45-14.7 (SNAP food stamps), 10-45-14.10 (prescribed human drugs), 10-45-14.11
-- (prescribed DME & prosthetics), 10-45-14.12 (prescribed medical devices). 2026 statutory exemptions.
def sdSalesExempt26 (p : Json) : Bool :=
  let ex := (TaxKernel.K.«exemption».str p).toLower
  ex == "medical" || ex == "healthcare" || ex == "health_services" || ex == "healthservices"
    || ex == "rx" || ex == "prescription" || ex == "prescription_drug" || ex == "prescription_drugs" || ex == "prescriptiondrug"
    || ex == "dme" || ex == "prosthetic" || ex == "medical_device" || ex == "medicaldevice"
    || ex == "snap" || ex == "food_stamps" || ex == "foodstamps"
    || ex == "motor_fuel" || ex == "motorfuel" || ex == "gasoline"
    || ex == "nonprofit_school" || ex == "nonprofitschool" || ex == "school" || ex == "educational_services" || ex == "educationalservices"
    || ex == "nonprofit_hospital" || ex == "nonprofithospital"

def sdSalesKnown (p : Json) (year : Nat) : Bool :=
  (year == 2025 || year == 2026)
    && TaxKernel.K.«kind».has p && TaxKernel.K.«kind».str p == "other"
    && TaxKernel.K.«region».has p && TaxKernel.K.«region».str p == "SD"
    && TaxKernel.K.«price».has p && TaxKernel.K.«price».int p >= 0
    && (TaxKernel.K.«exemption».str p == "" || (year == 2026 && sdSalesExempt26 p))
    && TaxKernel.K.«localRateBp».int p == 0
    && TaxKernel.K.«usOrdinaryTaxableRetail».bool p true
    && mdOnlyKeys p [TaxKernel.K.«id».name,TaxKernel.K.«kind».name,TaxKernel.K.«price».name,TaxKernel.K.«region».name,TaxKernel.K.«salesTaxState».name,TaxKernel.K.«localRateBp».name,TaxKernel.K.«exemption».name,TaxKernel.K.«usOrdinaryTaxableRetail».name]

def sdSalesNotes (g : CanonGlobal) : List String :=
  (arr (g.raw.getObjValD TaxKernel.K.«purchases».name)).zipIdx.flatMap fun (p,i) =>
    if TaxKernel.K.«salesTaxState».str p != "SD" then [] else
      when (!sdSalesKnown p g.year)
        s!"5112 grade C purchase {i+1}: South Dakota retailer sales tax under10-45-2 requires ordinary nonexempt tangible retail inSD,kind=other,region=SD,nonnegative pretax gross receipts and localRateBp=0. Special goods,jurisdictions,exemptions,municipal levies,use tax and years outside2025/2026 require their provisions; missing charge does not determine zero liability" ++
      when (sdSalesKnown p g.year && !(g.year == 2026 && sdSalesExempt26 p) && (TaxKernel.K.«price».int p * 420) % BP != 0)
        s!"5112 grade C purchase {i+1}: South Dakota retailer state tax before integerUSD display is {TaxKernel.K.«price».int p * 420}/10000 USD under10-45-2; half-up dollar display is an interface convention without a statutory transaction-rounding determination"

/-- W.S.39-15-103(a)(i)(A),104(a)-(b),(f)(i)(A),2025/2026:
"sales price of every retail sale of tangible personal property within the state";
"three percent (3%)" plus "one percent (1%)", administered as "four percent (4%)".
Official current consolidated title39 PDF, read2026-11-28:
https://wyoleg.gov/statutes/compress/title39.pdf SHA256
f5d0b10433ddd2e7b135e3f53a87496f0bd705dcd1981807a70478a6ce338ede.
The same nonindexed amounts are reproduced in2026SF0079,39-15-104(a)-(b),
held wy_enrolled_2026_SF0079.pdf SHA25691bd65107011253d8093c20e807bd384c24e45501890cec5d38018078868a847.
Ordinary-taxable-retail declaration supplies nonexemption and pickup inWyoming;
special products,services,use tax and separately sourced local levies need their provisions. -/
def wySalesKnown (p : Json) (year : Nat) : Bool :=
  (year == 2025 || year == 2026)
    && TaxKernel.K.«kind».has p && TaxKernel.K.«kind».str p == "other"
    && TaxKernel.K.«region».has p && TaxKernel.K.«region».str p == "WY"
    && TaxKernel.K.«price».has p && TaxKernel.K.«price».int p >= 0
    && TaxKernel.K.«exemption».has p && TaxKernel.K.«exemption».str p == ""
    && TaxKernel.K.«usOrdinaryTaxableRetail».has p && TaxKernel.K.«usOrdinaryTaxableRetail».bool p
    && mdOnlyKeys p [TaxKernel.K.«id».name,TaxKernel.K.«kind».name,TaxKernel.K.«price».name,TaxKernel.K.«region».name,TaxKernel.K.«salesTaxState».name,TaxKernel.K.«localRateBp».name,TaxKernel.K.«exemption».name,TaxKernel.K.«usOrdinaryTaxableRetail».name]

def wySalesNotes (g : CanonGlobal) : List String :=
  (arr (g.raw.getObjValD TaxKernel.K.«purchases».name)).zipIdx.flatMap fun (p,i) =>
    if TaxKernel.K.«salesTaxState».str p != "WY" then [] else
      when (!wySalesKnown p g.year)
        s!"5112 grade C purchase {i+1}: Wyoming state sales tax underW.S.39-15-103/104 requires2025/2026 ordinary nonexempt tangible retail received withinWyoming,kind=other,region=WY,nonnegative pretax price and explicit usOrdinaryTaxableRetail=true; special goods,services,exemptions and use tax require separate rules; missing charge does not determine zero liability" ++
      when (wySalesKnown p g.year && TaxKernel.K.«localRateBp».int p != 0)
        s!"5112 grade C purchase {i+1}: Wyoming4percent state component is priced; supplied localRateBp is unresolved without a named local jurisdiction and its effective levy provision, and is excluded from the state charge; local liability is not determined as zero" ++
      when (wySalesKnown p g.year && (TaxKernel.K.«price».int p * 400) % BP != 0)
        s!"5112 grade C purchase {i+1}: Wyoming state tax before integerUSD display is {TaxKernel.K.«price».int p * 400}/10000 USD underW.S.39-15-104(a)-(b); half-up dollar display is an interface convention without a statutory transaction-rounding determination"


/-- RCW 82.08.020(1)(a), 2025 c418 section3 and 2026 c255 section101:
"six and five-tenths percent" on ordinary nonexempt tangible retail in Washington.
Official signed laws read2026-11-28, applicable to2025 and2026:
https://lawfilesext.leg.wa.gov/biennium/2025-26/Pdf/Bills/Session%20Laws/Senate/5802-S2.SL.pdf
SHA256 e28ef7b2cf1b043552c7634c9d2bda09e8f19b7e0c7ca85a00ffc4eb4fa520bf;
https://lawfilesext.leg.wa.gov/biennium/2025-26/Pdf/Bills/Session%20Laws/House/2711-S.SL.pdf
SHA256 5fe6c0d5d1e336938d828758616204fde4b37f991be7e6a59167412141c036b0.
Explicit retail declaration supplies seller-premises sale, taxable tangible
class and nonexemption. Other sales/use classes need their own facts. -/
def waSalesKnown (p : Json) (year : Nat) : Bool :=
  let date := TaxKernel.K.«date».str p
  (year == 2025 || year == 2026)
    && TaxKernel.K.«kind».has p && TaxKernel.K.«kind».str p == "other"
    && TaxKernel.K.«region».has p && TaxKernel.K.«region».str p == "WA"
    && TaxKernel.K.«exemption».has p && TaxKernel.K.«exemption».str p == ""
    && TaxKernel.K.«usOrdinaryTaxableRetail».bool p
    && (SharedFacts.getInteger (p.getObjValD TaxKernel.K.«price».name)).isSome && TaxKernel.K.«price».int p >= 0
    && TaxKernel.K.«localRateBp».int p >= 0
    && SharedFacts.validDate date && date.startsWith s!"{year}-"
    && decide (date >= "2025-07-27")
    && mdOnlyKeys p ["id","kind","price","region","salesTaxState","localRateBp",
      "exemption","usOrdinaryTaxableRetail","date"]

/-- RCW82.08.054: "rounding to a whole cent", "third decimal place is greater
than four"; apply to aggregated state/local taxes. Allocate local cents as
rounded aggregate less rounded state cents. Whole-dollar output is a convention.
https://app.leg.wa.gov/RCW/default.aspx?cite=82.08.054,2003c168sec210,
nonindexed in2025/2026,read2026-11-28 SHA256
7d4f4ab611508f37e3c684eb04e5d5bdd3032472e000f611f2a98b9655f283a4. -/
def waSalesCents (price rate : Int) : Int := divR .halfUp (price * rate) 100

def waSalesCharges (g : CanonGlobal) : List Charge :=
  (arr (g.raw.getObjValD TaxKernel.K.«purchases».name)).zipIdx.filterMap fun (p,i) =>
    if TaxKernel.K.«salesTaxState».str p != "WA" || !waSalesKnown p g.year then none else
      some (charge .salesTax "Washington state retail sales tax"
        (pos (TaxKernel.K.«price».int p)) id
        (fun b => divR .halfUp (waSalesCents b 650) 100)
        (event := s!"purchase {i+1}") (level := .state)
        (statute := s!"RCW82.08.020(1)(a);2025c418sec3;2026c255sec101;{g.year}:six and five-tenths percent state tax on declared ordinary nonexempt tangible retail received at Washington seller premises;RCW82.08.054 cent computation;integerUSD display convention"))

def waSalesNotes (g : CanonGlobal) : List String :=
  (arr (g.raw.getObjValD TaxKernel.K.«purchases».name)).zipIdx.flatMap fun (p,i) =>
    if TaxKernel.K.«salesTaxState».str p != "WA" then [] else
      when (!waSalesKnown p g.year)
        s!"5112 grade C purchase {i+1}: Washington ordinary state retail tax requires kind=other,region=WA,exemption empty,usOrdinaryTaxableRetail=true,nonnegative price and valid same-year date from2025-07-27 in2025 or2026;special classes,vehicles,services,use tax,exemptions and earlier/unread years are unresolved,with no zero-liability determination" ++
      when (waSalesKnown p g.year && waSalesCents (TaxKernel.K.«price».int p) 650 % 100 != 0)
        s!"5112 grade C purchase {i+1}: Washington state component is {waSalesCents (TaxKernel.K.«price».int p) 650} cents before integerUSD display;RCW82.08.054 requires whole cents,the interface uses half-up dollar display" ++
      when (waSalesKnown p g.year && TaxKernel.K.«localRateBp».int p > 0)
        s!"5112 grade C purchase {i+1}: Washington local component uses supplied localRateBp;place-specific local ordinance and effective rate are not determined;RCW82.08.054 aggregate tax is {waSalesCents (TaxKernel.K.«price».int p) (650 + TaxKernel.K.«localRateBp».int p)} cents before integerUSD display"

def salesOtherCharges (g : CanonGlobal) : List Charge :=
  let ksHrCharge : List Charge :=
    let p := hr g
    let lbp := pos (TaxKernel.K.«localRateBp».int p)
    if g.year == 2026 && ksSalesExtra26 p g.year then
      let price := pos (TaxKernel.K.«price».int p)
      let svc := TaxKernel.K.«serviceType».str p
      let stateCh := charge .salesTax "Sales and use tax (KS)" price id (fun b => divR .halfUp (b * 650) BP)
        (level := .state)
        (statute := if TaxKernel.K.«kind».str p == "service"
          then s!"K.S.A. 79-3603 (tax year 2026): 6.5% Kansas state sales tax on enumerated taxable service ({svc})"
          else "K.S.A. 79-3603(a),(d) and 79-3603d (tax year 2026): 6.5% Kansas state sales tax on non-qualified/prepared food (ksQualifiedFood=false)")
      let localCh :=
        if lbp > 0 then
          [charge .salesTax "Kansas local retailers sales tax (KS)" price id (fun b => divR .halfUp (b * lbp) BP)
            (level := .local)
            (statute := "K.S.A. 12-189 and 12-192 (tax year 2026): city/county local retailers sales tax at supplied destination localRateBp")]
        else []
      stateCh :: localCh
    else if g.year == 2026 && TaxKernel.K.«salesTaxState».str p == "KS" && TaxKernel.K.«price».has p && TaxKernel.K.«price».int p >= 0 && lbp > 0 then
      -- K.S.A. 12-189 (2026): city (up to 2% general + 1% special in 0.05% increments) and county (up to 1% in 0.25% increments plus statutory exceptions) retailers' sales tax; K.S.A. 79-3603 (6.5% state non-food) and K.S.A. 79-3603d(a)(3) (0% state qualified food, local tax still applies).
      let price := pos (TaxKernel.K.«price».int p)
      let stateBp : Int := if ksFoodQualified p then 0 else 650
      [charge .salesTax "Sales and use tax (KS)" price id (fun b => divR .halfUp (b * stateBp) BP)
        (level := .state)
        (statute := if ksFoodQualified p
          then "K.S.A. 79-3603d(a)(3) (tax year 2026): 0% Kansas state sales tax on qualified food"
          else "K.S.A. 79-3603(a) (tax year 2026): 6.5% Kansas state retailers sales tax on tangible personal property"),
       charge .salesTax "Kansas local retailers sales tax (KS)" price id (fun b => divR .halfUp (b * lbp) BP)
        (level := .local)
        (statute := "K.S.A. 12-189 and 12-192 (tax year 2026): destination city/county retailers sales tax at supplied localRateBp (applies to both non-food and qualified food)")]
    else []
  let sdHrCharge : List Charge :=
    if g.year == 2026 && (arr (g.raw.getObjValD TaxKernel.K.«purchases».name)).isEmpty then
      (arr ((hr g).getObjValD TaxKernel.K.«purchases».name)).zipIdx.filterMap fun (p, i) =>
        if TaxKernel.K.«salesTaxState».str p != "SD" || !sdSalesKnown p g.year then none else
        some (charge .salesTax "Retail sales tax (SD)" (pos (TaxKernel.K.«price».int p))
          (fun b => if sdSalesExempt26 p then 0 else b)
          (fun b => divR .halfUp (b * 420) BP)
          (event := s!"purchase {i + 1}")
          (level := .state)
          (statute := if sdSalesExempt26 p
            then "SDCL §§ 10-45-11, 10-45-12.1, 10-45-14, 10-45-14.7, 10-45-14.10 to 10-45-14.12 (2026): statutory South Dakota retail sales tax exemption ($0)"
            else "SDCL § 10-45-2 (2026): 4.2% retail sales tax on ordinary nonexempt tangible retail in South Dakota"))
    else []
  sdHrCharge ++ ksHrCharge ++ (arr (g.raw.getObjValD TaxKernel.K.«purchases».name)).zipIdx.filterMap fun (p, i) =>
    if !TaxKernel.K.«salesTaxState».has p then none else
    let st := TaxKernel.K.«salesTaxState».str p
    if st == "MA" || st == "NJ" then none else  -- usb1: MA in UsGlobal/MaEstate.lean, NJ in UsGlobal/NjPit.lean salesCharges
    if st == "WA" && (!waSalesKnown p g.year || TaxKernel.K.«localRateBp».int p == 0) then none else
    -- RCW82.08.020(1)(a): emit the Washington state component separately.
    -- SDCL10-45-2: keep other classes and unread years unresolved.
    if st == "SD" && !sdSalesKnown p g.year then none else
    if st == "WY" && !wySalesKnown p g.year then none else
    if st == "MS" && !msSalesKnown p g then none else
    -- Preserve the engine's unread-year charge record/notice; no Iowa rate is applied outside2025/2026.
    if st == "IA" && (g.year == 2025 || g.year == 2026) && !iaSalesKnown p g.year then none else
    if st == "OK" && (g.year == 2025 || g.year == 2026) && !okSalesKnown p g.year then none else
    if st == "LA" && (g.year == 2025 || g.year == 2026) && !laSalesKnown p g.year then none else
    if st == "KS" && (g.year == 2025 || g.year == 2026) && !ksSalesKnown p g.year then none else
    if st == "AL" && (g.year == 2025 || g.year == 2026) && !alSalesKnown p g.year then none else
    let r := (if (st == "IA" || st == "OK" || st == "LA" || st == "KS" || st == "AL") && g.year != 2025 && g.year != 2026 then 0 else stateRate st) + (if st == "WY" then 0 else if st == "TX" then min 200 (pos (TaxKernel.K.«localRateBp».int p 0)) else TaxKernel.K.«localRateBp».int p 0)
    some (charge .salesTax (if st == "WA" then "Washington local retail sales tax (input rate)" else if st == "WY" then "Wyoming state retail sales tax" else if st == "SD" then "Retail sales tax (SD)" else s!"Sales and use tax ({st})") (pos (TaxKernel.K.«price».int p)) (fun b => if salesExempt p st || (st == "IA" && g.year == 2026 && iaSalesExempt26 p) || (st == "SD" && g.year == 2026 && sdSalesExempt26 p) then 0 else b) (fun b => if st == "WA" then divR .halfUp (waSalesCents b (650 + TaxKernel.K.«localRateBp».int p) - waSalesCents b 650) 100 else if st == "WY" then divR .halfUp (b * 400) BP else if st == "SD" then divR .halfUp (b * 420) BP else if st == "MS" then divR .halfUp (b * 700) BP else if st == "AL" && (g.year == 2025 || g.year == 2026) then divR .halfUp (b * 400) BP else if st == "KS" && (g.year == 2025 || g.year == 2026) then (if ksFoodQualified p then 0 else divR .halfUp (b * 650) BP) else if st == "LA" && (g.year == 2025 || g.year == 2026) then divR .halfUp (b * 500) BP else if st == "OK" && (g.year == 2025 || g.year == 2026) then divR .halfUp (okSalesCents b) 100 else if st == "IA" && g.year == 2026 then divR .halfUp (divR .halfUp (b * r) 100) 100 else bp b r)
      (event := s!"purchase {i + 1}") (level := if st == "WA" then .local else .state)
      (statute := if st == "WA" then "RCW82.08.054:local input-rate component,rounded aggregate state/local cents less state cents;local ordinance/rate not determined" else if st == "WY" then s!"W.S.39-15-103(a)(i)(A),39-15-104(a)-(b),(f)(i)(A);{g.year}:4percent state component on ordinary nonexempt tangible retail received withinWyoming;kind=other,region=WY,explicit ordinary-retail declaration;local levies,special goods,services and use tax excluded;integerUSD display convention" else if st == "SD" then (if g.year == 2026 && sdSalesExempt26 p then "SDCL 10-45-11, 10-45-12.1, 10-45-14, 10-45-14.7, 10-45-14.10 to 10-45-14.12 (2026): statutory South Dakota retail sales tax exemption ($0)" else s!"SDCL10-45-2,SL2023ch32secs1/19,{g.year}:4.2percent retailer privilege tax on pretax gross receipts from ordinary nonexempt tangible retail inSouthDakota;SDCL10-45-22 permits price addition;municipal levies,use tax,special classes and exemptions excluded;integerUSDdisplay convention") else if st == "MS" then s!"Miss.Code27-65-17(1)(a),HB1(2025)secs3/30,{g.year}:ordinary nonexempt tangible retail inMississippi,7percentstateonly;year-only scenario representsJuly1,explicitdate from2025-07-01;kind=other,region=MS,localRateBp=0;specialclasses/exemptions/food excluded;integerUSDdisplay convention" else if st == "AL" && (g.year == 2025 || g.year == 2026) then s!"Ala.Code40-23-2(1),HB479(2023RS)Section1,HB386(2025RS)Section1,{g.year}:ordinary nonexempt tangible Alabama retail,general4percentstatecomponent,localRateBp=0;food/vehicles/machinery/specialclasses excluded;integerUSDdisplay convention" else if st == "KS" && (g.year == 2025 || g.year == 2026) then s!"K.S.A.79-3603 openingparagraph,(a),79-3603d(a)(3),(b),{g.year}: ordinary nonexempt Kansas tangible retail generalstate component6.5percent; declared qualifyingfood0percent;local/specialdistrictlevies excluded;integerUSDdisplay convention" else if st == "LA" && (g.year == 2025 || g.year == 2026) then s!"LouisianaR.S.47:302(A)(1),321(A)(1),321.1(A)(1)(a)-(b),331(A)(1),Act11(2024ThirdES)Sections2,6,{g.year}:ordinary nonexempt tangible retail inLouisiana,state-only combined5percent,localRateBp=0;integerUSD display rounding" else if st == "OK" && (g.year == 2025 || g.year == 2026) then s!"68O.S.1354(A)(1),1362(B),{g.year}:4.5percent ordinary nonexempt tangible retail withinOklahoma,declaredkind=other/region=OK,stateportion only,localRateBp=0;statutory whole-cent rounding followed by integerUSD interface display rounding" else if st == "IA" && (g.year == 2025 || g.year == 2026) then s!"IowaCode{g.year}423.2(1):6percent of ordinary nonexempt tangible personal property retail sales in Iowa; declared kind=other/region=IA, state portion only, no local-rate component or special exemption" else "Va. Code §§ 58.1-603 (4.3 % + 1 % local), 58.1-609.3 (18) (data-centre equipment, $150 million and 50 jobs); Tex. Tax Code §§ 151.051 (6.25 %), 321.101 (f) (combined local sales and use taxes at most two percent at any location; an input local rate above 2 % is read as 2 %), 151.359 (data centres, $200 million and 20 jobs), 151.1551 (agricultural registration number); O.C.G.A. §§ 48-8-30 (4 %), 48-8-3 (68.1) (data centres), 48-8-3.3 (GATE); Cal. R&TC §§ 6051, 6201 (7.25 %), 6247, 6248 (vehicles, vessels and aircraft bought outside California: use tax unless used outside it six of the first twelve months)"))

/-! ### Virginia additional sales taxes by locality (2025/2026)
Va. Code § 58.1-603.1 A-B (text of 11/30/2026): "a retail sales tax at the rate of 0.70 percent" in each county
and city of Planning Districts 8, 23 and 15; § 58.1-603.2 B: "there is hereby levied and imposed in the Historic
Triangle a retail sales tax at the rate of one percent" ("all of the City of Williamsburg and the Counties of James
City and York"); § 58.1-605.1 A: optional local school capital tax "not to exceed one percent". Both are not
levied on "food purchased for human consumption and essential personal hygiene products" (§ 58.1-611.1).
Locality lists and adopted 1 % rates: Virginia Tax, Retail Sales and Use Tax page, "Rates" (fetched 30 Nov 2026):
7 % James City County, Williamsburg, York County; 6.3 % Charlotte, Danville, Gloucester, Halifax, Henry,
Northampton, Patrick, Pittsylvania; 6 % Central Virginia, Hampton Roads, Northern Virginia.
Input: purchases[].county (or locality, else the household county) naming the Virginia county or city; a bare name
shared by a county and a city of different status (Franklin, Richmond) needs "City"/"County". -/
def vaLocNorm (s : String) : String :=
  let t := s.toLower
  if t.startsWith "city of " then String.ofList (t.toList.drop 8) ++ " city" else t

def vaInList (t : String) (bases : List String) : Bool :=
  bases.any fun b => t == b || t == b ++ " county" || t == b ++ " city"

/-- Planning District 8 (Northern Virginia), 23 (Hampton Roads) or 15 (Central Virginia). -/
def vaPd603 (t : String) : Bool :=
  vaInList t ["alexandria", "arlington", "fairfax", "falls church", "loudoun", "manassas", "manassas park", "prince william"]
  || vaInList t ["chesapeake", "hampton", "isle of wight", "newport news", "norfolk", "poquoson", "portsmouth",
       "southampton", "suffolk", "virginia beach", "james city", "williamsburg", "york"]
  || t == "franklin city" || t == "richmond city"
  || vaInList t ["charles city", "chesterfield", "goochland", "hanover", "henrico", "new kent", "powhatan"]

def vaHistoric (t : String) : Bool := vaInList t ["james city", "williamsburg", "york"]

def vaSchool605 (t : String) : Bool :=
  vaInList t ["charlotte", "danville", "gloucester", "halifax", "henry", "northampton", "patrick", "pittsylvania"]

def vaFoodOrHygiene (p : Json) : Bool :=
  let k := TaxKernel.K.«kind».str p
  k == "food" || k == "groceries" || k == "hygiene" || k == "essentialPersonalHygiene"

def vaAddCharges (g : CanonGlobal) : List Charge :=
  if !(g.year == 2025 || g.year == 2026) then [] else
  (arr (g.raw.getObjValD TaxKernel.K.«purchases».name)).zipIdx.flatMap fun (p, i) =>
    if TaxKernel.K.«salesTaxState».str p != "VA" || vaFoodOrHygiene p || salesExempt p "VA" then [] else
    let loc := vaLocNorm (if TaxKernel.K.«county».has p then TaxKernel.K.«county».str p else if TaxKernel.K.«locality».has p then TaxKernel.K.«locality».str p
      else if TaxKernel.K.«usState».str g.raw == "VA" then TaxKernel.K.«county».str g.raw else "")
    let b := pos (TaxKernel.K.«price».int p)
    let stBp : Int := (if vaPd603 loc then 70 else 0) + (if vaHistoric loc then 100 else 0)
    (if stBp == 0 then [] else
      [charge .salesTax "Virginia regional state sales tax" b id (fun x => divR .halfUp (x * stBp) BP)
        (event := s!"purchase {i + 1}") (level := .state)
        (statute := s!"Va.Code58.1-603.1(A)-(C) 0.70percent Planning Districts 8/23/15; 58.1-603.2(B) one percent Historic Triangle;{g.year};locality={loc};food/essential hygiene excluded")])
    ++ (if vaSchool605 loc then
      [charge .salesTax "Virginia local school capital sales tax" b id (fun x => divR .halfUp (x * 100) BP)
        (event := s!"purchase {i + 1}") (level := .local)
        (statute := s!"Va.Code58.1-605.1(A)(1)(a) local rate not to exceed one percent, adopted 1 percent per Virginia Tax rates page;{g.year};locality={loc}")]
      else [])

def salesCharges (g : CanonGlobal) : List Charge :=
  waSalesCharges g ++ salesOtherCharges g ++ vaAddCharges g ++ MaEstate.salesCharges g ++ NjPit.salesCharges g

/-! ## Hotel occupancy -/

def hotelCharges (g : CanonGlobal) : List Charge :=
  (arr (g.raw.getObjValD TaxKernel.K.«consumption».name)).zipIdx.filterMap fun (s, i) =>
    if !TaxKernel.K.«hotelCity».has s then none else
    let city := TaxKernel.K.«hotelCity».str s
    let price := pos (TaxKernel.K.«amount».int s)
    if city == "NYC" then
      some (charge .salesTax "Hotel occupancy taxes (New York City)" price id (fun b => bp b 1475) (event := s!"consumption {i + 1}") (level := .local)
        (statute := "N.Y. Tax Law §§ 1101 (c) (9), 1105 (e) (room remarketers: tax on the rent the occupant pays; 4 % state, 4.5 % city, 0.375 % MCTD), N.Y.C. Admin. Code § 11-2502 (5.875 %)"))
    else
      some (charge .salesTax "Transient occupancy tax (City of Los Angeles)" price (fun _ => pos (TaxKernel.K.«operatorRent».int s price)) (fun b => bp b 1400)
        (event := s!"consumption {i + 1}") (level := .local) (statute := "Los Angeles Municipal Code § 21.7.3: 14 % of the rent charged by the operator"))

/-! ## Property: California assessed value and other states -/

def pow102 : Nat → Int → Int
  | 0, x => x
  | n + 1, x => pow102 n (x + bp x 200)

/-- California assessed value of an asset (art. XIII A): the base-year value raised at most 2 % a year, reassessed on a
change in ownership (R&TC § 60; § 64 (c) more than 50 % of an entity to one acquirer; § 64 (d) cumulative transfers of
more than 50 % by the original co-owners), with the parent-child exclusion (art. XIII A § 2.1: the family home, up to the
base plus $1,044,586; before 2021 any property: `rulesBefore2021`) and the Prop 19 base transfer (R&TC § 69.6). -/
def caAssessed (a : Asset) (j : Json) : Int :=
  let v := a.value
  let base := pow102 (TaxKernel.K.«yearsSinceBase».nat j 0) (pos (TaxKernel.K.«baseYearValue».int j))
  let cio := j.getObjValD TaxKernel.K.«changeInOwnership».name
  let pct := j.getObjValD TaxKernel.K.«parentChildTransfer».name
  if TaxKernel.K.«transferredBase».has j then pos (TaxKernel.K.«transferredBase».int j) + pos (v - TaxKernel.K.«originalSaleValue».int j v)
  else if TaxKernel.K.«changeInOwnership».has j && (TaxKernel.K.«acquirerShareBp».int cio ≥ 5001 || (TaxKernel.K.«originalCoOwners».bool cio && TaxKernel.K.«cumulativeBp».int cio ≥ 5001)) then v
  else if TaxKernel.K.«parentChildTransfer».has j then
    if TaxKernel.K.«rulesBefore2021».bool pct then min v base
    else if TaxKernel.K.«familyHome».bool pct then min v (base + pos (v - (base + 1044586)))
    else v
  else min v base

def caKeys : List String := ["baseYearValue", "transferredBase", "changeInOwnership", "parentChildTransfer"]

/-- Explicit NYC tax-class and borough tag, paired with a supplied billable assessed value. -/
def nycRegion (j : Json) : Bool :=
  if TaxKernel.K.«region».str j == "US-NY-NYC" then
    ["1", "2", "3", "4"].contains (TaxKernel.K.«taxClass».str j)
  else
    match (TaxKernel.K.«region».str j).splitOn ":" with
    | ["NYC", cls, _] => ["1", "2", "3", "4"].contains cls   -- ENG9 (2026-11-26): an unknown class keeps the general levy
    | ["NYC", cls] => ["1", "2", "3", "4"].contains cls      -- usbaws2 (2026-11-30): class without borough tag; the class rate does not vary by borough
    | _ => false

/-- uso31 (2026-12-04): New York non-NYC real property taxes (N.Y. Real Prop. Tax Law art. 3, art. 13)
and STAR school property tax exemption (N.Y. Real Prop. Tax Law § 425), tax year 2026 / 2026-2027 school year.
Official sources (NYS Dept. of Taxation and Finance, www.tax.ny.gov, fetched 2026-12-04):
- STAR base amounts & formula: https://www.tax.ny.gov/pit/property/star/starcalculation.htm (Updated Apr 28, 2026,
  SHA256 089d1f796ddfbb111e6f196be848f9ec69649f392260aad279c86016fbefa84b):
  "For the 2026-2027 school year, the Enhanced STAR base amount is $88,500 and the Basic STAR base amount is $30,000."
  Formula: base x prior-year equalization rate x sales price differential factor, rounded to nearest $10
  (Assessor Manual Vol. 4 RPTL § 425, sec425.htm, SHA256 01018c25b59450bc12149c1fd3617219c1929177ec3f586040aac864f582c51c);
  applied only to school district levy (excluding library levy), after all other exemptions, savings capped by
  maxStarSavings when supplied.
- STAR eligibility & 2026 income limits: https://www.tax.ny.gov/pit/property/star/eligibility.htm (Updated Oct 27, 2026,
  SHA256 3d51655b4c852eb1e9854868e7af0aef3a63cb2d98fbc826e441a8829b47e53b):
  Basic STAR exemption: "$250,000 or less for the STAR exemption";
  Enhanced STAR: "For 2026 benefits: $110,750 or less", age >= 65 as of Dec 31 (or surviving spouse >= 62).
  Seniors over $110,750 but <= $250,000 remain eligible for Basic STAR.
- Non-NYC property tax formula: https://www.tax.ny.gov/pit/property/learn/proptaxcalc.htm
  (SHA256 57784e7e7d985185fee133144d7d63f9bbb863a7ba8001b9291637d7b5a9bf28):
  "Taxes owed = taxable assessment x property tax rate per thousand";
  separate non-school (county/city/town/village/special/library) and school district levies (proptaxbill.htm,
  SHA256 a58cb8b9602734c8e8bcedbeb6626be3b2c6720d7e1d07d88f07693d144cb506).
Guarded to g.year == 2026, usState == "NY", non-NYC, and explicit property/rate inputs. -/
def nyNonNycPropertyCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := hr g
  if TaxKernel.K.«usState».str h != "NY" then [] else
  if nycRegion h then [] else
  let cty := (TaxKernel.K.«county».str h).toLower
  let isNycCounty := ["new york", "kings", "queens", "bronx", "richmond", "manhattan", "brooklyn", "staten island", "nyc"].contains cty
  if isNycCounty then [] else
  let rate100k (k100k k1000 : String) : Int :=
    if has h k100k then pos (intField h k100k)
    else if has h k1000 then pos (intField h k1000) * 100
    else 0
  let schRate := rate100k "schoolRatePer100k" "schoolRatePer1000"
  let ctyRate := rate100k "countyRatePer100k" "countyRatePer1000"
  let munRate := rate100k "municipalRatePer100k" "municipalRatePer1000"
    + rate100k "townRatePer100k" "townRatePer1000"
    + rate100k "cityRatePer100k" "cityRatePer1000"
  let vilRate := rate100k "villageRatePer100k" "villageRatePer1000"
  let spcRate := rate100k "specialDistrictRatePer100k" "specialDistrictRatePer1000"
  let libRate := rate100k "libraryRatePer100k" "libraryRatePer1000"
  let genRate :=
    if ctyRate + munRate + vilRate + spcRate + libRate > 0 then
      ctyRate + munRate + vilRate + spcRate + libRate
    else if schRate == 0 then
      rate100k "taxRatePer100k" "taxRatePer1000" + (if TaxKernel.K.«millage».has h then pos (TaxKernel.K.«millage».int h) * 100 else 0)
    else 0
  if schRate == 0 && genRate == 0 then [] else
  let eqBp := if TaxKernel.K.«equalizationRateBp».has h then pos (TaxKernel.K.«equalizationRateBp».int h) else 10000
  let assessed : Int :=
    if TaxKernel.K.«assessedValue».has h then pos (TaxKernel.K.«assessedValue».int h)
    else if TaxKernel.K.«assessmentValue».has h then pos (TaxKernel.K.«assessmentValue».int h)
    else if TaxKernel.K.«marketValue».has h then divR .halfUp (pos (TaxKernel.K.«marketValue».int h) * eqBp) 10000
    else 0
  if assessed <= 0 then [] else
  let otherEx := pos (TaxKernel.K.«otherExemptions».int h)
  let baseTaxable := pos (assessed - otherEx)
  let starRequested := TaxKernel.K.«starExemption».bool h
  let isHomeowner := if TaxKernel.K.«homeowner».has h then TaxKernel.K.«homeowner».bool h else true
  let isPrimary := if TaxKernel.K.«primaryResidence».has h then TaxKernel.K.«primaryResidence».bool h else true
  let isPre2015 := if TaxKernel.K.«pre2015Star».has h then TaxKernel.K.«pre2015Star».bool h else true
  let starInc : Int :=
    if TaxKernel.K.«starIncome».has h then pos (TaxKernel.K.«starIncome».int h)
    else if TaxKernel.K.«income».has h then pos (TaxKernel.K.«income».int h)
    else gross g
  let maxAdultAge : Int := g.household.adults.foldl (fun acc a => max acc a.age) 0
  let ownerAge : Int := if TaxKernel.K.«ownerAge».has h then pos (TaxKernel.K.«ownerAge».int h) else maxAdultAge
  let seniorQual := ownerAge >= 65 || TaxKernel.K.«enhancedStar».bool h || (TaxKernel.K.«survivingSpouse».bool h && ownerAge >= 62)
  let starBase : Int :=
    if !(starRequested && isHomeowner && isPrimary && isPre2015) then 0
    else if seniorQual && starInc <= 110750 then 88500
    else if starInc <= 250000 then 30000
    else 0
  let spdfBp := if TaxKernel.K.«salesPriceDiffBp».has h then pos (TaxKernel.K.«salesPriceDiffBp».int h) else 10000
  let rawStar := divR .halfUp (starBase * eqBp * spdfBp) 100000000
  let starEx := min baseTaxable (divR .halfUp rawStar 10 * 10)
  let starKind :=
    if starBase == 88500 then "Enhanced STAR ($88,500 base)"
    else if starBase == 30000 then "Basic STAR ($30,000 base)"
    else "none"
  let genCharges : List Charge :=
    if genRate <= 0 then [] else
    let genTax := divR .halfUp (baseTaxable * genRate) 100000
    [charge .propertyRecurrent "New York non-NYC real property tax (county/municipal/village/special/library)"
      assessed (fun _ => baseTaxable) (fun _ => genTax) (level := .local)
      (statute := s!"N.Y. Real Prop. Tax Law art. 3 (2026): non-NYC taxable assessment {baseTaxable} x combined non-school rate {genRate}/100,000 = {genTax} (STAR does not apply to non-school or library levies)")]
  let schCharges : List Charge :=
    if schRate <= 0 then [] else
    let grossSch := divR .halfUp (baseTaxable * schRate) 100000
    let rawSavings := divR .halfUp (starEx * schRate) 100000
    let savings :=
      if TaxKernel.K.«maxStarSavings».has h then min rawSavings (pos (TaxKernel.K.«maxStarSavings».int h))
      else rawSavings
    let netSch := pos (grossSch - savings)
    let schTaxable := pos (baseTaxable - starEx)
    [charge .propertyRecurrent "New York non-NYC school district real property tax"
      assessed (fun _ => schTaxable) (fun _ => netSch) (level := .local)
      (statute := s!"N.Y. Real Prop. Tax Law art. 13 & § 425 (2026-27): school levy on taxable assessment {baseTaxable} at rate {schRate}/100,000 (gross {grossSch}); {starKind} exemption {starEx} (savings {savings}) -> net {netSch}")]
  genCharges ++ schCharges

def forCaProperty (g : CanonGlobal) : CanonGlobal :=
  let js := arr (g.raw.getObjValD TaxKernel.K.«assets».name)
  if js.length != g.assets.length || !(js.any fun j => TaxKernel.K.«propertyState».has j || caKeys.any (has j ·) || nycRegion j) then g else
  { g with assets := ((g.assets.zip js).filter (fun (_, j) => !TaxKernel.K.«propertyState».has j && !nycRegion j)).map fun (a, j) =>
      if caKeys.any (has j ·) then { a with assessed := caAssessed a j } else a }

/-- S.C.Const.art.X Section1(8)(B): "year 6 and after ... 6.00" percent
of fair market value; S.C.Code12-37-2640: "assessed value is fifty dollars"
for model years fifteen or more before the tax year, otherwise "must not be
less than fifty dollars". Rules in force for2025 and2026.
Official Constitution https://www.scstatehouse.gov/scconstitution/A10.pdf
retrieved2026-11-28, SHA256692a37c2be107eb68a0051732f82dd55d7b9629c88cb678741f0b1b7d3f704d8;
Code https://www.scstatehouse.gov/code/t12c037, current read2026-11-28,
SHA2565f1c2d575f8de866a23aaf9da8df05ebb7d6160ebbef888792d15335ae25edf9.
Appraised value is supplied under12-37-2680; no valuation guide inferred. -/
def scPassengerAssessed (value ageYears : Int) : Int :=
  if ageYears >= 15 then 50 else max 50 (bp (pos value) 600)

def scHorryVehicle (j : Json) : Bool :=
  TaxKernel.K.«kind».str j == "vehicle" && TaxKernel.K.«region».str j == "SC-Horry-100"
    && TaxKernel.K.«vehicleKind».str j == "car"

/-- uso84 (2026-12-04): South Carolina 2026 vehicle assessment ratio & valuation helper.
Official sources (https://www.scstatehouse.gov/scconst/A10.php, https://www.scstatehouse.gov/code/t12c037.php):
- S.C. Const. art. X § 1(8)(B)(1): personal passenger motor vehicles and pickup trucks assessed at 6.00% FMV;
  art. X § 1(8)(A): all other personal property assessed at 10.5% FMV.
- S.C. Code § 12-37-2640: model year >= 15 years prior to tax year -> $50 assessed value; < 15 years -> >= $50 min.
- S.C. Code § 12-37-2645: private passenger motor vehicle includes pickup trucks <= 9,000 lb empty & <= 11,000 lb gross
  and motorcycles.
- S.C. Code § 12-37-224(A): qualifying motor home / travel trailer with deductible residential mortgage interest is a
  primary (4%, § 12-43-220(c)(1)) or secondary (6%, § 12-43-220(e)) residence. -/
def scVehicleAssessed (j : Json) (year : Nat) (v : Int) (defaultCar : Bool) : Option (Int × Bool) :=
  let vk0 := (TaxKernel.K.«vehicleKind».str j).toLower
  let vk := if vk0.isEmpty && defaultCar then "car" else vk0
  let age := if TaxKernel.K.«usScVehicleAgeYears».has j then TaxKernel.K.«usScVehicleAgeYears».int j
    else if TaxKernel.K.«vehicleModelYear».has j then (Int.ofNat year) - TaxKernel.K.«vehicleModelYear».int j else 0
  let exempt := TaxKernel.K.«usScVehicleExempt».bool j
  match vk with
  | "car" | "passenger" | "motorcycle" =>
    some (if exempt then 0 else scPassengerAssessed v age, false)
  | "pickup" =>
    let heavy := TaxKernel.K.«emptyWeightLb».int j > 9000 || TaxKernel.K.«grossWeightLbs».int j > 11000
    let a := if exempt then 0 else if heavy then divR .halfUp (pos v * 1050) 10000 else scPassengerAssessed v age
    some (a, false)
  | "motorhome" | "rv" | "camper" | "traveltrailer" =>
    let rc0 := (TaxKernel.K.«motorHomeResidence».str j).toLower
    let rc := if rc0.isEmpty then (TaxKernel.K.«residenceClass».str j).toLower else rc0
    if rc == "primary" then some (if exempt then 0 else divR .halfUp (pos v * 400) 10000, true)
    else if rc == "secondary" then some (if exempt then 0 else divR .halfUp (pos v * 600) 10000, false)
    else some (if exempt then 0 else divR .halfUp (pos v * 1050) 10000, false)
  | "commercial" | "truck" | "heavytruck" | "nonpassenger" | "other" =>
    some (if exempt then 0 else divR .halfUp (pos v * 1050) 10000, false)
  | _ => none

def scHorryVehicleCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := hr g
  let isScHh := TaxKernel.K.«usState».str h == "SC"
  let scAssets := if TaxKernel.K.«assets».has g.raw then arr (g.raw.getObjValD TaxKernel.K.«assets».name) else arr ((hr g).getObjValD TaxKernel.K.«assets».name)
  let assetCharges := (scAssets.zipIdx.filterMap fun (j, i) =>
    if TaxKernel.K.«kind».str j != "vehicle" || !TaxKernel.K.«marketValue».has j || TaxKernel.K.«marketValue».int j <= 0 then none else
    let reg := TaxKernel.K.«region».str j
    let v := TaxKernel.K.«marketValue».int j
    let ev := s!"asset {i + 1}"
    if reg == "SC-Horry-100" then
      let m := TaxKernel.K.«months».int j
      if m < 1 || m > 12 then none else
      if TaxKernel.K.«vehicleKind».str j == "car" && m == 12 then
        let age := if TaxKernel.K.«usScVehicleAgeYears».has j then TaxKernel.K.«usScVehicleAgeYears».int j
          else if TaxKernel.K.«vehicleModelYear».has j then (Int.ofNat g.year) - TaxKernel.K.«vehicleModelYear».int j else 0
        let assessed := if TaxKernel.K.«usScVehicleExempt».bool j then 0 else scPassengerAssessed v age
        some [
          charge .propertyRecurrent "Horry County passenger vehicle property tax" v
            (fun _ => assessed) (fun b => divR .halfUp (b * 521) 10000)
            (event := ev) (level := .local)
            (statute := "S.C.Const.art.X1(8)(B);S.C.Code12-37-2640,-2645,-2680;HorryCountyFY2025-26FinancialPlanp417: Total Levy for County Purposes 52.1 Mills;preceding regular tax year millage for2026 vehicle licences;county component only"),
          charge .propertyRecurrent "Horry County school passenger vehicle property tax" v
            (fun _ => assessed) (fun b => divR .halfUp (b * 1191) 10000)
            (event := ev) (level := .local)
            (statute := "S.C.Const.art.X1(8)(B);S.C.Code12-37-2640,-2645,-2680;HorryCountyFY2025-26FinancialPlanp417: Total Levy for School Purposes 119.1 Mil;preceding regular tax year millage for2026 vehicle licences;school component only")]
      else
        -- uso84 (2026-12-04): Horry 2026 partial-year (<12 mo, S.C. Code §§ 12-37-2620, 12-37-2725) &
        -- pickups/motorcycles/motor homes/non-passenger vehicles (§§ 12-37-2645, 12-37-224(A); art. X § 1(8)(A)-(B)).
        match scVehicleAssessed j g.year v false with
        | none => none
        | some (assessed, isPrimaryMh) =>
          let schoolMills10 : Int := if isPrimaryMh then 100 else 1191
          some [
            charge .propertyRecurrent "Horry County vehicle property tax" v
              (fun _ => assessed) (fun b => divR .halfUp (b * 521 * m) (10000 * 12))
              (event := ev) (level := .local)
              (statute := "S.C. Const. art. X § 1(8)(A)-(B); S.C. Code §§ 12-37-2620, 12-37-2640, 12-37-2645, 12-37-2680, 12-37-2725, 12-37-224(A); Horry County FY2025-26 Financial Plan p. 417 (52.1 county mills, prorated months/12)"),
            charge .propertyRecurrent "Horry County school vehicle property tax" v
              (fun _ => assessed) (fun b => divR .halfUp (b * schoolMills10 * m) (10000 * 12))
              (event := ev) (level := .local)
              (statute := "S.C. Const. art. X § 1(8)(A)-(B); S.C. Code §§ 12-37-2620, 12-37-2640, 12-37-2645, 12-37-2680, 12-37-2725, 12-37-224(A), 12-37-220(B)(47)(a); Horry County FY2025-26 Financial Plan p. 417 (119.1 school mills, 10.0 net on 4% primary residence motor home, prorated months/12)")]
    else if (reg.startsWith "SC-" || reg == "SC" || isScHh)
        && (TaxKernel.K.«millage10».has j || TaxKernel.K.«millage».has j) then
      -- uso84 (2026-12-04): Statewide 2026 non-Horry SC vehicle property tax with supplied prior-year local millage
      -- (S.C. Const. art. X § 1(8)(A)-(B); S.C. Code §§ 12-37-2620, 12-37-2640, 12-37-2645, 12-37-2680, 12-37-224(A)).
      let m := if TaxKernel.K.«months».has j then TaxKernel.K.«months».int j else 12
      if m < 1 || m > 12 then none else
      let mills10 := if TaxKernel.K.«millage10».has j then pos (TaxKernel.K.«millage10».int j) else pos (TaxKernel.K.«millage».int j) * 10
      if mills10 <= 0 then none else
      match scVehicleAssessed j g.year v true with
      | none => none
      | some (assessed, _) =>
        some [
          charge .propertyRecurrent "South Carolina vehicle property tax" v
            (fun _ => assessed) (fun b => divR .halfUp (b * mills10 * m) (10000 * 12))
            (event := ev) (level := .local)
            (statute := "S.C. Const. art. X § 1(8)(A)-(B); S.C. Code §§ 12-37-2620, 12-37-2640, 12-37-2645, 12-37-2680, 12-37-224(A): 6% passenger/pickup/motorcycle ($50 min / flat $50 >=15 yrs), 4%/6% qualifying motor home, 10.5% other; prorated months/12 times prior-year local millage")]
    else none).flatten
  let hhVehCharges : List Charge :=
    if !isScHh || TaxKernel.K.«vehicleValue».int h <= 0 || (!TaxKernel.K.«millage10».has h && !TaxKernel.K.«millage».has h) then [] else
    let v := TaxKernel.K.«vehicleValue».int h
    let m := if TaxKernel.K.«months».has h then TaxKernel.K.«months».int h else 12
    let mills10 := if TaxKernel.K.«millage10».has h then pos (TaxKernel.K.«millage10».int h) else pos (TaxKernel.K.«millage».int h) * 10
    if m < 1 || m > 12 || mills10 <= 0 then [] else
    match scVehicleAssessed h g.year v true with
    | none => []
    | some (assessed, _) =>
      [charge .propertyRecurrent "South Carolina vehicle property tax" v
        (fun _ => assessed) (fun b => divR .halfUp (b * mills10 * m) (10000 * 12))
        (event := "household") (level := .local)
        (statute := "S.C. Const. art. X § 1(8)(A)-(B); S.C. Code §§ 12-37-2620, 12-37-2640, 12-37-2645, 12-37-2680, 12-37-224(A): 6% passenger/pickup/motorcycle ($50 min / flat $50 >=15 yrs), 4%/6% qualifying motor home, 10.5% other; prorated months/12 times prior-year local millage")]
  assetCharges ++ hhVehCharges

/-- uso84 (2026-12-04): South Carolina 2026 local business license, accommodations, and hospitality taxes.
Official sources (fetched 2026-12-04):
- S.C. Code §§ 6-1-315(A), 6-1-400(A)(1), 6-1-520(A), 6-1-540, 6-1-720(A), 6-1-740
  (https://www.scstatehouse.gov/code/t06c001.php): optional local business license tax; optional local accommodations
  tax up to 3% (county cap 1.5% in municipality without consent); optional local hospitality tax up to 2% (county cap
  1% in municipality without consent).
- Horry County Business License Rate Schedule effective Jan. 1, 2024
  (https://www.horrycountysc.gov/media/gjnntcw1/2024-rate-schedule.pdf): Classes 1-7 minimum fee ($30-$60 for $0-$50k)
  plus rate per $1,000 ($1.07-$1.43) rounded to nearest thousand; 200% nonresident multiplier; declining rates over $1M
  (100%/90%/80%/70%/60%/30%/15%).
- Horry County Hospitality Fee (https://www.horrycountysc.gov/departments/treasurer/hospitality-fee/): unincorporated
  3% transient accommodations, 2.5% food/beverages (grandfathered); inside city limits 1.5% both. -/
def scHorryBusinessLicenseSchedule (cls : Int) : Int × Int :=
  match cls with
  | 1 => (30, 107)
  | 2 => (35, 112)
  | 3 => (40, 119)
  | 4 => (45, 125)
  | 5 => (50, 131)
  | 6 => (55, 137)
  | 7 => (60, 143)
  | _ => (30, 107)

def scLocalBusinessCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let src := if g.entity == .company then co g else hr g
  let isSc := TaxKernel.K.«usState».str src == "SC" || (TaxKernel.K.«region».str src).startsWith "SC-"
  if !isSc then [] else
  let isHorry := (TaxKernel.K.«county».str src).toLower == "horry" || (TaxKernel.K.«region».str src).startsWith "SC-Horry"
  let inCity := TaxKernel.K.«inMunicipality».bool src || TaxKernel.K.«insideCityLimits».bool src
  let countyLevy := TaxKernel.K.«countyLevy».bool src
  let muniConsent := TaxKernel.K.«municipalConsent».bool src
  let ev := if g.entity == .company then "company" else "household"
  let blCharges : List Charge :=
    let gr := TaxKernel.K.«grossReceipts».int src
    let wantBl := isHorry || TaxKernel.K.«businessLicenseClass».has src || TaxKernel.K.«businessLicenseRateCentsPer1000».has src
      || TaxKernel.K.«businessLicenseMinFee».has src || TaxKernel.K.«scBusinessLicense».bool src
    if gr <= 0 || !wantBl then [] else
    let cls := if TaxKernel.K.«businessLicenseClass».has src then TaxKernel.K.«businessLicenseClass».int src else 1
    let (schedMin, schedRate) := scHorryBusinessLicenseSchedule cls
    let minDollars := if TaxKernel.K.«businessLicenseMinFee».has src then pos (TaxKernel.K.«businessLicenseMinFee».int src) else schedMin
    let rateCents := if TaxKernel.K.«businessLicenseRateCentsPer1000».has src then pos (TaxKernel.K.«businessLicenseRateCentsPer1000».int src) else schedRate
    let mult : Int := if TaxKernel.K.«nonresident».bool src then 2 else 1
    let grK := divR .halfUp gr 1000
    let feeCents : Int :=
      if grK <= 50 then minDollars * 100 * mult
      else
        let t1 := min grK 1000 - 50
        let t2 := pos (min grK 2000 - 1000)
        let t3 := pos (min grK 3000 - 2000)
        let t4 := pos (min grK 4000 - 3000)
        let t5 := pos (min grK 5000 - 4000)
        let t6 := pos (min grK 50000 - 5000)
        let t7 := pos (grK - 50000)
        let weightedK100 := t1 * 100 + t2 * 90 + t3 * 80 + t4 * 70 + t5 * 60 + t6 * 30 + t7 * 15
        minDollars * 100 * mult + divR .halfUp (weightedK100 * rateCents * mult) 100
    let feeUsd := divR .halfUp feeCents 100
    [charge .other (if isHorry then "Horry County local business license tax" else "South Carolina local business license tax")
      gr id (fun _ => feeUsd) (event := ev) (level := .local)
      (statute := "S.C. Code §§ 6-1-315(A), 6-1-400(A)(1); Horry County Business License Rate Schedule eff. Jan. 1, 2024 (Classes 1-7 min $30-$60 on $0-$50k + $1.07-$1.43/$1,000, declining >$1M, 200% nonresident)")]
  let accCharges : List Charge :=
    let acc := TaxKernel.K.«accommodationsReceipts».int src
    if acc <= 0 then [] else
    let capBp : Int := if inCity && countyLevy && !muniConsent then 150 else 300
    let rateBp : Int :=
      if TaxKernel.K.«accommodationsRateBp».has src then min (pos (TaxKernel.K.«accommodationsRateBp».int src)) capBp
      else if isHorry then (if inCity then 150 else 300)
      else capBp
    [charge .other "South Carolina local accommodations tax" acc id
      (fun b => divR .halfUp (b * rateBp) 10000) (event := ev) (level := .local)
      (statute := "S.C. Code §§ 6-1-520(A), 6-1-540 (local accommodations tax up to 3%, county cap 1.5% in municipality without consent); Horry County Hospitality Fee (3% unincorporated / 1.5% municipal)")]
  let hospCharges : List Charge :=
    let hosp := pos (TaxKernel.K.«hospitalityReceipts».int src) + pos (TaxKernel.K.«preparedMealsReceipts».int src)
    if hosp <= 0 then [] else
    let capBp : Int :=
      if isHorry then (if inCity then 150 else 250)
      else if inCity && countyLevy && !muniConsent then 100 else 200
    let rateBp : Int :=
      if TaxKernel.K.«hospitalityRateBp».has src then min (pos (TaxKernel.K.«hospitalityRateBp».int src)) capBp
      else capBp
    [charge .other "South Carolina local hospitality tax" hosp id
      (fun b => divR .halfUp (b * rateBp) 10000) (event := ev) (level := .local)
      (statute := "S.C. Code §§ 6-1-720(A), 6-1-740 (local hospitality tax up to 2%, county cap 1% in municipality without consent); Horry County Hospitality Fee (2.5% unincorporated / 1.5% municipal)")]
  blCharges ++ accCharges ++ hospCharges
/-- Horry County real and business personal property tax for tax year 2026.
S.C. Code §§ 12-43-220(a)(1),(c)(1),(d)(1)-(2),(e),(f) (assessment ratios 4%, 6%, 10.5%),
12-37-220(B)(47)(a) (owner-occupied primary residence school operating credit),
12-37-250(A)(1) ($50,000 homestead exemption for age 65+/disabled/blind on legal residence),
and Horry County FY2025-26 Financial Plan p. 417 (County 52.1 mills; School 119.1 mills gross,
10.0 mills net on primary residence; municipal and special district millages). -/
def scHorryPropRatioBp (propType : String) : Int :=
  match propType.toLower with
  | "primaryresidence" | "legalresidence" | "agprivate" => 400
  | "otherreal" | "secondhome" | "commercialreal" | "agcorporate" => 600
  | "bpp" | "businesspersonalproperty" | "manufacturing" | "utility" => 1050
  | _ => 0

def scHorryMuniMills10 (muni : String) (isPrimary : Bool) : Int :=
  match muni.toLower with
  | "atlantic beach" | "atlanticbeach" => 820
  | "aynor" => 658
  | "briarcliffe" | "briarcliffe acres" | "briarcliffeacres" => 450
  | "conway" => 981
  | "loris" => 1080
  | "myrtle beach" | "myrtlebeach" => if isPrimary then 234 else 834
  | "north myrtle beach" | "northmyrtlebeach" => 450
  | "surfside beach" | "surfsidebeach" => 430
  | _ => 0

def scHorryDistrictMills10 (d : String) : Int :=
  match d.toLower with
  | "arcadianshores" | "arcadian shores" => 277
  | "buckcreek" | "buck creek" => 28
  | "cartwheel" => 28
  | "countyfire" | "county fire" => 202
  | "fireapparatus" | "fire apparatus" => 15
  | "crabtree" | "crab tree" => 27
  | "gapwayswamp" | "gapway swamp" => 26
  | "mtgilead" | "mt gilead" | "mt. gilead" => 272
  | "murrellsinlet" | "murrells inlet" => 280
  | "simpsoncreek" | "simpson creek" => 24
  | "toddswamp" | "todd swamp" => 26
  | "wastemanagement" | "waste management" => 81
  | "legendsdrive" | "legends drive" => 115
  | "eagletrace" | "eagle trace" => 3000
  | _ => 0

def scHorryPropChargesOne (src : Json) (ev : String) : List Charge :=
  let pt := TaxKernel.K.«propertyType».str src
  let ratioBp := scHorryPropRatioBp pt
  let v := TaxKernel.K.«marketValue».int src
  if ratioBp == 0 || v <= 0 then [] else
  let isPrimary := pt.toLower == "primaryresidence" || pt.toLower == "legalresidence"
  let hasHomestead := isPrimary && (TaxKernel.K.«homesteadExemption@flag».bool src || TaxKernel.K.«homestead65».bool src || TaxKernel.K.«disabled».bool src || TaxKernel.K.«blind».bool src)
  let taxableFmv := if hasHomestead then pos (v - 50000) else v
  let assessed := divR .halfUp (taxableFmv * ratioBp) 10000
  let schoolMills10 := if isPrimary then 100 else 1191
  let muni := TaxKernel.K.«municipality».str src
  let muniMills10 := scHorryMuniMills10 muni isPrimary
  let dists := (arr (src.getObjValD TaxKernel.K.«specialDistricts».name)).filterMap (fun j => j.getStr?.toOption)
  let distMills10 := dists.foldl (fun acc d => acc + scHorryDistrictMills10 d) 0
  [ charge .propertyRecurrent "Horry County property tax" v
      (fun _ => assessed) (fun b => divR .halfUp (b * 521) 10000)
      (event := ev) (level := .local)
      (statute := "S.C. Code §§ 12-43-220, 12-37-250(A)(1); Horry County FY2025-26 Financial Plan p. 417: Total Levy for County Purposes 52.1 mills"),
    charge .propertyRecurrent "Horry County school property tax" v
      (fun _ => assessed) (fun b => divR .halfUp (b * schoolMills10) 10000)
      (event := ev) (level := .local)
      (statute := "S.C. Code §§ 12-43-220, 12-37-220(B)(47)(a); Horry County FY2025-26 Financial Plan p. 417: School 119.1 mills gross (10.0 mills net on owner-occupied primary residence)") ]
  ++ (if muniMills10 > 0 then
      [charge .propertyRecurrent s!"Horry County municipal property tax ({muni})" v
        (fun _ => assessed) (fun b => divR .halfUp (b * muniMills10) 10000)
        (event := ev) (level := .local)
        (statute := s!"Horry County FY2025-26 Financial Plan p. 417: municipal levy for {muni}")]
    else [])
  ++ (if distMills10 > 0 then
      [charge .propertyRecurrent "Horry County special district property tax" v
        (fun _ => assessed) (fun b => divR .halfUp (b * distMills10) 10000)
        (event := ev) (level := .local)
        (statute := "Horry County FY2025-26 Financial Plan p. 417: special tax district millage")]
    else [])

/-- South Carolina 2026 statewide property tax rules for (1) watercraft and outboard motors and
(2) residential legal-residence homestead & Act 388 school-operating exemptions.
Official sources (2026-12-04):
- S.C. Code §§ 12-37-3210 to 12-37-3230, 12-37-220(B)(38)(a)-(b), 12-37-224(B)(1), 12-37-250(A)(1),
  12-37-220(B)(47)(a) (https://www.scstatehouse.gov/code/t12c037.php);
- S.C. Code §§ 12-43-220(c)(1), (e), (f) (https://www.scstatehouse.gov/code/t12c043.php);
- 2026 Act No. 109 (H.3858, signed March 30, 2026, SECTION 19: effective Jan. 1, 2027, so in tax year
  2026 boats and outboard motors remain separately assessed and § 12-37-220(B)(38) remains in force);
- Millage default when no local millage is supplied: Horry County FY2025-26 Financial Plan p. 417
  (county 52.1 mills; school 119.1 mills gross = 109.1 operating + 10.0 debt service). -/
def scStatePropertyCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := hr g
  if TaxKernel.K.«usState».str h != "SC" then [] else
  let ak := (TaxKernel.K.«assetKind».str h).toLower
  let watercraftCharges : List Charge :=
    if !(ak == "watercraft" || ak == "boat" || ak == "outboardmotor")
        || TaxKernel.K.«propertyType».has h || TaxKernel.K.«marketValue».int h <= 0 then [] else
    let mv := TaxKernel.K.«marketValue».int h
    let resClass := (TaxKernel.K.«watercraftResidence».str h).toLower
    let isPrimaryBoat := resClass == "primary"
    let isResBoat := isPrimaryBoat || resClass == "secondary"
    -- § 12-43-220(f): 10.5% ordinary watercraft/motors, 5% commercial fishing/tug/pilot boats;
    -- § 12-37-224(B)(1) & § 12-43-220(c)(1),(e): 4% primary residence boat, 6% secondary residence boat.
    let ratioBp : Int :=
      if isPrimaryBoat then 400
      else if resClass == "secondary" then 600
      else if TaxKernel.K.«commercialFishingBoat».bool h then 500
      else 1050
    -- § 12-37-220(B)(38)(b): county optional 42.75% FMV exemption (ineligible for § 12-37-224 residence boats).
    let countyEx4275 := !isResBoat && (TaxKernel.K.«countyWatercraftExemption».bool h || TaxKernel.K.«scWatercraftExemption4275».bool h)
    let taxableFmv := if countyEx4275 then divR .halfUp (mv * 5725) 10000 else mv
    let rawAssessed := divR .halfUp (taxableFmv * ratioBp) 10000
    -- § 12-37-220(B)(38)(a): watercraft and motors with assessment <= $50 are exempt (not § 12-37-224 boats).
    let assessed := if !isResBoat && rawAssessed <= 50 then 0 else rawAssessed
    let defaultMills10 : Int := if isPrimaryBoat then 621 else 1712
    let mills10 : Int :=
      if TaxKernel.K.«millage10».has h then pos (TaxKernel.K.«millage10».int h)
      else if TaxKernel.K.«millage».has h then pos (TaxKernel.K.«millage».int h) * 10
      else defaultMills10
    [charge .propertyRecurrent "South Carolina watercraft property tax" mv
      (fun _ => assessed) (fun b => divR .halfUp (b * mills10) 10000)
      (event := "household") (level := .local)
      (statute := "S.C. Code §§ 12-37-3210 to 12-37-3230, 12-37-220(B)(38)(a)-(b), 12-37-224(B)(1), 12-43-220(c)(1),(e),(f); 2026 Act No. 109 Sec. 19 (eff. Jan. 1, 2027)")]
  let homeCharges : List Charge :=
    if TaxKernel.K.«homeValue».int h <= 0 then [] else
    let hv := TaxKernel.K.«homeValue».int h
    let isPrimary := TaxKernel.K.«ownerOccupied».bool h true
    -- § 12-43-220(c)(1): 4% legal residence; § 12-43-220(e): 6% all other real property.
    let ratioBp : Int := if isPrimary then 400 else 600
    let age : Int :=
      if TaxKernel.K.«age».has h then TaxKernel.K.«age».int h
      else ((g.household.adults.head?.map (fun a => (a.age : Int))).getD 45)
    -- § 12-37-250(A)(1): single non-stacking $50,000 FMV homestead exemption (age 65+, disabled, or blind; >=1 yr SC resident).
    let res1Yr := TaxKernel.K.«scResidentOneYear».bool h true
    let hasHomestead := isPrimary && res1Yr &&
      (age >= 65 || TaxKernel.K.«disabled».bool h || TaxKernel.K.«blind».bool h || TaxKernel.K.«homesteadExemption@flag».bool h)
    let taxableFmv := if hasHomestead then pos (hv - 50000) else hv
    let assessed := divR .halfUp (taxableFmv * ratioBp) 10000
    let countyMills10 : Int :=
      if TaxKernel.K.«countyMillage10».has h then pos (TaxKernel.K.«countyMillage10».int h)
      else if TaxKernel.K.«countyMillage».has h then pos (TaxKernel.K.«countyMillage».int h) * 10
      else 521
    let schoolOpMills10 : Int :=
      if TaxKernel.K.«schoolOperatingMillage10».has h then pos (TaxKernel.K.«schoolOperatingMillage10».int h)
      else if TaxKernel.K.«schoolOperatingMillage».has h then pos (TaxKernel.K.«schoolOperatingMillage».int h) * 10
      else 1091
    let schoolDebtMills10 : Int :=
      if TaxKernel.K.«schoolDebtMillage10».has h then pos (TaxKernel.K.«schoolDebtMillage10».int h)
      else if TaxKernel.K.«schoolDebtMillage».has h then pos (TaxKernel.K.«schoolDebtMillage».int h) * 10
      else 100
    -- § 12-37-220(B)(47)(a) (Act 388): 100% exempt from school operating millage for 4% owner-occupied residence; debt millage remains.
    let schoolMills10 : Int := if isPrimary then schoolDebtMills10 else schoolOpMills10 + schoolDebtMills10
    [ charge .propertyRecurrent "South Carolina county property tax" hv
        (fun _ => assessed) (fun b => divR .halfUp (b * countyMills10) 10000)
        (event := "household") (level := .local)
        (statute := "S.C. Code §§ 12-43-220(c)(1),(e), 12-37-250(A)(1): 4% legal residence / 6% other real; single $50,000 FMV homestead exemption (age 65+, disabled, or blind)"),
      charge .propertyRecurrent "South Carolina school property tax" hv
        (fun _ => assessed) (fun b => divR .halfUp (b * schoolMills10) 10000)
        (event := "household") (level := .local)
        (statute := "S.C. Code §§ 12-43-220(c)(1),(e), 12-37-250(A)(1), 12-37-220(B)(47)(a): Act 388 exempts 4% owner-occupied residence from school operating millage (debt service remains)") ]
  watercraftCharges ++ homeCharges

def scHorryPropertyCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := hr g
  let hhCharges :=
    if (TaxKernel.K.«region».str h).startsWith "SC-Horry" && TaxKernel.K.«propertyType».has h && TaxKernel.K.«marketValue».int h > 0 then
      scHorryPropChargesOne h "household"
    else []
  let assetCharges :=
    ((arr (g.raw.getObjValD TaxKernel.K.«assets».name)).zipIdx.filterMap fun (j, i) =>
      if (TaxKernel.K.«region».str j).startsWith "SC-Horry" && TaxKernel.K.«kind».str j != "vehicle"
          && TaxKernel.K.«propertyType».has j && TaxKernel.K.«marketValue».int j > 0 then
        some (scHorryPropChargesOne j s!"asset {i + 1}")
      else none).flatten
  hhCharges ++ assetCharges ++ scStatePropertyCharges g

/-- South Carolina employer income tax withholding for tax year 2026.
S.C. Code §§ 12-8-520(A) (wages of $1,000 or more per year), 12-8-1010(C) (0 allowances if no certificate),
and SCDOR Form WH-1603F (Rev. 11/4/25) 2026 Annual Subtraction Method:
personal exemption $5,000 per allowance; standard deduction 10% of wages up to $7,500 when allowances >= 1
($0 when allowances = 0); brackets 0% under $3,640, 3% - $109.20 from $3,640 to $18,229, 6% - $656.10 at $18,230+. -/
def scWithholdingCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := hr g
  if !(TaxKernel.K.«withholding».bool h || TaxKernel.K.«scWithholdingAllowances».has h) then [] else
  let st := TaxKernel.K.«usState».str h
  let ads := arr (h.getObjValD TaxKernel.K.«adults».name)
  (ads.zipIdx.filterMap fun (a, i) =>
    if st != "SC" && TaxKernel.K.«wageState».str a != "SC" then none else
    let w := pos (TaxKernel.K.«wages».int a)
    if w <= 0 then none else
    let allow :=
      if TaxKernel.K.«scWithholdingAllowances».has a then pos (TaxKernel.K.«scWithholdingAllowances».int a)
      else pos (TaxKernel.K.«scWithholdingAllowances».int h)
    let pers := allow * 5000
    let sd := if allow == 0 then 0 else min 7500 (divR .halfUp (w * 10) 100)
    let tx := if w < 1000 then 0 else pos (w - pers - sd)
    let cents :=
      if w < 1000 || tx < 3640 then 0
      else if tx < 18230 then tx * 3 - 10920
      else tx * 6 - 65610
    let due := divR .halfUp (pos cents) 100
    some (charge .payroll "South Carolina employer income tax withholding" w
      (fun _ => tx) (fun _ => due)
      (event := s!"adult {i + 1}") (level := .state)
      (statute := "S.C. Code §§ 12-8-520(A), 12-8-1010(C); SCDOR Form WH-1603F (Rev. 11/4/25) 2026 Annual Subtraction Method")))


/-- Official FY2025-26 Horry Financial Plan p417, retrieved2026-11-28:
https://www.horrycountysc.gov/media/jqhnjtpj/fy2026-horry-county-financial-plan.pdf
SHA25602a8392c2df581fe0cd5d7f6119a5692c025366cb8ad772223cba8f70af8c22c.
No special-district, municipality, road fee or2025 millage is inferred. -/
def scHorryVehicleNotes (g : CanonGlobal) : List String :=
  let js := (arr (g.raw.getObjValD TaxKernel.K.«assets».name)).filter scHorryVehicle
  when (!js.isEmpty && g.year != 2026)
    "4100 grade C: Horry County vehicle millage for this licence year is unread. The2026 calculation uses the FY2025-26 county and school levies;2025 requires FY2024-25 rates. Missing charges do not establish zero liability" ++
  when (js.any fun j => TaxKernel.K.«months».int j != 12 || !TaxKernel.K.«marketValue».has j || TaxKernel.K.«marketValue».int j <= 0)
    "4100 grade C: Horry County vehicle calculation requires full12-month ownership and stipulated positive appraised marketValue; short periods and valuation-guide adjustments are unresolved" ++
  when (js.any fun j => !TaxKernel.K.«usScVehicleAgeYears».has j && !TaxKernel.K.«vehicleModelYear».has j)
    "4100 grade C: Horry County vehicle calculation defaults an unspecified model year to the ordinary under15-year assessment. Supply vehicleModelYear or usScVehicleAgeYears to apply the statutory50-dollar assessment for vehicles15years or older" ++
  when (!js.isEmpty)
    "Horry County vehicle charge covers county and school components only. Appraised value and exemption determination are supplied; special-district and municipal levies and road fees are unresolved. Tax lines use whole-dollar half-up rounding"

/-- Metropolitan Nashville and Davidson County local levy only.
BL2025-834 Sections1-3,FY2025-2026,passed2025-06-17,Mayorapproved2025-06-20:
https://nashville.legistar.com/LegislationDetail.aspx?ID=7360730&GUID=1B5011C4-F004-46F7-AA72-A41D4F8245BA&Options=ID%7CText%7C&Search=
Held exchange/law/US/tn_us_metro_levy25.body,
SHA2564d935ad22d8fdc7e65ff3c0523518eeab201d7e4568832e5a5142dba6be4533f.
BL2026-1378 Sections1-3,FY2026-2027,passed2026-06-16,read2026-11-28:
https://nashville.legistar.com/LegislationDetail.aspx?ID=8001307&GUID=971EBF64-08CD-4D9F-AF23-0C6B60634EB1&Options=ID%7CText%7C&Search=
Held exchange/law/US/tn_us_metro_levy26.body,
SHA256a340481d561f36aa5744912128104b422b2ecb00fe86342f0f1a4b2b1736be3b.
Both Section1: "on each $100.00 assessed value ...within the General Services
District,shall be $2.782";Section2:"within the Urban Services District of
$0.032 per $100.00 of assessed valuation". District and lawful taxable
assessment are supplied facts; no market-value assessment ratio is inferred. -/
def tnMetroCandidate (j : Json) : Bool :=
  (TaxKernel.K.«region».str j).startsWith "TN-Davidson"

def tnMetroRate (j : Json) : Int :=
  -- Both year ordinances Sections1-2: GSD2.782per100;USD adds0.032per100.
  if TaxKernel.K.«region».str j == "TN-Davidson-USD" then 2814 else 2782

def tnMetroKnown (j : Json) (year : Nat) : Bool :=
  (year == 2025 || year == 2026) && TaxKernel.K.«propertyState».str j == "TN"
    -- BL2026-1378 s.1: the levy is on "all property, real, tangible personal, intangible
    -- personal and mixed"; the assessed value of each class is a supplied input.
    && ["realEstate", "tangiblePersonal"].contains (TaxKernel.K.«kind».str j)
    && ["TN-Davidson-GSD", "TN-Davidson-USD"].contains (TaxKernel.K.«region».str j)
    && TaxKernel.K.«assessmentValue».has j && TaxKernel.K.«assessmentValue».int j >= 0
    && mdOnlyKeys j [TaxKernel.K.«id».name, TaxKernel.K.«region».name, TaxKernel.K.«kind».name, TaxKernel.K.«value».name, TaxKernel.K.«propertyState».name, TaxKernel.K.«assessmentValue».name]

/-- usbaws2 (2026-11-30): Tennessee property outside Davidson Metro without a supplied
millage and assessmentValue is not charged; no county or municipal levy was read. -/
def tnLocalNotes (g : CanonGlobal) : List String :=
  (arr (g.raw.getObjValD TaxKernel.K.«assets».name)).zipIdx.flatMap fun (j, i) =>
    when (TaxKernel.K.«propertyState».str j == "TN" && !tnMetroCandidate j && !(TaxKernel.K.«millage».has j && TaxKernel.K.«assessmentValue».has j))
      s!"4100 grade C asset {i+1}: Tennessee county/municipal property levy is not modelled; supply the levy's millage and the lawful assessmentValue. Missing charge does not establish zero liability"

def tnMetroNotes (g : CanonGlobal) : List String :=
  (arr (g.raw.getObjValD TaxKernel.K.«assets».name)).zipIdx.flatMap fun (j, i) =>
    if !tnMetroCandidate j then [] else
      when (!tnMetroKnown j g.year)
        s!"4100 grade C asset {i+1}: Nashville/Davidson Metro levy requires2025or2026fiscal key,explicit GSD/USDdistrict,TNrealEstate and supplied lawful taxable assessmentValue; exemptions,other classes,manual rates and other facts are unresolved; no zero-liability determination" ++
      when (tnMetroKnown j g.year)
        s!"4100 grade C asset {i+1}: Nashville/Davidson Metro rate component on stipulated lawful taxable assessment is {pos (TaxKernel.K.«assessmentValue».int j) * tnMetroRate j}/100000 USD before integerUSD half-up display; exemptions,relief,special-district levies,independent municipalities and statutory final-cent settlement rounding are not modelled"

/-- Fla. Stat. 196.031(1)(a)-(b), official 2025/2026 editions:
"except for assessments for special benefits"; "other than school district levies";
additional exemption "shall be adjusted annually". A boolean levy input describes
a separately classified levy; combined school/non-school millage needs separate lines. -/
def flHomesteadUnresolved (j : Json) (assessed : Int) : Bool :=
  let school := match j.getObjVal? TaxKernel.K.«schoolDistrictLevy».name with
    | .ok (.bool b) => some b
    | _ => none
  TaxKernel.K.«specialBenefitAssessment».bool j ||
    (TaxKernel.K.«homestead».bool j && assessed > 50000 &&
      (school.isNone || (assessed > 75000 && school != some true)))

/-- Kan. Const. Art. 11, § 1; K.S.A. 79-1439(b)(1) (2026): real property assessment ratios in basis points.
Residential 11.5%, commercial/industrial 25%, agricultural 30%, public utility 33%, vacant 12%, other 30%. -/
def ksAssessBp (cls : String) : Int :=
  match cls.toLower with
  | "residential" => 1150
  | "commercial" | "industrial" | "commercialindustrial" => 2500
  | "agricultural" | "ag" => 3000
  | "publicutility" | "utility" => 3300
  | "vacant" | "vacantlot" => 1200
  | _ => 3000

/-- Kan. Const. Art. 11, § 1; K.S.A. 79-1439(b)(1); K.S.A. 72-5142(b) (20 mills statewide school levy);
K.S.A. 79-201x ($75,000 appraised value residential exemption from the 20-mill school levy, 2024+). -/
def ksPropertyCharge (j : Json) (ev : String) : Option Charge :=
  let mv := pos (TaxKernel.K.«marketValue».int j (TaxKernel.K.«value».int j))
  let cls := TaxKernel.K.«type».str j (TaxKernel.K.«propertyClass».str j "residential")
  let mill := pos (TaxKernel.K.«millage».int j)
  if mv == 0 || mill == 0 then none else
  let rateBp := ksAssessBp cls
  let assessed := divR .halfUp (mv * rateBp) BP
  let isRes := cls.toLower == "residential"
  let exAssessed := if isRes then divR .halfUp (min mv 75000 * 1150) BP else 0
  let schoolMills := min mill 20
  let tax := divR .halfUp (pos (assessed * mill - exAssessed * schoolMills)) 1000
  some (charge .propertyRecurrent "Property tax (KS)" mv (fun _ => assessed) (fun _ => tax)
    (event := ev) (level := .local)
    (statute := s!"Kan. Const. Art. 11, § 1; K.S.A. 79-1439(b)(1) ({cls} assessed at {rateBp}/100 % = {assessed}); K.S.A. 72-5142(b) (20-mill school levy); K.S.A. 79-201x ($75,000 appraised residential exemption = {exAssessed} assessed exempt from {schoolMills} school mills); total millage {mill}"))

/-- Conn. Gen. Stat. § 12-62a(b) (P.A. 26-114 § 7, approved 2026-06-04, eff. 2026-10-01):
"Each such municipality shall assess all property for purposes of the local property tax at a uniform
rate of seventy per cent of present true and actual value or in accordance with the manufacturer's
suggested retail price, as applicable, pursuant to section 12-63, as amended by this act."
Conn. Gen. Stat. § 12-81(19)-(20) (P.A. 26-114 §§ 17-18, eff. 2026-10-01): wartime veteran $1,000
exemption; disabled veteran $2,000 (10-25%), $2,500 (>25-50%), $3,000 (>50-75%), $3,500 (>75% or
age 65+); mutually exclusive under § 12-81(20)(C).
Conn. Gen. Stat. § 12-81(83) (P.A. 25-2 § 4, approved 2025-03-03; P.A. 26-114 § 20, eff. 2026-10-01):
100% P&T service-connected disabled veteran primary dwelling (2025 full; 2026 fractional ownership
share `ownershipShareBp`, excluding commercial/rental portion `commercialPortionBp`), or lacking
dwelling one garaged motor vehicle 100% exempt; mutually exclusive under § 12-81(83)(C).
Held official copies: `ct_hartford_vehicle_act_2025.body` (SHA256 85850c3dd3de2a2d...),
`ct_hartford_vehicle_act_2026.body` (SHA256 a41d052e01815c91...); Hartford FY2026/FY2027 Tax Levy
Ordinances (Substitutes 139628/158986: 68.95/69.95 mills real estate, 32.46 mills motor vehicle). -/
def ctPropertyCharge (year : Nat) (j : Json) (hrJson : Json) (ev : String) : Option Charge :=
  if year != 2025 && year != 2026 then none else
  let hasDwelling := TaxKernel.K.«dwellingValue».has j
  let hasReal := TaxKernel.K.«realPropertyValue».has j
  let hasVeh := TaxKernel.K.«vehicleValue».has j
  let isVehicle := hasVeh && !hasDwelling && !hasReal
  let val :=
    if hasDwelling then pos (TaxKernel.K.«dwellingValue».int j)
    else if hasReal then pos (TaxKernel.K.«realPropertyValue».int j)
    else if hasVeh then pos (TaxKernel.K.«vehicleValue».int j)
    else pos (TaxKernel.K.«value».int j)
  if val == 0 && !TaxKernel.K.«assessed».has j && !TaxKernel.K.«assessmentValue».has j then none else
  let assessed :=
    if TaxKernel.K.«assessed».has j || TaxKernel.K.«assessmentValue».has j then
      pos (TaxKernel.K.«assessed».int j (TaxKernel.K.«assessmentValue».int j 0))
    else
      bp val 7000
  let isPt := TaxKernel.K.«ptDisabledVeteran».bool j
  let isPrimary :=
    if TaxKernel.K.«primaryResidence».has j then TaxKernel.K.«primaryResidence».bool j
    else hasDwelling
  let lacksDwelling :=
    if TaxKernel.K.«lacksDwelling».has j then TaxKernel.K.«lacksDwelling».bool j else isVehicle
  let garagedInState :=
    if TaxKernel.K.«garagedInState».has j then TaxKernel.K.«garagedInState».bool j else true
  let exempt83 : Int :=
    if !isPt then 0
    else if isVehicle then
      if lacksDwelling && garagedInState then assessed else 0
    else if isPrimary then
      let resBp := BP - clamp 0 BP (TaxKernel.K.«commercialPortionBp».int j 0)
      let shareBp :=
        if year >= 2026 && TaxKernel.K.«ownershipShareBp».has j then clamp 0 BP (TaxKernel.K.«ownershipShareBp».int j BP)
        else BP
      bp (bp assessed resBp) shareBp
    else 0
  let vetPct := TaxKernel.K.«veteranDisabilityPct».int j 0
  let vetAge :=
    TaxKernel.K.«veteranAge».int j
      (match (arr (hrJson.getObjValD TaxKernel.K.«adults».name)).head? with
       | some a => TaxKernel.K.«age».int a 0
       | none => 0)
  let exempt20 : Int :=
    if year < 2026 || isPt || vetPct < 10 then 0
    else if vetAge >= 65 || vetPct > 75 then 3500
    else if vetPct > 50 then 3000
    else if vetPct > 25 then 2500
    else 2000
  let exempt19 : Int :=
    if year < 2026 || isPt || vetPct >= 10 || !TaxKernel.K.«wartimeVeteran».bool j then 0
    else 1000
  let exempt := min assessed (if exempt83 > 0 then exempt83 else if exempt20 > 0 then exempt20 else exempt19)
  let taxable := pos (assessed - exempt)
  let cityLower := (TaxKernel.K.«city».str j).toLower
  let isHartford := cityLower == "hartford"
  let rate100k : Int :=
    if TaxKernel.K.«millRate100k».has j then pos (TaxKernel.K.«millRate100k».int j)
    else if TaxKernel.K.«millage».has j then pos (TaxKernel.K.«millage».int j) * 100
    else if isHartford then
      if isVehicle then 3246 else if year == 2026 then 6995 else 6895
    else 4000
  let taxName := if isVehicle then "Motor vehicle property tax (CT)" else "Real property tax (CT)"
  let rateDesc :=
    if TaxKernel.K.«millRate100k».has j || TaxKernel.K.«millage».has j then s!"supplied {rate100k}/100 mills"
    else if isHartford then
      if isVehicle then "Hartford 32.46 mills (FY2026/FY2027 Ord. 139628/158986; C.G.S. § 12-71e)"
      else s!"Hartford {if year == 2026 then "69.95 (FY2027 Ord. 158986)" else "68.95 (FY2026 Ord. 139628)"} mills"
    else "default 40.00 mills (municipal mill rate not supplied)"
  some (charge .propertyRecurrent taxName val (fun _ => taxable)
    (fun b => divR .halfUp (b * rate100k) 100000)
    (event := ev) (level := .local)
    (statute := s!"Conn. Gen. Stat. § 12-62a(b) (P.A. 26-114 § 7, 70% assessment ratio -> {assessed}); §§ 12-81(19)-(20) (P.A. 26-114 §§ 17-18, eff. 2026-10-01); § 12-81(83) (P.A. 25-2 § 4; P.A. 26-114 § 20); exempt {exempt}, taxable {taxable}; {rateDesc}"))

/-- New Mexico 2026 residential property tax (statewide statutory rules, NMSA 1978 Chapter 7, Articles 36 & 37).
Sources (held official copy `exchange/law/US/nm_nmonesource_ch7_pdf.body`, SHA-256
8769c2a4a62d444665499af4325f9e72a9173c09e1c14689a54f076cbc89e82c; US BLS CPI-U `CUUR0000SA0`
official API: Sep 2019 = 256.759, Sep 2024 = 315.301, Sep 2025 = 324.800):
* NMSA 1978 § 7-37-3: "The tax ratio is thirty-three and one-third percent." (taxable value = 1/3 of valuation).
* NMSA 1978 § 7-36-21.2(A): "the value of a property in any tax year shall not exceed the higher of one hundred
  three percent of the value in the tax year prior to the tax year in which the property is being valued or one
  hundred six and one-tenth percent of the value in the tax year two years prior to the tax year in which the
  property is being valued." Excludes first tax year valued, physical improvements (other than solar), change of
  ownership, or change of use/zoning in the prior tax year.
* NMSA 1978 § 7-36-21.3(A), (F), (I): valuation freeze for owner-occupied single-family dwelling of person age 65+
  or disabled whose prior-year modified gross income does not exceed $35,000 * CPI(Sep prior yr) / CPI(Sep 2019),
  rounded down to nearest $100. For 2026: $35,000 * 324.800 / 256.759 = $44,274.98 -> $44,200.
* NMSA 1978 § 7-37-4(A)-(E): head-of-family exemption of $2,000 deducted from taxable value.
* NMSA 1978 § 7-37-5(A)-(D) (Laws 2025, ch. 10, § 1): veteran / unmarried surviving spouse exemption of $10,000
  for 2025, adjusted for 2026 by CPI(Sep 2025)/CPI(Sep 2025) = 324.800/324.800 -> $10,000 off taxable value.
* NMSA 1978 § 7-37-5.1(A)-(C): disabled veteran principal-residence exemption equal to federal disability
  percentage multiplied by taxable value remaining after the § 7-37-5 exemption is deducted.
* NMSA 1978 § 7-37-7(A)-(B): maximum general operating property tax rates per $1,000 of net taxable value:
  county $11.85, school district $0.50, municipality $7.65 (combined $20.00 per $1,000 = 20.00 mills; $12.35
  unincorporated when `inMunicipality` is false). Debt service levies (§ 7-37-7(C)) are separate (`debtServiceCents`).
* NMSA 1978 § 7-37-7.1(A): yield control limits operating revenue growth via GCF = V + I, where
  V = max(100%, (baseYearValue + netNewValue) / baseYearValue) and I = clamp(0%, 5%, ipdChange). -/
def nmPropertyCharge (g : CanonGlobal) (j : Json) (ev : String) : Option Charge :=
  let h := hr g
  let fullVal := pos (TaxKernel.K.«homeValue».int j (TaxKernel.K.«marketValue».int j (TaxKernel.K.«value».int j)))
  if fullVal == 0 then none else
  -- § 7-37-3: 33-1/3% (1/3) tax ratio
  let uncappedTaxable := divR .halfUp fullVal 3
  -- § 7-36-21.2(A)-(C): residential valuation cap (greater of 103% prior yr or 106.1% two yrs prior)
  let firstYr := TaxKernel.K.«firstTaxYear».bool j (TaxKernel.K.«firstTaxYear».bool h)
  let ownChg := TaxKernel.K.«ownershipChanged».bool j (TaxKernel.K.«ownershipChanged».bool h)
  let useChg := TaxKernel.K.«useOrZoningChanged».bool j (TaxKernel.K.«useOrZoningChanged».bool h)
  let impVal := pos (TaxKernel.K.«improvementsValue».int j (TaxKernel.K.«improvementsValue».int h))
  let prior1 :=
    if TaxKernel.K.«priorYearAssessedValue».has j then pos (TaxKernel.K.«priorYearAssessedValue».int j)
    else if TaxKernel.K.«priorYearAssessedValue».has h then pos (TaxKernel.K.«priorYearAssessedValue».int h)
    else if TaxKernel.K.«priorYearValue».has j then divR .halfUp (pos (TaxKernel.K.«priorYearValue».int j)) 3
    else if TaxKernel.K.«priorYearValue».has h then divR .halfUp (pos (TaxKernel.K.«priorYearValue».int h)) 3
    else 0
  let prior2 :=
    if TaxKernel.K.«twoYearsPriorAssessedValue».has j then pos (TaxKernel.K.«twoYearsPriorAssessedValue».int j)
    else if TaxKernel.K.«twoYearsPriorAssessedValue».has h then pos (TaxKernel.K.«twoYearsPriorAssessedValue».int h)
    else if TaxKernel.K.«twoYearsPriorValue».has j then divR .halfUp (pos (TaxKernel.K.«twoYearsPriorValue».int j)) 3
    else if TaxKernel.K.«twoYearsPriorValue».has h then divR .halfUp (pos (TaxKernel.K.«twoYearsPriorValue».int h)) 3
    else 0
  let capEligible := !firstYr && !ownChg && !useChg && (prior1 > 0 || prior2 > 0)
  let capLimit := max (divR .halfUp (prior1 * 103) 100) (divR .halfUp (prior2 * 1061) 1000) + divR .halfUp impVal 3
  let cappedTaxable := if capEligible then min uncappedTaxable capLimit else uncappedTaxable
  -- § 7-36-21.3(A), (F): low-income age 65+ or disabled owner-occupied dwelling valuation freeze (2026 MGI <= $44,200)
  let ownerOcc := TaxKernel.K.«ownerOccupied».bool j (TaxKernel.K.«ownerOccupied».bool h true)
  let ownerAge : Int :=
    if TaxKernel.K.«age».has j then TaxKernel.K.«age».int j
    else if TaxKernel.K.«age».has h then TaxKernel.K.«age».int h
    else (g.household.adults.head?.map (fun a => (a.age : Int))).getD 0
  let isDis := TaxKernel.K.«disabled».bool j (TaxKernel.K.«disabled».bool h)
  let hasMgi := TaxKernel.K.«modifiedGrossIncome».has j || TaxKernel.K.«modifiedGrossIncome».has h
  let mgi := pos (TaxKernel.K.«modifiedGrossIncome».int j (TaxKernel.K.«modifiedGrossIncome».int h))
  let frozenBase :=
    if TaxKernel.K.«frozenAssessedValue».has j then pos (TaxKernel.K.«frozenAssessedValue».int j)
    else if TaxKernel.K.«frozenAssessedValue».has h then pos (TaxKernel.K.«frozenAssessedValue».int h)
    else if TaxKernel.K.«frozenValue».has j then divR .halfUp (pos (TaxKernel.K.«frozenValue».int j)) 3
    else if TaxKernel.K.«frozenValue».has h then divR .halfUp (pos (TaxKernel.K.«frozenValue».int h)) 3
    else prior1
  let freezeQual := ownerOcc && (ownerAge >= 65 || isDis) && hasMgi && mgi <= 44200 && !firstYr && !ownChg && !useChg
  let taxable := if freezeQual && frozenBase > 0 then min cappedTaxable (frozenBase + divR .halfUp impVal 3) else cappedTaxable
  -- § 7-37-4(A): $2,000 head-of-family exemption off taxable value
  let headEx := if TaxKernel.K.«headOfFamily».bool j (TaxKernel.K.«headOfFamily».bool h) then 2000 else 0
  -- § 7-37-5(B)-(C): $10,000 veteran / unmarried surviving spouse exemption in 2026
  let disPct := clamp 0 100 (TaxKernel.K.«veteranDisabilityPct».int j (TaxKernel.K.«veteranDisabilityPct».int h))
  let isVet := TaxKernel.K.«veteran».bool j (TaxKernel.K.«veteran».bool h)
    || TaxKernel.K.«veteranSurvivingSpouse».bool j (TaxKernel.K.«veteranSurvivingSpouse».bool h)
    || disPct > 0
  let vetEx := if isVet then 10000 else 0
  -- § 7-37-5.1(B)-(C): disabled veteran principal-residence exemption = federal disability % of taxable value after § 7-37-5
  let disVetEx := if disPct > 0 && ownerOcc then divR .halfUp (pos (taxable - vetEx) * disPct) 100 else 0
  let netTaxable := pos (taxable - headEx - vetEx - disVetEx)
  -- § 7-37-7(B): max general operating rates per $1,000 net taxable value: county $11.85 + school $0.50 + municipal $7.65
  let inMuni := TaxKernel.K.«inMunicipality».bool j (TaxKernel.K.«inMunicipality».bool h true)
  let statMaxCents : Int := 1185 + 50 + (if inMuni then 765 else 0)
  let opRateCents : Int :=
    if TaxKernel.K.«millageCents».has j then min statMaxCents (pos (TaxKernel.K.«millageCents».int j))
    else if TaxKernel.K.«millageCents».has h then min statMaxCents (pos (TaxKernel.K.«millageCents».int h))
    else if TaxKernel.K.«millage».has j then min statMaxCents (pos (TaxKernel.K.«millage».int j) * 100)
    else if TaxKernel.K.«millage».has h then min statMaxCents (pos (TaxKernel.K.«millage».int h) * 100)
    else statMaxCents
  -- § 7-37-7.1(A): yield control formula GCF = V + I (V floored at 100%, I clamped to 0%..5%)
  let priorRev := pos (TaxKernel.K.«priorYearRevenue».int j (TaxKernel.K.«priorYearRevenue».int h))
  let baseVal := pos (TaxKernel.K.«baseYearValue».int j (TaxKernel.K.«baseYearValue».int h))
  let netNew := TaxKernel.K.«netNewValue».int j (TaxKernel.K.«netNewValue».int h)
  let unitVal := pos (TaxKernel.K.«currentUnitTaxableValue».int j (TaxKernel.K.«currentUnitTaxableValue».int h))
  let effOpCents : Int :=
    if priorRev > 0 && baseVal > 0 && unitVal > 0 then
      let vBp := max 10000 (divR .halfUp ((baseVal + netNew) * 10000) baseVal)
      let iBp := clamp 0 500 (TaxKernel.K.«ipdChangeBp».int j (TaxKernel.K.«ipdChangeBp».int h))
      let maxRev := divR .down (priorRev * (vBp + iBp)) 10000
      let yieldCents := divR .down (maxRev * 100000) unitVal
      min opRateCents yieldCents
    else opRateCents
  let debtCents := pos (TaxKernel.K.«debtServiceCents».int j (TaxKernel.K.«debtServiceCents».int h))
  let totalRateCents := effOpCents + debtCents
  let tax := divR .halfUp (netTaxable * totalRateCents) 100000
  some (charge .propertyRecurrent "Property tax (NM)" fullVal (fun _ => netTaxable) (fun _ => tax)
    (event := ev) (level := .local)
    (statute := s!"NMSA 1978 §§ 7-37-3 (1/3 tax ratio = {uncappedTaxable}), 7-36-21.2(A) (103%/106.1% residential cap = {cappedTaxable}), 7-36-21.3(A),(F) (age 65+/disabled freeze MGI <= 44200, taxable = {taxable}), 7-37-4(A) (head-of-family {headEx}), 7-37-5(B)-(C) (veteran {vetEx}), 7-37-5.1(B)-(C) (disabled veteran {disPct}% = {disVetEx}), 7-37-7(B) (max general operating rate {statMaxCents}/100 mills), 7-37-7.1(A) (yield-controlled operating rate {effOpCents}/100 mills); net taxable {netTaxable}, total rate {totalRateCents}/100 mills"))

/-- uso10 (2026-12-04): Oregon local ad valorem property tax under Measure 5/50
(Or. Const. art. XI, §§ 11, 11b), 2026 senior/disabled homestead property tax deferral
(Or. Laws 2025, ch. 449 / HB 3712; ORS 311.668), and 2026 property tax exemptions
(Or. Laws 2025: HB 2074 ch. 191 / ORS 307.864 vertical housing; HB 2077 ch. 192 / ORS 307.541
nonprofit low-income rental; HB 2078 ch. 193 / Or. Laws 2017 c.624 multi-unit rental;
HB 2316 ch. 481 / ORS 307.561 home start lands; HB 3190 ch. 209 / ORS 358.505 historic property;
SB 99 ch. 531 / Or. Laws 2016 c.96 brownfield development).
Official sources:
- OR DOR "A Brief History of Oregon Property Taxation" (150-303-405-1, SHA256 611f3c87...):
  "limits of $5 per $1,000 real market value for school taxes and $10 per $1,000 real market value
  for general government taxes apply only to operating taxes, not bonds";
  "Measure 50 limited the annual growth in assessed value to 3 percent ... assessed value may not
  exceed real market value."
- OR DOR Senior/Disabled Property Tax Deferral page (https://www.oregon.gov/dor/programs/property/pages/deferral.aspx,
  2026-12-04, SHA256 b77740f4...) & Pub 150-490-015 (Rev. 08-21-25, SHA256 ddb30125...):
  "The household income limit for 2026 is $70,000", "Real market value (RMV) minimum cap amount
  for 2026 increased to $301,000", "less than 150 percent of the county's median value",
  "62 years old or older, or Disabled", "net worth is less than $500,000", "6 percent interest yearly".
- Oregon LRO Research Report #4-25 (2025 Legislative Session Summary of Revenue Measures,
  held owners/US/sources/or_dor_revenue_measures_report4_25.pdf.gz, SHA256 1402372a...) &
  OR DOR 2027-29 Tax Expenditure Report (SHA256 2ddc16c8...):
  HB 2074 (ch. 191, ORS 307.864, sunset 12-31-2031, up to 80% partial exemption for 10 years);
  HB 2077 (ch. 192, ORS 307.541, sunset 06-30-2033); HB 2078 (ch. 193, sunset 01-01-2033);
  HB 2316 (ch. 481, ORS 307.561, sunset 12-31-2031); HB 3190 (ch. 209, ORS 358.505, TY 2026-27+,
  sunset 06-30-2032); SB 99 (ch. 531, sunset 01-01-2033).
Conditions modelled: usState="OR" with explicit property/exemption/homestead inputs; Measure 5/50
(years 2025 & 2026); HB 3712 deferral and 2025-enacted exemptions guarded strictly to year 2026.
Not modelled: local taxing district opt-outs, urban renewal division of tax, manufactured structure
fees, disqualifying-event lien recapture, local code-area permanent rates when omitted. -/
def orPropertyCharge (year : Int) (hrJson j : Json) (ev : String) : Option Charge :=
  if year != 2025 && year != 2026 then none else
  let rmv := pos (TaxKernel.K.«realMarketValue».int j)
  let rawAv :=
    if TaxKernel.K.«assessedValue».has j then pos (TaxKernel.K.«assessedValue».int j)
    else if TaxKernel.K.«priorMav».has j then divR .down (pos (TaxKernel.K.«priorMav».int j) * 103) 100
    else rmv
  -- Or. Const. art. XI, § 11 (Measure 50): assessed value = min(MAV, RMV).
  let av := if rmv > 0 && rawAv > 0 then min rawAv rmv else if rawAv > 0 then rawAv else rmv
  -- 2026 property tax exemptions (Or. Laws 2025: HB 2074, 2077, 2078, 2316, 3190, SB 99).
  let vhdzExempt : Int :=
    if year == 2026 && TaxKernel.K.«verticalHousingExemption».bool j then
      let pct :=
        if TaxKernel.K.«verticalHousingExemptPct».has j then clamp 0 80 (TaxKernel.K.«verticalHousingExemptPct».int j 80)
        else if TaxKernel.K.«equalizedFloors».has j then min 80 (pos (TaxKernel.K.«equalizedFloors».int j) * 20)
        else 80
      divR .halfUp (av * pct) 100
    else 0
  let nonprofitExempt : Int :=
    if year == 2026 && TaxKernel.K.«nonprofitLowIncomeRental».bool j then av else 0
  let multiUnitExempt : Int :=
    if year == 2026 && TaxKernel.K.«multiUnitRentalExemption».bool j then
      let pct := clamp 0 100 (TaxKernel.K.«exemptPct».int j 100)
      divR .halfUp (av * pct) 100
    else 0
  let homeStartExempt : Int :=
    if year == 2026 && TaxKernel.K.«homeStartLandExemption».bool j then
      if TaxKernel.K.«landAssessedValue».has j then min av (pos (TaxKernel.K.«landAssessedValue».int j)) else av
    else 0
  let historicExempt : Int :=
    if year == 2026 && TaxKernel.K.«historicSpecialAssessment».bool j && TaxKernel.K.«applicationRmv».has j then
      pos (av - pos (TaxKernel.K.«applicationRmv».int j))
    else 0
  let brownfieldExempt : Int :=
    if year == 2026 && TaxKernel.K.«brownfieldExemption».bool j then
      let pct := clamp 0 100 (TaxKernel.K.«exemptPct».int j 100)
      divR .halfUp (av * pct) 100
    else 0
  let exempt := min av (vhdzExempt + nonprofitExempt + multiUnitExempt + homeStartExempt + historicExempt + brownfieldExempt)
  let taxableAv := pos (av - exempt)
  -- Or. Const. art. XI, § 11b (Measure 5): $5/$1,000 RMV school cap, $10/$1,000 RMV general gov cap;
  -- bond levies are exempt from Measure 5 limits; no general state property tax levy.
  let hasSplitRates :=
    TaxKernel.K.«schoolMillage».has j || TaxKernel.K.«govMillage».has j || TaxKernel.K.«schoolRate100k».has j || TaxKernel.K.«govRate100k».has j
  let hasCombRate := TaxKernel.K.«millage».has j || TaxKernel.K.«millRate100k».has j || TaxKernel.K.«taxRateBp».has j
  let bondRate100k :=
    if TaxKernel.K.«bondRate100k».has j then pos (TaxKernel.K.«bondRate100k».int j)
    else if TaxKernel.K.«bondMillage».has j then pos (TaxKernel.K.«bondMillage».int j) * 100
    else 0
  let bondTax := divR .halfUp (taxableAv * bondRate100k) 100000
  let grossTax : Int :=
    if hasSplitRates then
      let sRate :=
        if TaxKernel.K.«schoolRate100k».has j then pos (TaxKernel.K.«schoolRate100k».int j)
        else pos (TaxKernel.K.«schoolMillage».int j) * 100
      let gRate :=
        if TaxKernel.K.«govRate100k».has j then pos (TaxKernel.K.«govRate100k».int j)
        else pos (TaxKernel.K.«govMillage».int j) * 100
      let rawSchool := divR .halfUp (taxableAv * sRate) 100000
      let rawGov := divR .halfUp (taxableAv * gRate) 100000
      let schoolTax := if rmv > 0 then min rawSchool (divR .halfUp (rmv * 5) 1000) else rawSchool
      let govTax := if rmv > 0 then min rawGov (divR .halfUp (rmv * 10) 1000) else rawGov
      schoolTax + govTax + bondTax
    else if hasCombRate then
      let rawOp :=
        if TaxKernel.K.«millRate100k».has j then divR .halfUp (taxableAv * pos (TaxKernel.K.«millRate100k».int j)) 100000
        else if TaxKernel.K.«millage».has j then divR .halfUp (taxableAv * pos (TaxKernel.K.«millage».int j)) 1000
        else bp taxableAv (pos (TaxKernel.K.«taxRateBp».int j))
      let opTax := if rmv > 0 then min rawOp (divR .halfUp (rmv * 15) 1000) else rawOp
      opTax + bondTax
    else
      bondTax
  -- Or. Laws 2025, ch. 449 (HB 3712); ORS 311.668: 2026 senior/disabled homestead deferral.
  let hhAge :=
    if TaxKernel.K.«age».has j then TaxKernel.K.«age».int j 0
    else match (arr (hrJson.getObjValD TaxKernel.K.«adults».name)).head? with
      | some a => TaxKernel.K.«age».int a 0
      | none => 0
  let hhInc :=
    if TaxKernel.K.«householdIncome».has j then TaxKernel.K.«householdIncome».int j 0
    else if TaxKernel.K.«householdIncome».has hrJson then TaxKernel.K.«householdIncome».int hrJson 0
    else (arr (hrJson.getObjValD TaxKernel.K.«adults».name)).foldl (fun acc a => acc + pos (TaxKernel.K.«wages».int a)) 0
  let rmvCap :=
    if TaxKernel.K.«countyMedianRmv».has j then max 301000 (divR .halfUp (pos (TaxKernel.K.«countyMedianRmv».int j) * 150) 100)
    else 301000
  let deferralEligible :=
    year == 2026 && TaxKernel.K.«homestead».bool j
    && (hhAge >= 62 || TaxKernel.K.«disabled».bool j)
    && hhInc <= 70000
    && (!TaxKernel.K.«netWorth».has j || TaxKernel.K.«netWorth».int j 0 < 500000)
    && (!TaxKernel.K.«yearsInHome».has j || TaxKernel.K.«yearsInHome».int j 0 >= 5
        || TaxKernel.K.«downsizedFromDeferral».bool j || TaxKernel.K.«survivingSpouseOrDisabledHeir».bool j)
    && (rmv == 0 || rmv <= rmvCap)
  let dueTax := if deferralEligible then 0 else grossTax
  let rateNote :=
    if hasSplitRates || hasCombRate || bondRate100k > 0 then "local district rates with Measure 5 caps"
    else "no general state property tax; local district rate not supplied"
  let deferNote :=
    if deferralEligible then "; ORS 311.668 / HB 3712 (2026) homestead deferral applied (due $0; 6% simple annual interest lien)"
    else ""
  some (charge .propertyRecurrent "Real property tax (OR)" av (fun _ => taxableAv)
    (fun _ => dueTax)
    (event := ev) (level := .local)
    (statute := s!"Or. Const. art. XI, §§ 11, 11b (Measure 50 AV={av}, exempt={exempt}, taxable={taxableAv}; Measure 5 $5/$1,000 school & $10/$1,000 gov RMV caps; {rateNote}); Or. Laws 2025 HB 2074/2077/2078/2316/3190, SB 99, HB 3712{deferNote}"))

/-- Parse a JSON number (integer or decimal) scaled by 10^scale (truncating extra digits).
    For example, jsonNumScaled j "millage" 3 18000 turns 5.748 -> 5748, 18 -> 18000. -/
def jsonNumScaled (j : Json) (k : String) (scale : Nat) (d : Int := 0) : Int :=
  match j.getObjVal? k with
  | .ok (.num n) =>
    let p : Nat := n.exponent
    if p <= scale then
      n.mantissa * (10 ^ (scale - p) : Nat)
    else
      n.mantissa / (10 ^ (p - scale) : Nat)
  | _ => d

def hasDecimalNum (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok (.num n) => n.exponent > 0
  | _ => false

/-- 2026 Florida school-district homestead fallback when FloridaHomestead.chargeFor declines
    decimal millage or omitted specialBenefitAssessment (Fla. Stat. § 196.031(1)(a), 2026). -/
def flSchoolApproved26 (y : Int) (j : Json) : Bool :=
  y == 2026 && FloridaHomestead.requested j && TaxKernel.K.«schoolDistrictLevy».bool j &&
    !TaxKernel.K.«specialBenefitAssessment».bool j && TaxKernel.K.«flNoOtherExemptions».bool j &&
    TaxKernel.K.«flAssessedValue».has j && (hasDecimalNum j "millage" || !TaxKernel.K.«specialBenefitAssessment».has j)

/-- 2026 Texas school district ad valorem property tax (Tex. Tax Code §§ 11.13(b)-(c), 11.131,
    11.133, 11.134, 11.26(a); Tex. Educ. Code §§ 45.003(d), 45.0031(a), 48.202(a-1), 48.255(b)(1),
    48.2551(b), 48.2552(b)). All official Texas statutes read 2026-12-04 (S.B. 4 & S.B. 23, eff.
    Nov 4, 2025, in force for TY 2026). -/
def txSchoolPropertyCharge26 (j hh : Json) (ev : String) : Option Charge :=
  let v := pos (TaxKernel.K.«assessmentValue».int j (TaxKernel.K.«value».int j 0))
  let isHome := TaxKernel.K.«homestead».bool j
  let age := TaxKernel.K.«age».int j (TaxKernel.K.«age».int hh 0)
  let isSeniorOrDisabled := age >= 65 || TaxKernel.K.«disabled».bool j || TaxKernel.K.«disabled».bool hh
  let vet100 := TaxKernel.K.«disabledVeteran100Pct».bool j || TaxKernel.K.«disabledVeteranSurvivingSpouse».bool j
  let taxable :=
    if !isHome then v
    else if vet100 then 0
    else
      let baseEx : Int := 140000
      let addEx : Int := if isSeniorOrDisabled then 60000 else 0
      pos (v - (baseEx + addEx))
  -- Tex. Educ. Code § 48.255(b)(1): statutory SCP ceiling 93% ($0.93/$100 = 9300 per $1,000,000).
  let scpPerM := pos (jsonNumScaled j "stateCompressionPct" 4 9300)
  let pyMcr := pos (jsonNumScaled j "priorMcr" 4 scpPerM)
  -- Tex. Educ. Code § 48.2551(b)(1): if DPV growth >= 2.5%, MCR = 1.025 * PYMCR / (1 + g);
  -- § 48.2551(b)(2): capped at SCP * $1.00; § 48.2552(b): 90% equity band floor.
  let gBp := TaxKernel.K.«districtPropertyValueGrowthBp».int j (jsonNumScaled j "districtPropertyValueGrowth" 4 0)
  let compressed := if gBp >= 250 then divR .down (pyMcr * 10250) (10000 + gBp) else pyMcr
  let mcr := max (min compressed scpPerM) (divR .down (scpPerM * 90) 100)
  -- Tex. Educ. Code §§ 45.003(d), 48.202(a-1)(1): enrichment capped at $0.17/$100 (17 pennies: 8 golden + 9 copper).
  -- Tex. Educ. Code § 45.0031(a): I&S bond tax capped at $0.50/$100 (50 pennies).
  let enrich := clamp 0 17 (TaxKernel.K.«enrichmentPennies».int j 0)
  let isPen := clamp 0 50 (TaxKernel.K.«isPennies».int j 0)
  let ratePerM :=
    if TaxKernel.K.«millage».has j then pos (jsonNumScaled j "millage" 3 0)
    else mcr + enrich * 100 + isPen * 100
  let rawTax := divR .down (taxable * ratePerM) 1000000
  -- Tex. Tax Code § 11.26(a): age 65+/disabled school tax ceiling freeze.
  let finalTax :=
    if isHome && isSeniorOrDisabled && TaxKernel.K.«priorSchoolTaxCeiling».has j then
      min rawTax (pos (TaxKernel.K.«priorSchoolTaxCeiling».int j))
    else rawTax
  some (charge .propertyRecurrent "School district property tax (Texas)" v (fun _ => taxable)
    (fun _ => finalTax) (event := ev) (level := .local)
    (statute := "Tex. Tax Code §§ 11.13(b)-(c) ($140,000 school homestead exemption + $60,000 age 65+/disabled, S.B. 4 & S.B. 23 eff. Nov 4, 2025 for TY 2026), §§ 11.131/11.133/11.134 (100% disabled veteran / surviving spouse total exemption), § 11.26(a) (age 65+/disabled school tax ceiling); Tex. Educ. Code §§ 48.255(b)(1) (93% statutory SCP ceiling), 48.2551(b) (MCR growth compression at >=2.5%), 48.2552(b) (90% MCR equity floor), 45.003(d) ($0.17/$100 M&O enrichment cap), 45.0031(a) ($0.50/$100 I&S cap), 48.202(a-1) (8 golden / 9 copper pennies); statutes.capitol.texas.gov read 2026-12-04"))

/-- 2026 (FY27) Vermont education property tax and income-sensitivity Property Tax Credit.
    VT Dept. of Taxes Education Tax Rate Calculations FAQs (https://tax.vermont.gov/property/education-property-tax-rates/faqs,
    read 2026-12-04): FY27 (2026-2027) statewide nonhomestead rate $1.643/$100, homestead property yield $9,401
    (base $1.00/$100), income yield $12,960 (base 2%), parity per-pupil spending $15,446.
    VT Dept. of Taxes Property Tax Credit (https://tax.vermont.gov/property/property-tax-credit, read 2026-12-04):
    leased > 182 days -> nonhomestead (32 V.S.A. §§ 5401(7), 5410); 2026 claim max household income $115,400;
    max state education credit $5,600 (32 V.S.A. § 6066(a)). -/
def vtEdPropertyCharge26 (j : Json) (ev : String) : Option Charge :=
  let av := pos (TaxKernel.K.«assessmentValue».int j (TaxKernel.K.«value».int j 0))
  let leased := TaxKernel.K.«leasedDays».int j 0
  let isHomestead := TaxKernel.K.«homestead».bool j && leased <= 182
  let spending := pos (TaxKernel.K.«districtPerPupilSpending».int j 15446)
  -- Per $1,000,000 of assessed value: $1.643/$100 = 16430 per $1,000,000.
  let ratePerM :=
    if !isHomestead then 16430
    else if TaxKernel.K.«districtPerPupilSpending».has j then divR .down (spending * 10000) 9401
    else 16430
  let grossTax := divR .down (av * ratePerM) 1000000
  let netTax :=
    if isHomestead && TaxKernel.K.«householdIncome».has j then
      let hhInc := pos (TaxKernel.K.«householdIncome».int j)
      if hhInc <= 115400 then
        let incLiability := divR .down (hhInc * spending * 2) 1296000
        let credit := min 5600 (pos (grossTax - incLiability))
        pos (grossTax - credit)
      else grossTax
    else grossTax
  some (charge .propertyRecurrent "Education property tax (Vermont)" av (fun _ => av)
    (fun _ => netTax) (event := ev) (level := .state)
    (statute := "32 V.S.A. §§ 5401(7), 5410 (homestead leased >182 days classified nonhomestead), § 6066(a) (Property Tax Credit); VT Dept. of Taxes FY27 (2026-2027) Education Tax Rate FAQs & PTC page read 2026-12-04: statewide nonhomestead rate $1.643/$100, homestead property yield $9,401 ($1.00/$100 base), income yield $12,960 (2% base), parity spending $15,446, 2026 claim max household income $115,400, max state education credit $5,600 (housesite cap and low-income circuit breaker not modelled)"))


/-- Wisconsin 2026 general property tax and Wis. Stat. ch. 79 property tax credits.
    Official WI DOR primary sources (fetched 2026-12-04):
    - Wis. Stat. §§ 70.05, 70.32(1),(2),(4), 70.111 (2023 WI Act 12 eff. Jan 1, 2024):
      WI DOR 2026 Guide for Property Owners (pb060.pdf, SHA256 e5ad5e54be5c) &
      Property Tax Overview 2025 (PropTaxOverview2025.pdf, SHA256 7608cf69c1d6).
      Class 1 residential/commercial/mfg/productive forest assessed at 100% FMV;
      Class 5 undeveloped and Class 5m agricultural forest at 50% FMV (§ 70.32(4));
      all items of personal property exempt eff. Jan 1, 2024 (§ 70.111).
    - WI DOR 2025 Town, Village and City Taxes — Levied 2025, Collected 2026
      (tvc25.PDF, SHA256 3cc9b75ee10e): Table VI All Districts gross rate 0.01468 (1468000 e8),
      School Levy Tax Credit 0.00130 (130000 e8), effective rate net of SLTC 0.01338 (1338000 e8);
      town (1149000/122000), village (1434000/128000), city (1743000/137000);
      p. A-72 State Totals statewide equalized school tax rate = $6,578,094,218 / $936,075,811,837 = 0.0070273 (702730 e8).
    - Wis. Stat. § 79.10(4) School Levy Tax Credit ($1,275,000,000, School_Levy_Paper_2025.pdf, SHA256 be8ce25dde90).
    - Wis. Stat. § 79.10(5m) First Dollar Credit: min(value, MCV) * schoolRate on improved real property.
      2025 payable 2026 MCV = $9,000 (2025fdcrno.pdf, Nov 20, 2025, SHA256 226a6bb6acd2; First_Dollar_Paper_2025.pdf);
      2026 payable 2027 MCV = $9,200 (2026fdcrno.pdf, Nov 20, 2026, SHA256 db2c78ef29cd).
    - Wis. Stat. § 79.10(5) Lottery and Gaming Credit: min(value, MCV) * schoolRate on owner-occupied primary residence.
      2025 payable 2026 MCV = $27,000 (2025lgcrno.pdf, Nov 20, 2025, SHA256 8895342e98c1; ltcr25.pdf);
      2026 payable 2027 MCV = $29,900 (2026lgcrno.pdf, Nov 20, 2026, SHA256 dbff66b4ea00). -/
def wiPropertyCalc (fullValue : Int) (propClass muniType : String)
    (hasImprovements primaryRes : Bool) (levyYear grossE8Ov sltcE8Ov schoolE8Ov : Int) : Int × Int × Int × Int × Int :=
  let cls := propClass.toLower
  let isHalfClass := cls == "undeveloped" || cls == "5" || cls == "agforest" || cls == "5m" || cls == "agricultural_forest"
  let assessed := if isHalfClass then divR .halfUp (fullValue * 5000) 10000 else fullValue
  let (dGross, dSltc) :=
    match muniType.toLower with
    | "town" => (1149000, 122000)
    | "village" => (1434000, 128000)
    | "city" => (1743000, 137000)
    | _ => (1468000, 130000)
  let grossE8 := if grossE8Ov > 0 then grossE8Ov else dGross
  let sltcE8 := if sltcE8Ov >= 0 then sltcE8Ov else dSltc
  let schoolE8 := if schoolE8Ov > 0 then schoolE8Ov else 702730
  let grossTax := divR .halfUp (assessed * grossE8) 100000000
  let sltc := divR .halfUp (assessed * sltcE8) 100000000
  let fdcMcv := if levyYear == 2026 then 9200 else 9000
  let lgcMcv := if levyYear == 2026 then 29900 else 27000
  let improved := hasImprovements && !isHalfClass
  let fdc := if improved && assessed > 0 then divR .halfUp (min assessed fdcMcv * schoolE8) 100000000 else 0
  let lgc := if primaryRes && improved && assessed > 0 then divR .halfUp (min assessed lgcMcv * schoolE8) 100000000 else 0
  let netTax := pos (grossTax - sltc - fdc - lgc)
  (assessed, grossTax, sltc, fdc + lgc, netTax)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (wiPropertyCalc 350000 "" "" true false 2025 0 (-1) 0).2.2.2.2 == 4620
#guard (wiPropertyCalc 350000 "" "" true true 2025 0 (-1) 0).2.2.2.2 == 4430
#guard (wiPropertyCalc 100000 "" "" false false 2025 0 (-1) 0).2.2.2.2 == 1338
#guard (wiPropertyCalc 100000 "undeveloped" "" true false 2025 0 (-1) 0).2.2.2.2 == 669
#guard (wiPropertyCalc 350000 "" "" true true 2026 0 (-1) 0).2.2.2.2 == 4408
#guard (wiPropertyCalc 20000 "" "" true true 2025 0 (-1) 0).2.2.2.2 == 64
#guard (wiPropertyCalc 350000 "" "city" true true 2025 0 (-1) 0).2.2.2.2 == 5368

def wiStatePropertyCharges (g : CanonGlobal) : List Charge :=
  let h := hr g
  if g.year != 2026 || TaxKernel.K.«usState».str h != "WI" then [] else
  let fullVal :=
    if TaxKernel.K.«homeValue».has h then pos (TaxKernel.K.«homeValue».int h)
    else if TaxKernel.K.«wiPropertyValue».has h then pos (TaxKernel.K.«wiPropertyValue».int h)
    else if TaxKernel.K.«wiAssessedValue».has h then pos (TaxKernel.K.«wiAssessedValue».int h)
    else if TaxKernel.K.«propertyValue».has h then pos (TaxKernel.K.«propertyValue».int h)
    else 0
  let ppVal := pos (TaxKernel.K.«wiPersonalPropertyValue».int h)
  let realCh : List Charge :=
    if fullVal <= 0 then [] else
    let propClass := TaxKernel.K.«wiPropertyClass».str h
    let muniType := TaxKernel.K.«wiMuniType».str h
    let hasImp :=
      if TaxKernel.K.«hasImprovements».has h then TaxKernel.K.«hasImprovements».bool h
      else if TaxKernel.K.«vacantLand».bool h then false
      else true
    let primaryRes := TaxKernel.K.«primaryResidence».bool h || TaxKernel.K.«homestead».bool h
    let levyYear := TaxKernel.K.«wiLevyYear».int h 2025
    let grossOv := pos (TaxKernel.K.«wiGrossRateE8».int h)
    let sltcOv := if TaxKernel.K.«wiSltcRateE8».has h then pos (TaxKernel.K.«wiSltcRateE8».int h) else -1
    let schoolOv := pos (TaxKernel.K.«wiSchoolRateE8».int h)
    let (assessed, grossTax, sltc, billCredits, netTax) :=
      wiPropertyCalc fullVal propClass muniType hasImp primaryRes levyYear grossOv sltcOv schoolOv
    [charge .propertyRecurrent "Wisconsin local general property tax (net of ch. 79 credits)" assessed id (fun _ => netTax)
      (event := "property") (level := .local)
      (statute := s!"Wis. Stat. §§ 70.32(1),(4), 79.10(4),(5),(5m): gross {grossTax} minus School Levy Credit {sltc} minus First Dollar/Lottery credits {billCredits} = {netTax}; WI DOR TVC 2025 (collected 2026) & certified 2025/2026 DOR MCV notices")]
  let ppCh : List Charge :=
    if ppVal <= 0 then [] else
    [charge .propertyRecurrent "Wisconsin personal property tax (exempt)" ppVal id (fun _ => 0)
      (event := "personal property") (level := .local)
      (statute := "Wis. Stat. § 70.111 (2023 WI Act 12, eff. Jan 1, 2024): all items of personal property exempt from taxation")]
  realCh ++ ppCh

def propertyCharges (g : CanonGlobal) : List Charge :=
  let ksHrProp : List Charge :=
    if g.year == 2026 && TaxKernel.K.«usState».str (hr g) == "KS" && TaxKernel.K.«property».has (hr g) then
      match ksPropertyCharge ((hr g).getObjValD TaxKernel.K.«property».name) "property" with
      | some ch => [ch]
      | none => []
    else []
  let ctHrProp : List Charge :=
    if (g.year == 2025 || g.year == 2026) && TaxKernel.K.«usState».str (hr g) == "CT"
        && (TaxKernel.K.«realPropertyValue».has (hr g) || TaxKernel.K.«dwellingValue».has (hr g) || TaxKernel.K.«vehicleValue».has (hr g)) then
      match ctPropertyCharge g.year (hr g) (hr g) "property" with
      | some ch => [ch]
      | none => []
    else []
  let topAssets := arr (g.raw.getObjValD TaxKernel.K.«assets».name)
  let nycExAbInput (j : Json) : Bool :=
    (nycRegion j || (TaxKernel.K.«usState».str j == "NY" && (TaxKernel.K.«city».str j == "New York" || TaxKernel.K.«city».str j == "NYC") && (TaxKernel.K.«taxClass».has j || TaxKernel.K.«billableAssessedValue».has j))) &&
    (TaxKernel.K.«coopAbatementEligible».bool j || TaxKernel.K.«j51ExemptAssessed».has j || TaxKernel.K.«j51Abatement».has j || TaxKernel.K.«exemption421aAssessed».has j || TaxKernel.K.«starExemptAssessed».has j)
  let propItems :=
    if !topAssets.isEmpty then topAssets
    else if g.year == 2026 then
      let hhAssets := arr ((hr g).getObjValD TaxKernel.K.«assets».name)
      if !hhAssets.isEmpty then hhAssets
      else if (nycRegion (hr g) && (TaxKernel.K.«coopCondo».bool (hr g) || TaxKernel.K.«section581Value».has (hr g) || TaxKernel.K.«marketValue».has (hr g) || TaxKernel.K.«billableAssessed».has (hr g) || TaxKernel.K.«assessed».has (hr g) || TaxKernel.K.«assessedValue».has (hr g))) || nycExAbInput (hr g) then [hr g]
      else if TaxKernel.K.«propertyState».has (hr g) &&
          (TaxKernel.K.«schoolDistrictLevy».bool (hr g) || TaxKernel.K.«disabledVeteran100Pct».bool (hr g)
            || StatesKeys.householdKeys.any (fun k => has (hr g) k)) then [hr g]
      else if TaxKernel.K.«usState».str (hr g) == "MS" && TaxKernel.K.«region».str (hr g) != "MS-DeSoto"
          && (msPropertyCharge g (if TaxKernel.K.«property».has (hr g) then (hr g).getObjValD TaxKernel.K.«property».name else hr g) "property").isSome then
        [msAttachPropState (if TaxKernel.K.«property».has (hr g) then (hr g).getObjValD TaxKernel.K.«property».name else hr g)]
      else []
    else []
  let nmHrProp : List Charge :=
    if g.year == 2026 && TaxKernel.K.«usState».str (hr g) == "NM" && (TaxKernel.K.«homeValue».has (hr g) || TaxKernel.K.«property».has (hr g)) then
      let src := if TaxKernel.K.«property».has (hr g) then (hr g).getObjValD TaxKernel.K.«property».name else hr g
      match nmPropertyCharge g src "property" with
      | some ch => [ch]
      | none => []
    else []
  let orHrProp : List Charge :=
    if (g.year == 2025 || g.year == 2026) && TaxKernel.K.«usState».str (hr g) == "OR"
        && (TaxKernel.K.«assessedValue».has (hr g) || TaxKernel.K.«realMarketValue».has (hr g)
            || TaxKernel.K.«homestead».bool (hr g) || TaxKernel.K.«verticalHousingExemption».bool (hr g)
            || TaxKernel.K.«nonprofitLowIncomeRental».bool (hr g) || TaxKernel.K.«multiUnitRentalExemption».bool (hr g)
            || TaxKernel.K.«homeStartLandExemption».bool (hr g) || TaxKernel.K.«historicSpecialAssessment».bool (hr g)
            || TaxKernel.K.«brownfieldExemption».bool (hr g)) then
      match orPropertyCharge g.year (hr g) (hr g) "property" with
      | some ch => [ch]
      | none => []
    else []
  ksHrProp ++ ctHrProp ++ nmHrProp ++ nyNonNycPropertyCharges g ++ orHrProp ++ wiStatePropertyCharges g ++ propItems.zipIdx.filterMap fun (j, i) =>
    let isNycExAb26 := g.year == 2026 && nycExAbInput j
    let isNyc := nycRegion j || isNycExAb26
    if !TaxKernel.K.«propertyState».has j && !isNyc then none else
    let st := TaxKernel.K.«propertyState».str j
    let v := pos (TaxKernel.K.«value».int j)
    let ev := s!"asset {i + 1}"
    if isNyc then
      let taxClass :=
        if TaxKernel.K.«region».str j == "US-NY-NYC" then
          let s := TaxKernel.K.«taxClass».str j
          if s != "" || !isNycExAb26 then s else toString (TaxKernel.K.«taxClass».int j 0)
        else match (TaxKernel.K.«region».str j).splitOn ":" with
        | ["NYC", cls, _] => cls
        | ["NYC", cls] => cls
        | _ =>
          if isNycExAb26 then
            let s := TaxKernel.K.«taxClass».str j
            if s != "" then s else toString (TaxKernel.K.«taxClass».int j 0)
          else ""
      -- ENG9 (2026-11-26): the 2026 key takes fiscal year 2026/27 (same convention as 2025 = FY 2025/26). Rates read
      -- by ENG9 on https://www.nyc.gov/site/finance/property/property-tax-rates.page on 26.11.2026: "Property tax
      -- rates for tax year 2026-27: Class 1 - 19.972%, Class 2 - 12.423%, Class 3 - 11.119%, Class 4 - 10.859%";
      -- 25/26: 19.843%, 12.439%, 11.108%, 10.848%.
      let fy := if g.year == 2026 then "2026/27" else "2025/26"
      let rate : Int :=
        if g.year == 2026 then
          (if taxClass == "1" then 19972 else if taxClass == "2" then 12423 else if taxClass == "3" then 11119 else if taxClass == "4" then 10859 else 0)
        else
          (if taxClass == "1" then 19843 else if taxClass == "2" then 12439 else if taxClass == "3" then 11108 else if taxClass == "4" then 10848 else 0)
      -- uso14 (2026-12-04): N.Y. Real Prop. Tax Law §§ 581, 1802 (TY 2026 / FY 2026-27): NYC Class 2 co-op/condo
      -- rental-income valuation ("State law mandates that condos and co-ops be valued as rental buildings", NYC DOF
      -- Class 2 Guide, https://www.nyc.gov/assets/finance/downloads/pdf/brochures/class_2_guide.pdf, SHA256 56b2655b...;
      -- "Tax class 2, 3, and 4: 45%" assessment ratio, https://www.nyc.gov/site/finance/property/property-determining-your-assessed-value.page,
      -- SHA256 b2128b38...; FY 2026-27 Class 2 rate 12.423%, https://www.nyc.gov/site/finance/property/property-tax-rates.page,
      -- SHA256 4b4c96ac...). Guarded to tax year 2026 and explicit coopCondo / section581Value / marketValue inputs.
      let coopCondo26 := g.year == 2026 && taxClass == "2" &&
        (TaxKernel.K.«coopCondo».bool j || TaxKernel.K.«section581Value».has j || TaxKernel.K.«marketValue».has j)
      let gross :=
        if coopCondo26 && !TaxKernel.K.«value».has j then
          if TaxKernel.K.«marketValue».has j then pos (TaxKernel.K.«marketValue».int j)
          else if TaxKernel.K.«section581Value».has j then pos (TaxKernel.K.«section581Value».int j)
          else v
        else v
      let assessed :=
        if g.year == 2026 && TaxKernel.K.«billableAssessed».has j then
          pos (TaxKernel.K.«billableAssessed».int j)
        else if coopCondo26 then
          if TaxKernel.K.«assessed».has j || TaxKernel.K.«assessedValue».has j then
            pos (TaxKernel.K.«assessed».int j (TaxKernel.K.«assessedValue».int j 0))
          else
            let mv := if TaxKernel.K.«section581Value».has j then pos (TaxKernel.K.«section581Value».int j)
                      else if TaxKernel.K.«marketValue».has j then pos (TaxKernel.K.«marketValue».int j)
                      else v
            bp mv 4500
        else
          pos (TaxKernel.K.«assessed».int j (TaxKernel.K.«assessedValue».int j v))   -- usbaws2: assessedValue alias
      -- uso12 (2026-12-04): N.Y. RPTL §§ 467 (SCHE), 459-c (DHE), 467-a (NYC Class 2 Co-op/Condo Abatement),
      -- §§ 1802, 1803-a (TY 2026-27 rates from https://www.nyc.gov/site/finance/property/property-tax-rates.page;
      -- SCHE/DHE from https://www.tax.ny.gov/pit/property/exemption/seniorexempt.htm & disablexempt.htm:
      -- up to 50% for income <= $50,000, sliding scale < $55,700 -> 20%, < $57,500 -> 10%, < $58,400 -> 5%;
      -- Co-op/Condo abatement from https://www.nyc.gov/site/finance/property/landlords-coop-condo.page:
      -- <= $50,000 -> 28.1%, <= $55,000 -> 25.2%, <= $60,000 -> 22.5%, > $60,000 -> 17.5%, with prevailing-wage check).
      -- Guarded to tax year 2026 and explicit sche / dhe / coopCondoAbatement inputs; unstated inputs unchanged.
      let nycExPct : Int :=
        if g.year != 2026 || !(TaxKernel.K.«sche».bool j || TaxKernel.K.«dhe».bool j) then 0
        else if TaxKernel.K.«exemptionPct».has j then min 65 (pos (TaxKernel.K.«exemptionPct».int j))
        else if TaxKernel.K.«income».has j then
          let inc := pos (TaxKernel.K.«income».int j)
          if inc ≤ 50000 then 50
          else if inc < 55700 then 20
          else if inc < 57500 then 10
          else if inc < 58400 then 5
          else 0
        else 50
      let nycTaxable :=
        if nycExPct > 0 then pos (assessed - divR .halfUp (assessed * nycExPct) 100)
        else assessed
      let coopAbatePermille : Int :=
        if g.year != 2026 || !TaxKernel.K.«coopCondoAbatement».bool j || taxClass != "2" then 0
        else if TaxKernel.K.«businessOwned».bool j then 0
        else if TaxKernel.K.«primaryResidence».has j && !TaxKernel.K.«primaryResidence».bool j then 0
        else
          let avg := if TaxKernel.K.«avgUnitAssessed».has j then pos (TaxKernel.K.«avgUnitAssessed».int j) else assessed
          let units := pos (TaxKernel.K.«units».int j)
          let pwFail := TaxKernel.K.«prevailingWage».has j && !TaxKernel.K.«prevailingWage».bool j &&
            ((units ≥ 30 && avg > 60000) || (units > 0 && units < 30 && avg > 100000))
          if pwFail then 0
          else if avg ≤ 50000 then 281
          else if avg ≤ 55000 then 252
          else if avg ≤ 60000 then 225
          else 175
      let baseTaxFn : Int → Int :=
        if coopCondo26 && TaxKernel.K.«taxRateBp».has j then
          fun b => bp b (TaxKernel.K.«taxRateBp».int j 0)
        else
          fun b => divR .down (b * rate) 100000
      let taxFn : Int → Int :=
        if coopAbatePermille > 0 then
          fun b =>
            let gt := baseTaxFn b
            pos (gt - divR .halfUp (gt * coopAbatePermille) 1000)
        else baseTaxFn
      -- uso47 (2026-12-04): N.Y. RPTL §§ 425 (STAR), 467-a (NYC Class 2 Co-op/Condo Abatement: 28.1% <= $50k,
      -- 25.2% $50,001-$55k, 22.5% $55,001-$60k, 17.5% > $60k; disallowed with J-51/421-a, >3 units, or LLC/sponsor),
      -- § 489 (J-51 exemption & abatement), § 421-a / NYC Admin. Code § 11-245 (TY 2026 / FY 2026-27;
      -- NYC DOF https://www.nyc.gov/site/finance/property/landlords-coop-condo.page SHA256 8ef29e1f...;
      -- NYS DTF STAR SHA256 19b2cf61...; NYC HPD J-51 SHA256 e6c21472... & 421-a SHA256 11e84947...).
      -- Guarded strictly to TY 2026 and explicit uso47 NYC exemption/abatement fields; all other NYC paths untouched.
      let billable26 := if isNycExAb26 && TaxKernel.K.«billableAssessedValue».has j then pos (TaxKernel.K.«billableAssessedValue».int j) else nycTaxable
      let j51Ex26 := if isNycExAb26 then pos (TaxKernel.K.«j51ExemptAssessed».int j) else 0
      let ex421a26 := if isNycExAb26 then pos (TaxKernel.K.«exemption421aAssessed».int j) else 0
      let starEx26 := if isNycExAb26 then pos (TaxKernel.K.«starExemptAssessed».int j) else 0
      let j51Abate26 := if isNycExAb26 then pos (TaxKernel.K.«j51Abatement».int j) else 0
      let finalTaxable := if isNycExAb26 then pos (billable26 - (j51Ex26 + ex421a26 + starEx26)) else nycTaxable
      let coopAbateOk26 :=
        isNycExAb26 && taxClass == "2" && TaxKernel.K.«coopAbatementEligible».bool j &&
        j51Ex26 == 0 && j51Abate26 == 0 && ex421a26 == 0 && !TaxKernel.K.«receivingJ51Or421a».bool j &&
        (!TaxKernel.K.«unitsOwned».has j || TaxKernel.K.«unitsOwned».int j <= 3) && !TaxKernel.K.«isLlcOrSponsor».bool j
      let avgAv26 := if TaxKernel.K.«avgAssessedValue».has j then pos (TaxKernel.K.«avgAssessedValue».int j) else billable26
      let coopPermille26 : Int :=
        if !coopAbateOk26 then 0
        else if avgAv26 ≤ 50000 then 281
        else if avgAv26 ≤ 55000 then 252
        else if avgAv26 ≤ 60000 then 225
        else 175
      let finalTaxFn : Int → Int :=
        if isNycExAb26 then
          fun b =>
            let gt := baseTaxFn b
            let ca := if coopPermille26 > 0 then divR .halfUp (gt * coopPermille26) 1000 else 0
            pos (gt - ca - j51Abate26)
        else taxFn
      let finalGross := if isNycExAb26 && gross == 0 then billable26 else gross
      let stNote :=
        if isNycExAb26 then
          s!"N.Y. RPTL §§ 425, 467-a, 489, 421-a; NYC Admin. Code § 11-245; NYC DOF FY {fy} Class {taxClass} (co-op/condo abatement {coopPermille26}/1000, J-51/421-a/STAR exemptions & J-51 abatement): https://www.nyc.gov/site/finance/property/landlords-coop-condo.page; https://www.nyc.gov/site/finance/property/property-tax-rates.page."
        else if coopCondo26 then
          s!"N.Y. RPTL §§ 581, 1801-1803 (NYC Class 2 co-op/condo rental-income valuation and 45% level of assessment); NYC DOF Property Tax Rates FY {fy} Class 2 (12.423% default or supplied taxRateBp): https://www.nyc.gov/site/finance/property/property-tax-rates.page; https://www.nyc.gov/site/finance/property/property-determining-your-assessed-value.page."
        else if nycExPct > 0 || coopAbatePermille > 0 then
          s!"N.Y. RPTL §§ 1802, 1803-a, 467, 459-c, 467-a; NYC DOF FY {fy} Class {taxClass} (exemption {nycExPct}%, co-op/condo abatement {coopAbatePermille}/1000): https://www.nyc.gov/site/finance/property/property-tax-rates.page; https://www.nyc.gov/site/finance/property/landlords-coop-condo.page."
        else
          s!"N.Y. RPTL §§ 1801-1803 (special assessing units and class base proportions); New York City DOF, Property Tax Rates by Class, fiscal year {fy}, class {taxClass}: https://www.nyc.gov/site/finance/property/property-tax-rates.page (2025/26 also https://data.cityofnewyork.us/resource/7zb8-7bpk.csv). The supplied assessed value is the tax base; assessment, exemption and abatement eligibility are not recomputed."
      if (g.year != 2025 && g.year != 2026) || rate == 0 then none else
        some (charge .propertyRecurrent s!"Real property tax (New York City, class {taxClass})" finalGross (fun _ => finalTaxable) finalTaxFn
          (event := ev) (level := .local)
          (statute := stNote))
    else if st == "FL" then
      if FloridaHomestead.requested j then
        match FloridaHomestead.chargeFor g.year j ev with
        | some ch => some ch
        | none =>
          if flSchoolApproved26 g.year j then
            -- uso13 (2026-12-04): Fla. Stat. § 196.031(1)(a) (2026, fl_senate_2026_196.031.body, SHA256 13143c2d...):
            -- $25,000 school-district homestead exemption with decimal millage support (e.g. 5.748 mills).
            let assessed := pos (TaxKernel.K.«flAssessedValue».int j)
            let ex := if TaxKernel.K.«homestead».bool j then min 25000 assessed else 0
            let av := pos (assessed - ex)
            let milliMills := pos (jsonNumScaled j "millage" 3 18000)
            some (charge .propertyRecurrent "Ad valorem tax (Florida)" assessed (fun _ => av)
              (fun b => divR .down (b * milliMills) 1000000) (event := ev) (level := .local)
              (statute := "Fla. Stat. § 196.031(1)(a), 2026 (official Senate edition, SHA256 13143c2d...): 'exemption from all taxation, except for assessments for special benefits, up to the assessed valuation of $25,000'; approved school-district levy with decimal millage"))
          else none
      else if g.year == 2026 && (TaxKernel.K.«priorAssessedValue».has j || TaxKernel.K.«justValue».has j) then
        -- uso13 (2026-12-04): Fla. Stat. § 193.155(1) (Save Our Homes cap: lesser of 3% or CPI-U = 2.7% for 2026 per FL DOR
        -- Revised Jan 2026 bulletin, SHA256 dd22d6f5..., applies to ALL levies including school levies);
        -- Fla. Stat. §§ 193.1554(2)-(3), 193.1555(2)-(3) (10% non-homestead cap applies 'For all levies other than school district levies').
        let jv := pos (TaxKernel.K.«justValue».int j v)
        let prior := pos (TaxKernel.K.«priorAssessedValue».int j jv)
        let isHome := TaxKernel.K.«homestead».bool j
        let isSchool := TaxKernel.K.«schoolDistrictLevy».bool j
        let assessed :=
          if isHome then
            let cpiBp := min 300 (TaxKernel.K.«cpiBp».int j 270)
            let soh := min jv (prior + bp prior cpiBp)
            pos (soh - min 500000 (pos (TaxKernel.K.«portedDifferential».int j)))
          else if isSchool then
            jv
          else
            min jv (prior + bp prior 1000)
        if flHomesteadUnresolved j assessed then none else
        let homesteadExemption :=
          if !isHome then 0
          else if isSchool then min 25000 assessed
          else if assessed ≤ 75000 then min 25000 assessed + pos (assessed - 50000)
          else 50000
        let av := pos (assessed - homesteadExemption)
        let milliMills := pos (jsonNumScaled j "millage" 3 18000)
        some (charge .propertyRecurrent "Ad valorem tax (Florida)" jv (fun _ => av)
          (fun b => divR .down (b * milliMills) 1000000) (event := ev) (level := .local)
          (statute := "Fla. Stat. § 193.155(1) (2026 Save Our Homes cap: lesser of 3% or 2.7% CPI-U per FL DOR Jan 2026 bulletin, applies to all levies including school levies); §§ 193.1554(3), 193.1555(3) (10% non-homestead cap applies only to non-school levies); § 196.031(1)(a) ($25,000 school homestead exemption)"))
      else
      let cap := min 300 (TaxKernel.K.«cpiBp».int j 290)
      let b0 := pos (TaxKernel.K.«baseYearValue».int j v)
      let soh := if TaxKernel.K.«homestead».bool j then min v (Nat.repeat (fun x => x + bp x cap) (TaxKernel.K.«yearsSinceBase».nat j 0) b0) else v
      let assessed := pos (soh - min 500000 (pos (TaxKernel.K.«portedDifferential».int j)))
      -- Fla. Stat. 196.031(1)(a)-(b), 2025 and 2026: "up to the assessed valuation of $25,000";
      -- "on the assessed valuation greater than $50,000 ... other than school district levies".
      -- Both official versions read 2026-11-28; annual positive indexing cannot bind below $75,000.
      -- schoolDistrictLevy is an eligibility fact; supplied millage does not identify a school levy.
      -- Fla. Stat. 196.031(1)(a): "except for assessments for special benefits".
      -- (1)(b): "other than school district levies"; "shall be adjusted annually".
      -- Both 2025/2026: missing levy classification or unsupported assessed/entitlement facts are unresolved.
      if flHomesteadUnresolved j assessed then none else
      let homesteadExemption :=
        if !TaxKernel.K.«homestead».bool j then 0
        else if TaxKernel.K.«schoolDistrictLevy».bool j then min 25000 assessed
        else if assessed ≤ 75000 then min 25000 assessed + pos (assessed - 50000)
        else 50000
      let av := pos (assessed - homesteadExemption)
      some (charge .propertyRecurrent "Ad valorem tax (Florida)" v (fun _ => av) (fun b => divR .down (b * TaxKernel.K.«millage».int j 18) 1000) (event := ev) (level := .local)
        (statute := "Fla. Stat. § 196.031(1)(a)-(b), 2025/2026 (homestead: first $25,000; additional assessed valuation above $50,000 for non-school levies; schoolDistrictLevy must classify each affected levy; unresolved classification, derived homestead amounts above $75,000 and special-benefit assessments are excluded with grade C); Fla. Const. art. VII § 4(d) (assessment limitation and portability); millage from the line"))
    else if st == "NJ" then
      let f := j.getObjValD TaxKernel.K.«farmland».name
      let acres := TaxKernel.K.«acres».int f 0
      let ok := TaxKernel.K.«farmland».has j && acres ≥ 5 && TaxKernel.K.«farmSales».int f 0 ≥ 1000 + 5 * pos (acres - 5)
      some (charge .propertyRecurrent "Property tax (New Jersey)" v (fun _ => if ok then pos (TaxKernel.K.«agriculturalValue».int f) else v) (fun b => bp b (TaxKernel.K.«taxRateBp».int j 200))
        (event := ev) (level := .local) (statute := "N.J.S.A. 54:4-23.2, 23.3, 23.5 (land actively devoted to agriculture, at least 5 acres and $1,000 of sales plus $5 an acre above 5: assessed at its agricultural value)"))
    else if st == "NYC" then
      let mv := if TaxKernel.K.«section581Value».has j then pos (TaxKernel.K.«section581Value».int j) else v
      some (charge .propertyRecurrent "Real property tax (New York City, class 2)" v (fun _ => bp mv 4500) (fun b => bp b (TaxKernel.K.«taxRateBp».int j 1244))
        (event := ev) (level := .local) (statute := "N.Y. RPTL § 581 (condominiums and co-operatives valued as if rental property), § 1802 (class 2 assessed at 45 %); tax rate from the line (FY 2026 class 2 about 12.44 %)"))
    else if tnMetroCandidate j then
      if !tnMetroKnown j g.year then none else
        let assessed := pos (TaxKernel.K.«assessmentValue».int j)
        let fy := if g.year == 2025 then "2025-2026" else "2026-2027"
        some (charge .propertyRecurrent "Nashville/Davidson Metropolitan property levy" assessed id
          (fun b => divR .halfUp (b * tnMetroRate j) 100000)
          (event := ev) (level := .local)
          (statute := s!"MetropolitanNashville/DavidsonCounty,{if g.year == 2025 then "BL2025-834" else "BL2026-1378"}Sections1-2,FY{fy}:GSD2.782per100lawful taxableassessedvalue;USDadds0.032per100,combined2.814per100;district and taxable assessment inputs;localordinaryratecomponent,integerUSDdisplayrounding"))
    else if st == "MS" && TaxKernel.K.«region».str j == "MS-DeSoto"
        && (g.year == 2025 || g.year == 2026) && TaxKernel.K.«kind».str j == "realEstate"
        && TaxKernel.K.«assessmentValue».has j && TaxKernel.K.«assessmentValue».int j >= 0
        && mdOnlyKeys j [TaxKernel.K.«id».name, TaxKernel.K.«region».name, TaxKernel.K.«kind».name, TaxKernel.K.«value».name, TaxKernel.K.«propertyState».name, TaxKernel.K.«assessmentValue».name, TaxKernel.K.«millage».name]
        && (!TaxKernel.K.«millage».has j || (j.getObjValD TaxKernel.K.«millage».name).compress == "80.74") then
      let assessed := TaxKernel.K.«assessmentValue».int j
      -- DeSoto Board of Supervisors, Sep2,2025 G.1.b and Sep8,2026 G.1, pp2-3:
      -- "overall total at 80.74"; "approve the total county-wide millage of 80.74".
      -- County-wide ordinary levy only; assessment is supplied, separate district/municipal levies excluded.
      -- 80.74 mills = 8074/100000 of assessment; retain decimal precision until final dollar truncation.
      some (charge .propertyRecurrent "Property tax (MS)" v (fun _ => assessed)
        (fun b => divR .down (b * 8074) 100000) (event := ev) (level := .local)
        (statute := s!"DeSoto County Mississippi Board of Supervisors, {if g.year == 2025 then "2025-09-02 G.1.b FY2025-26" else "2026-09-08 G.1 FY2026-27"}, pp2-3: adopted county-wide80.74mills; independently supplied taxable assessed value; separate municipal/fire/drainage/timber levies and valuation/relief not determined; whole-dollar interface truncation"))
    else if st == "MS" && g.year == 2026 && TaxKernel.K.«region».str j != "MS-DeSoto"
        && (TaxKernel.K.«countyMills».has j || TaxKernel.K.«municipalMills».has j || TaxKernel.K.«schoolMills».has j || TaxKernel.K.«specialDistrictMills».has j
            || TaxKernel.K.«millageHundredths».has j || TaxKernel.K.«propertyClass».has j || TaxKernel.K.«trueValue».has j || TaxKernel.K.«marketValue».has j
            || TaxKernel.K.«seniorOrDisabled».has j || TaxKernel.K.«age65OrDisabled».has j || TaxKernel.K.«totallyDisabled».has j
            || TaxKernel.K.«disabledVeteran100».has j || TaxKernel.K.«veteran90Plus».has j || TaxKernel.K.«activeDutySurvivingSpouse».has j
            || TaxKernel.K.«homestead».has j || TaxKernel.K.«homesteadTier2».has j || TaxKernel.K.«homesteadTier3».has j || TaxKernel.K.«millage».has j) then
      msPropertyCharge g j ev
    else if st == "LA" then
      some (charge .propertyRecurrent "Ad valorem tax (Louisiana, industrial property)" v (fun b => bp (bp b 1500) (BP - clamp 0 BP (TaxKernel.K.«itepExemptBp».int j 0))) (fun b => divR .down (b * TaxKernel.K.«millage».int j 100) 1000)
        (event := ev) (level := .local) (statute := "La. Const. art. VII § 18 (B) (industrial property assessed at 15 %), § 21 (F) (industrial tax exemption contracts: the exempt share from the line, 80 % under the 2018 rules)"))
    else if st == "KS" && g.year == 2026 && (TaxKernel.K.«type».has j || TaxKernel.K.«propertyClass».has j || TaxKernel.K.«marketValue».has j) then
      ksPropertyCharge j ev
    else if st == "CT" && (g.year == 2025 || g.year == 2026)
        && (TaxKernel.K.«realPropertyValue».has j || TaxKernel.K.«dwellingValue».has j || TaxKernel.K.«vehicleValue».has j
            || TaxKernel.K.«ptDisabledVeteran».has j || TaxKernel.K.«veteranDisabilityPct».has j || TaxKernel.K.«wartimeVeteran».has j) then
      ctPropertyCharge g.year j (hr g) ev
    else if st == "NM" && g.year == 2026 then
      nmPropertyCharge g j ev
    else if st == "TX" && g.year == 2026 && TaxKernel.K.«schoolDistrictLevy».bool j then
      txSchoolPropertyCharge26 j (hr g) ev
    else if st == "VT" && g.year == 2026 &&
        (TaxKernel.K.«leasedDays».has j || TaxKernel.K.«householdIncome».has j || TaxKernel.K.«districtPerPupilSpending».has j || TaxKernel.K.«schoolDistrictLevy».bool j) then
      vtEdPropertyCharge26 j ev
    else if st == "TN" && !(TaxKernel.K.«millage».has j && TaxKernel.K.«assessmentValue».has j) then
      -- usbaws2 (2026-11-30): outside the Davidson Metro ordinances no Tennessee county or city levy is read; the
      -- local rate (millage) and the lawful assessment are facts to supply. No placeholder rate (tnLocalNotes).
      none
    else
      some (charge .propertyRecurrent s!"Property tax ({st})" v (fun _ => pos (TaxKernel.K.«assessmentValue».int j v)) (fun b => divR .down (b * TaxKernel.K.«millage».int j 40) 1000)
        (event := ev) (level := .local) (statute := "the state's market (true cash) value standard: the value the assessment adopts (assessmentValue, default the market value) times the millage"))

/-! ## Company taxes -/

def companyCharges (g : CanonGlobal) (prev : List Charge) : List Charge :=
  let c := co g
  let y := g.year
  let tx := c.getObjValD TaxKernel.K.«txFranchise».name
  let sc := c.getObjValD TaxKernel.K.«stateCit».name
  let nb := c.getObjValD TaxKernel.K.«nyBrownfield».name
  let hc := c.getObjValD TaxKernel.K.«caHiringCredit».name
  let ui := c.getObjValD TaxKernel.K.«caUi».name
  -- usb3b 30 Nov: the computation moved to TexasTaxes.franchiseCharges (same figure when its new keys are absent)
  (if !TaxKernel.K.«txFranchise».has c then [] else TexasTaxes.franchiseCharges y tx)
  ++ (if y == 2026 && TaxKernel.K.«guEmployerWithholding».has c then guEmployerWithholdingCharges g (c.getObjValD TaxKernel.K.«guEmployerWithholding».name) else [])
  ++ (if !TaxKernel.K.«state».has sc then (if TaxKernel.K.«usState».str c == "PA" && (TaxKernel.K.«corporateIncome».has c || TaxKernel.K.«affiliateIntangibleExpense».has c || TaxKernel.K.«affiliateInterestExpense».has c || TaxKernel.K.«paGrossReceipts».has c || TaxKernel.K.«domesticResearchExpensing».has c || TaxKernel.K.«foreignResearchExpensing».has c || TaxKernel.K.«qualifiedProductionProperty».has c || TaxKernel.K.«sec163jObbbaAdjustment».has c) then PaPit.cnitCharges g c else []) else if TaxKernel.K.«state».str sc == "PA" then PaPit.cnitCharges g sc else  -- usb1 30 Nov 2026: PA CNIT in UsGlobal/PaPit.lean
    let st := TaxKernel.K.«state».str sc
    let inc := pos (TaxKernel.K.«income».int sc)
    let add := if st == "PA" && !TaxKernel.K.«addBackRulesBefore2015».bool sc then pos (TaxKernel.K.«intangibleExpensesToAffiliates».int sc) else 0
    let r : Int := if st == "PA" then (if y ≥ 2026 then 749 else 799) else if st == "DE" then (if TaxKernel.K.«delawareHolding».bool sc then 0 else 870) else 0
    [charge .cit s!"State corporate income tax ({st})" inc (fun b => b + add) (fun b => bp b r) (level := .state)
      (statute := "72 P.S. § 7402 (b) (Pennsylvania 7.99 % in 2025, 7.49 % in 2026), § 7401 (3) 1. (t) (intangible expenses paid to affiliates added back, from 2015; before: `addBackRulesBefore2015`); 30 Del. C. § 1902 (a) (8.7 %), (b) (8) (companies confined to maintaining and managing intangible investments exempt)")])
  ++ (if !TaxKernel.K.«nyBrownfield».has c then [] else
    let cr := bp (pos (TaxKernel.K.«sitePreparation».int nb)) (TaxKernel.K.«sitePrepRateBp».int nb 2200) + min 35000000 (bp (pos (TaxKernel.K.«tangibleProperty».int nb)) (TaxKernel.K.«tangibleRateBp».int nb 1000))
    [flatCharge .cit "New York brownfield redevelopment tax credit" (-cr) (level := .state)
      (statute := "N.Y. Tax Law § 21: site preparation component (22 % to 50 %) and tangible property component (10 % to 24 %, capped at $35 million), refundable")])
  ++ (if !TaxKernel.K.«caHiringCredit».has c then [] else
    let w := pos (TaxKernel.K.«qualifiedWages».int hc)
    let old := TaxKernel.K.«enterpriseZoneRulesBefore2014».bool hc
    let assessed := sumInts ((prev.filter (fun ch => ch.isId AmerCommon.corpCitId && ch.level == .state)).map (·.due))
    let used := min (pos (assessed - 800)) (bp w (if old then 5000 else 3500))
    [flatCharge .cit "California hiring credit" (-used) (level := .state)
      (statute := if old then "R&TC § 23622.7 (enterprise zone hiring credit, 50 % of qualified wages in the first year; repealed by AB 93 from 2014)" else "R&TC § 23626 (New Employment Credit: 35 % of qualified wages in designated census tracts and former enterprise zones)")])
  ++ (if !TaxKernel.K.«caUi».has c then [] else
    let n := pos (TaxKernel.K.«employees».int ui)
    let transfer := TaxKernel.K.«transferFromCommonOwner».bool ui && !TaxKernel.K.«rulesBefore2005».bool ui
    -- usb1 30 Nov 2026: Cal. UIC § 977 (c): rate obtained by evasion -> maximum rate (5.4 %, § 977 (a) table) plus 2 %
    let r := if TaxKernel.K.«sutaEvasion».bool ui then 740 else if TaxKernel.K.«newEmployer».bool ui && !transfer then 340 else TaxKernel.K.«experienceRateBp».int ui 340
    [charge .sscEmployer "California UI (employer, optional input)" (n * 7000) id (fun b => bp b r) (level := .state)
      (statute := "Cal. UIC § 977 (a) (3.4 % for a new employer), §§ 982-985 (experience rates), § 977 (c) (maximum rate plus 2 % after evasion, `sutaEvasion`), § 1061 (b) (an employer acquiring the business or workforce of one under common ownership takes its reserve account; before 2005: `rulesBefore2005`); wages to $7,000 a worker")])
  ++ (if !TaxKernel.K.«seattleBo».has c then [] else
    -- SMC §§ 5.45.050.C/F, 5.45.100.W, 5.45.105.A/B, 5.55.040.D; Ord 127259 §§ 3-5, Ord 127267 § 1
    -- Held official copy: exchange/law/US/seattle_ord127259.body (Ord 127259 § 5, eff. Jan 1, 2026):
    --   SMC 5.45.105.A: "Credit for comprehensive cancer centers. Persons taxable under Section 5.45.050 that receive
    --     gross receipts that are exempt from state business and occupation tax under RCW 82.04.4265 shall be allowed a
    --     credit against those taxes equal to the amount of gross receipts that is exempt from state business and
    --     occupation tax under RCW 82.04.4265 multiplied by: the rate of the tax for that business, minus the rate
    --     immediately preceding the effective date of this ordinance."
    --   SMC 5.45.105.B: "Credit for pediatric hospitals. Nonprofit hospitals specializing primarily in pediatric medicine
    --     taxable under Section 5.45.050 shall be allowed a credit against those taxes equal to the amount of gross receipts
    --     that is taxable under Section 5.45.050 multiplied by: the rate of the tax for that business, minus the rate
    --     immediately preceding the effective date of this ordinance. ... 2. The calculation of the credit applies solely
    --     to gross receipts from hospital services and shall not include gross receipts from retail, wholesale, or
    --     manufacturing business activity."
    let sb := c.getObjValD TaxKernel.K.«seattleBo».name
    let cl := TaxKernel.K.«classification».str sb
    let rev :=
      if TaxKernel.K.«turnover».has c then pos (TaxKernel.K.«turnover».int c)
      else if TaxKernel.K.«grossReceipts».has sb then pos (TaxKernel.K.«grossReceipts».int sb)
      else pos (TaxKernel.K.«grossReceipts».int c) -- SMC § 5.45.100.W: "gross receipts"
    -- usbaws1 30 Nov 2026: SMC 5.45.050 A (extracting), B (manufacturing), C (retailing, wholesaling), D (printing,
    -- processing for hire): Ord 127267 "through December 31, 2025, by the rate of .00222, and beginning January 1, 2026,
    -- through December 31, 2032, by the rate of .00342"
    let isRetail := (["retail", "wholesale", "wholesaling", "retailing", "extracting", "manufacturing", "printing", "processingForHire"] : List String).contains cl
    let isServices := cl == "services"
    if !(isRetail || isServices) then [] else
    -- Ord 127259 § 3: through 2025 exempt if gross < $100,000; from 2026 deduction of $2,000,000
    -- SMC 5.45.050.C (retail 0.00222 through 2025, 0.00342 from 2026); .F (services 0.00427 through 2025, 0.00658 from 2026)
    let exempt2025 := y ≤ 2025 && decide (rev < 100000)
    let base := if y ≥ 2026 then pos (rev - 2000000) else rev
    -- Ord 127267 § 1: rates per 100,000 of gross receipts
    let rate100k : Int := if isRetail then (if y ≥ 2026 then 342 else 222) else (if y ≥ 2026 then 658 else 427)
    let tax := if exempt2025 then 0 else divR .down (base * rate100k) 100000
    -- Ord 127259 § 5 (SMC § 5.45.105, eff. 2026): rate increase is 0.00120 (retail/mfg/wholesale) or 0.00231 (services)
    let diff100k : Int := if isRetail then 120 else 231
    let cancerCredit :=
      if y ≥ 2026 then divR .down (pos (TaxKernel.K.«cancerCenterExemptReceipts».int sb) * diff100k) 100000 else 0
    let pedReceipts :=
      if !(y ≥ 2026 && isServices) then 0
      else if TaxKernel.K.«pediatricHospitalServicesReceipts».has sb then pos (TaxKernel.K.«pediatricHospitalServicesReceipts».int sb)
      else if TaxKernel.K.«pediatricHospital».bool sb then base
      else 0
    let pedCredit := if y ≥ 2026 && isServices then divR .down (pedReceipts * diff100k) 100000 else 0
    let credit := if y ≥ 2026 then min tax (cancerCredit + pedCredit) else 0
    let due := pos (tax - credit)
    [flatCharge .other s!"Seattle B&O tax ({cl})" due (level := .local)
      (statute := s!"SMC §§5.45.050.{if isRetail then "C" else "F"},5.45.100.W,5.45.105,5.55.040.D;Ord127259§§3-5,Ord127267§1;Seattle,WA,municipal;{y};{if isRetail then "retail" else "services"} rate {rate100k}/100000 on{if y ≥ 2026 then " gross less $2,000,000 deduction" else " gross receipts"}{if credit > 0 then s!"; SMC 5.45.105 credit ${credit}" else ""}{if y ≤ 2025 then "; exempt below $100,000" else ""}")])

/-! ## Pennsylvania ordinary annual truck registration -/

/-- Upper registered gross/combination weight in pounds, one-year regular fee before
July 2025, and one-year regular fee from July 2025. 75 Pa.C.S. §§ 1904(c)(3),
1916(a)(1); PennDOT MV-70S (4-25) p. 7, (7-25) p. 7, (4-26) p. 7.
The original English row words and each amount are adjacent in the cited owner
source extract `pa_truck_fee_extract_20261126.json`. -/
def paTruckAmounts : List (Int × Int × Int) :=
  [(5000, 77, 82), (7000, 105, 111), (9000, 202, 214),
   (10000, 262, 278), (11000, 262, 278), (14000, 398, 423),
   (17000, 472, 501), (21000, 582, 618), (26000, 664, 705),
   (30000, 774, 822), (33000, 930, 988), (36000, 1018, 1081),
   (40000, 1077, 1144), (44000, 1144, 1215), (48000, 1232, 1308),
   (52000, 1356, 1440), (56000, 1446, 1535), (60000, 1638, 1739),
   (64000, 1831, 1944), (68000, 1910, 2028), (73280, 2051, 2178),
   (76000, 2618, 2780), (78000, 2676, 2841), (78500, 2705, 2872),
   (79000, 2735, 2904), (80000, 2764, 2935)]

def paTruckAmount? (weight : Int) (july2025OrLater : Bool) : Option Int :=
  if weight ≤ 0 then none else
    (paTruckAmounts.find? (fun row => decide (weight ≤ row.1))).map fun row =>
      if july2025OrLater then row.2.2 else row.2.1

/-- The 2025 PennDOT table distinguishes registration expiry on/before 30 June
from July onward. In 2026 the registration date selects the current payable table. -/
def paTruckPeriod? (g : CanonGlobal) (a : Json) : Option Bool :=
  if g.year == 2025 then
    match dateKey? (TaxKernel.K.«usPaRegistrationExpiryDate».str a) with
    | some d =>
      if decide (dateKey "2025-01-01" ≤ d ∧ d ≤ dateKey "2025-06-30") then some false
      else if decide (dateKey "2025-07-01" ≤ d ∧ d < dateKey "2027-07-01") then some true
      else none
    | none => none
  else if g.year == 2026 then
    match dateKey? (TaxKernel.K.«usPaRegistrationDate».str a) with
    | some d => if decide (dateKey "2026-01-01" ≤ d ∧ d ≤ dateKey "2026-12-31") then some true else none
    | none => none
  else none

def paTruckCharges (g : CanonGlobal) : List Charge :=
  (arr (g.raw.getObjValD TaxKernel.K.«assets».name)).zipIdx.filterMap fun (a, i) =>
    let category := TaxKernel.K.«usPaVehicleCategory».str a
    if TaxKernel.K.«kind».str a != "vehicle" || TaxKernel.K.«region».str a != "PA"
        || !(category == "truck" || category == "truckTractor")
        || TaxKernel.K.«usPaRegistrationMonths».int a != 12
        || !TaxKernel.K.«usPaOrdinaryFullAnnualRegistration».bool a
        || !TaxKernel.K.«usPaNoExemptionOrSpecialClass».bool a
        || !TaxKernel.K.«usPaStateFeeOnly».bool a then none
    else
      match paTruckPeriod? g a with
      | none => none
      | some post =>
        (paTruckAmount? (TaxKernel.K.«usPaRegisteredGrossWeightPounds».int a) post).map fun fee =>
          flatCharge .useOfGoods "Pennsylvania annual truck registration fee" fee
            (event := s!"asset {i + 1}") (level := .state)
            (statute := if post then
              "75 Pa.C.S. §§ 1904(c)(3), 1916(a)(1); PennDOT MV-70S (7-25), p. 7, ordinary one-year truck fee (also MV-70S (4-26))"
              else "75 Pa.C.S. §§ 1904(c)(3), 1916(a)(1); PennDOT MV-70S (4-25), p. 7, ordinary one-year truck fee before July 2025")

/-- 75 Pa.C.S. § 1901(c)(16) (retired-status processing fee: $11 before Jul 2025, $12 Jul 2025-2026;
income limit $29,906 in 2025, $30,778 in 2026 per PennDOT MV-70S (4-26), 1 vehicle <= 9,000 lbs)
and 75 Pa.C.S. § 1901(c)(17)-(23) ($0 exempt for 100% disabled veterans, ex-POWs, Medal of Honor, Purple Heart). -/
def paVehicleSpecialCharges (g : CanonGlobal) : List Charge :=
  if g.year < 2025 then [] else
  let h := hr g
  let assets := arr (g.raw.getObjValD TaxKernel.K.«assets».name) ++ arr (h.getObjValD TaxKernel.K.«assets».name)
  let retiredFlag (a : Json) := TaxKernel.K.«retired».bool h || TaxKernel.K.«retired».bool g.raw || TaxKernel.K.«retired».bool a
  let exemptFlag (a : Json) :=
    TaxKernel.K.«disabledVeteran100Pct».bool h || TaxKernel.K.«disabledVeteran100Pct».bool g.raw || TaxKernel.K.«disabledVeteran100Pct».bool a
    || TaxKernel.K.«exPow».bool h || TaxKernel.K.«exPow».bool g.raw
    || TaxKernel.K.«medalOfHonor».bool h || TaxKernel.K.«medalOfHonor».bool g.raw
    || TaxKernel.K.«purpleHeart».bool h || TaxKernel.K.«purpleHeart».bool g.raw
  let incVal : Int :=
    if TaxKernel.K.«income».has h then TaxKernel.K.«income».int h
    else if TaxKernel.K.«income».has g.raw then TaxKernel.K.«income».int g.raw
    else sumInts ((arr (h.getObjValD TaxKernel.K.«people».name) ++ arr (g.raw.getObjValD TaxKernel.K.«people».name)).map (fun p => TaxKernel.K.«wages».int p + TaxKernel.K.«pension».int p + TaxKernel.K.«otherIncome».int p + TaxKernel.K.«interest».int p + TaxKernel.K.«dividends».int p))
  let retLimit : Int := if g.year ≥ 2026 then 30778 else 29906
  assets.zipIdx.filterMap fun (a, i) =>
    let knd := TaxKernel.K.«kind».str a
    if (knd != "vehicle" && knd != "") || TaxKernel.K.«region».str a != "PA"
        || TaxKernel.K.«usPaRegisteredGrossWeightPounds».has a
        || !(retiredFlag a || exemptFlag a) then none
    else if exemptFlag a then
      some (flatCharge .useOfGoods "Pennsylvania vehicle registration fee (exempt status)" 0
        (event := s!"asset {i + 1}") (level := .state)
        (statute := "75 Pa.C.S. § 1901(c)(17)-(23); PennDOT MV-70S (4-26): exempt registration for totally disabled veterans, ex-POWs, Medal of Honor and Purple Heart recipients"))
    else
      let wt := TaxKernel.K.«grossWeightPounds».int a (TaxKernel.K.«weightPounds».int a 0)
      let cat := TaxKernel.K.«vehicleCategory».str a (TaxKernel.K.«category».str a "")
      let postJul25 := g.year ≥ 2026 || !TaxKernel.K.«beforeJuly2025».bool a
      let qualifies := incVal ≤ retLimit && wt ≤ 9000
      if qualifies then
        let fee : Int := if postJul25 then 12 else 11
        some (flatCharge .useOfGoods "Pennsylvania retired-status vehicle registration processing fee" fee
          (event := s!"asset {i + 1}") (level := .state)
          (statute := "75 Pa.C.S. § 1901(c)(16); PennDOT MV-70S (4-26): retired-status processing fee ($12 from Jul 2025, $11 prior) for one vehicle <= 9,000 lbs with total income <= $30,778 (2026) / $29,906 (2025)"))
      else
        let ordFee : Int :=
          if cat == "truck" || cat == "truckTractor" then
            (paTruckAmount? (if wt > 0 then wt else 5000) postJul25).getD 82
          else 48
        some (flatCharge .useOfGoods "Pennsylvania annual vehicle registration fee" ordFee
          (event := s!"asset {i + 1}") (level := .state)
          (statute := "75 Pa.C.S. §§ 1901(c)(16), 1912, 1916(a)(1); PennDOT MV-70S (4-26): ordinary annual registration fee where retired-status income or weight limit is exceeded"))

/-- Fairfax County adopted General Fund Property Tax Rates FY2026/2027:
"Personal Property" "$4.57" "per $100 assessed valuation".
Adopted revenue overview FY2026: "51.0 percent for FY2026" (tax2025);
FY2027: "49.0 percent in FY2027" (tax2026).
Va.Code58.1-3524(C)(1)-(2): reduced rate "solely" on value not over "$20,000".
Official documents/URLs/hashes/conditions:Fairfax-vehicle-law.md in ownus. -/
def fairfaxVehicleNumerator (year : Nat) (assessed : Int) (business : Bool) : Int :=
  let relief : Int := if business then 0 else if year == 2025 then 51 else 49
  457 * (100 * pos assessed - relief * min 20000 (pos assessed))

/-- Ordinary full-year Fairfax County passenger-car scenario with established
assessment supplied as value;marketValue equality is a limited legacy contract,
not a valuation rule. Values at/below1000 and special classes remain unresolved. -/
def fairfaxVehicleCandidate (j : Json) : Bool :=
  TaxKernel.K.«kind».str j == "vehicle" && TaxKernel.K.«region».str j == "VA-Fairfax-County"

def fairfaxVehicleKnown (g : CanonGlobal) (j : Json) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.entity == .household
    && TaxKernel.K.«usState».str (hr g) == "VA" && fairfaxVehicleCandidate j
    && (arr (g.raw.getObjValD TaxKernel.K.«assets».name)).length == 1
    && mdOnlyKeysZ g.raw ["id","year","country","entity","household","assets"]
    && mdOnlyKeysZ (hr g) ["id","year","usState","adults"]
    && (arr ((hr g).getObjValD TaxKernel.K.«adults».name)).length == 1
    && (arr ((hr g).getObjValD TaxKernel.K.«adults».name)).all (fun a => mdOnlyKeysZ a ["id","age"])
    && TaxKernel.K.«vehicleKind».str j == "car" && TaxKernel.K.«months».int j == 12
    && TaxKernel.K.«firstRegYear».int j == Int.ofNat g.year
    && mdOnlyKeys j ["id","kind","vehicleKind","region","marketValue","value","months",
      "firstRegYear","businessUse","fairfaxVehicleOrdinary","fairfaxVehicleFullYear",
      "fairfaxVehicleAssessedValueConfirmed","fairfaxVehicleNoOtherRelief"]
    && (["fairfaxVehicleOrdinary","fairfaxVehicleFullYear","fairfaxVehicleAssessedValueConfirmed",
      "fairfaxVehicleNoOtherRelief"] : List String).all
      (fun k => !has j k || (j.getObjValD k).compress == "true")
    && (match j.getObjVal? TaxKernel.K.«businessUse».name with
      | .ok (.bool _) => true
      | _ => false)
    && (match j.getObjValAs? Int "value", j.getObjValAs? Int "marketValue" with
      | .ok value, .ok market => decide (value > 1000 && market == value)
      | _, _ => false)

def fairfaxVehicleCharges (g : CanonGlobal) : List Charge :=
  (arr (g.raw.getObjValD TaxKernel.K.«assets».name)).zipIdx.flatMap fun (j,i) =>
    if !fairfaxVehicleKnown g j then [] else
      let base := TaxKernel.K.«value».int j
      let business := TaxKernel.K.«businessUse».bool j
      let num := fairfaxVehicleNumerator g.year base business
      [charge .propertyRecurrent "Fairfax County ordinary passenger car property tax" base id
        (fun b => divR .halfUp (fairfaxVehicleNumerator g.year b business) 1000000)
        (event := s!"asset {i+1}") (level := .local)
        (statute := s!"Va.Code58.1-3523,58.1-3524(C)(1)-(2);FairfaxCountyVirginia,county-level,adoptedFY{g.year+1}GeneralFundPropertyTaxRates/revenueoverview;taxyear{g.year};4.57per100establishedassessedvalue;business={business},personalqualifyingrelief{if g.year == 2025 then 51 else 49}percentonlyfirst20000;exactcomponent{num}/1000000USD;integerUSDhalf-updisplay,noseparatevehiclelicencefee")]

def fairfaxVehicleNotes (g : CanonGlobal) : List String :=
  (arr (g.raw.getObjValD TaxKernel.K.«assets».name)).zipIdx.flatMap fun (j,i) =>
    if !fairfaxVehicleCandidate j then [] else
      if !fairfaxVehicleKnown g j then
        [s!"4100 grade C asset {i+1}: Fairfax County vehicle property amount unresolved: ordinary2025/2026county-situs full-year passenger car with established assessedvalue>1000,value/marketValue equal in supportedlegacycontract,months12,matchingfirstregistrationyear andexplicitbooleanbusinessUse required. Missing,contrary,malformed oradditionalfacts need theirprovisions;valuesat/below1000,specialclasses,militaryleases,partialyearandvaluation areunresolved;missingcharge doesnot establish zero liability"]
      else
        [s!"4100 grade C asset {i+1}: Fairfax County ordinary passenger-car property amount is conditionalonstipulated lawful countyassessedvalue suppliedasvalue,full-year taxablecounty situs,ordinaryprivate ownership/ordinarybusiness use,noadditionalrelief. marketValue isnotusedtoestimateassessment;equalvalue/marketValue fields identify the supportedlegacycase. businessUse:false representsVa.Code58.1-3523qualifyingnonbusiness statusincluding registration/ownership/noexpensing orpredominantbusiness-mileage facts;these are notindependentlyadjudicated. ConfirmfairfaxVehicleOrdinary,fairfaxVehicleFullYear,fairfaxVehicleAssessedValueConfirmed,fairfaxVehicleNoOtherRelief=true;explicitfalse/malformedfacts suppressamount. Generalrate4.57per100,personalrelief{if g.year == 2025 then 51 else 49}percentonlyfirst20000;exactcomponent{fairfaxVehicleNumerator g.year (TaxKernel.K.«value».int j) (TaxKernel.K.«businessUse».bool j)}/1000000USD. IntegerUSDhalf-updisplay isnotaverified statutorysettlement-roundingrule. Specialclasses,militaryleases,1000cutoff,proration,otherleviesandfeesremainunresolved"]

/-- Maryland Tax-General7-202(a)-(b),7-203(b)(2)(iv),(f),(g),7-204(a)-(b);
E&T5-601(a),(c). Official MGA text read2026-11-28,nonindexed2025/2026 amounts.
7-204: "The inheritance tax rate is 10% of the clear value";
7-203(f): "total value ... does not exceed $1,000"; child exempt7-203(b)(2)(iv).
Narrow legacy scenario: common resident decedent, two distinct ordinary cash
beneficiaries (child/unrelated), values are each beneficiary's total clear cash,
regular estate and no additional relief. Optional confirmations may refine the
stipulated event; contrary/malformed facts remain unresolved. Sources/hashes:
jobs/ownus/MD-inheritance-law.md. -/
def mdInheritanceFact (h : Json) (key : String) : Bool :=
  match h.getObjVal? key with
  | .error _ => true
  | .ok (.bool value) => value
  | .ok _ => false

def mdInheritanceKnown (g : CanonGlobal) : Bool :=
  let h := hr g
  let ts := arr (g.raw.getObjValD TaxKernel.K.«transfers».name)
  (g.year == 2025 || g.year == 2026) && g.entity == .household
    && TaxKernel.K.«usState».str h == "MD" && ts.length == 2
    && mdOnlyKeys g.raw [TaxKernel.K.«id».name,TaxKernel.K.«year».name,TaxKernel.K.«entity».name,TaxKernel.K.«country».name,TaxKernel.K.«household».name,TaxKernel.K.«transfers».name]
    && mdOnlyKeys h ["id","year","usState","adults","mdInheritanceResidentDecedent",
      "mdInheritanceClearCash","mdInheritanceSameDecedent","mdInheritanceRegularEstate","mdInheritanceNoOtherRelief"]
    && (arr (h.getObjValD TaxKernel.K.«adults».name)).length == 1
    && (arr (h.getObjValD TaxKernel.K.«adults».name)).all (fun a => mdOnlyKeys a [TaxKernel.K.«id».name,TaxKernel.K.«age».name])
    && ["mdInheritanceResidentDecedent","mdInheritanceClearCash","mdInheritanceSameDecedent",
      "mdInheritanceRegularEstate","mdInheritanceNoOtherRelief"].all (mdInheritanceFact h)
    && (ts.filter (fun t => TaxKernel.K.«relation».str t == "child")).length == 1
    && (ts.filter (fun t => TaxKernel.K.«relation».str t == "unrelated")).length == 1
    && ts.all (fun t => TaxKernel.K.«kind».str t == "inheritance" && TaxKernel.K.«region».str t == "MD"
      && (TaxKernel.K.«date».str t).startsWith s!"{g.year}-"
      && TaxKernel.K.«date».str t == TaxKernel.K.«date».str (ts.headD Json.null)
      && mdOnlyKeys t [TaxKernel.K.«id».name,TaxKernel.K.«kind».name,TaxKernel.K.«region».name,TaxKernel.K.«date».name,TaxKernel.K.«value».name,TaxKernel.K.«relation».name]
      && (match t.getObjValAs? Int "value" with
        | .ok value => decide (value >= 0)
        | .error _ => false))
    -- E&T5-601(a),(c): clear ordinary common-estate cash exceeds50000;
    -- neither child/unrelated beneficiary is a sole surviving-spouse heir.
    && ts.foldl (fun acc t => acc + TaxKernel.K.«value».int t) 0 > 50000

def mdInheritanceCharges (g : CanonGlobal) : List Charge :=
  if !mdInheritanceKnown g then [] else
    (arr (g.raw.getObjValD TaxKernel.K.«transfers».name)).zipIdx.map fun (t,i) =>
      let value := TaxKernel.K.«value».int t
      charge .estate "Maryland ordinary inheritance tax" value
        -- Tax-General7-203(b)(2)(iv),(f): child fully exempt;1000threshold,not allowance.
        (fun b => if TaxKernel.K.«relation».str t == "child" || b <= 1000 then 0 else b)
        -- Tax-General7-204(b): "10% of the clear value"; dollar display only.
        (fun b => divR .halfUp (b * 1000) BP) (event := s!"transfer {i+1}") (level := .state)
        (statute := s!"MarylandTax-General7-202(a)-(b),7-203(b)(2)(iv),(f),(g),7-204(a)-(b);E&T5-601(a),(c);{g.year}:conditionalordinary resident common-estate clear-cash scenario,two distinct child/unrelated beneficiaries,regular estate;10percent entire clearvalue above1000 perrecipient;child exempt;recipient liability;integerUSD presentation")

def mdInheritanceNotes (g : CanonGlobal) : List String :=
  if !(arr (g.raw.getObjValD TaxKernel.K.«transfers».name)).any (fun t =>
      TaxKernel.K.«kind».str t == "inheritance" && TaxKernel.K.«region».str t == "MD") then [] else
    if !mdInheritanceKnown g then
      ["4300 grade C: Maryland inheritance amount unresolved. Current2025/2026 ordinary common-resident-estate cash scenario needs two distinct child/unrelated beneficiaries,matching dates,total clearcash above50000 and no additional relief/valuation/allocation facts. False or malformed confirmations,other beneficiary/estate classes and other years need their provisions; missing charge does not determine zero liability"]
    else
      (arr (g.raw.getObjValD TaxKernel.K.«transfers».name)).zipIdx.map fun (t,i) =>
        let taxable := if TaxKernel.K.«relation».str t == "child" || TaxKernel.K.«value».int t <= 1000 then 0 else TaxKernel.K.«value».int t
        s!"4300 grade C transfer {i+1}: Maryland inheritance component is conditional on the stipulated common Maryland-resident decedent,ordinary clear cash to two distinct individual beneficiaries,regular estate and no further relief. Confirm mdInheritanceResidentDecedent,mdInheritanceClearCash,mdInheritanceSameDecedent,mdInheritanceRegularEstate,mdInheritanceNoOtherRelief=true. Beneficiary totals,estate valuation,situs and relief are not independently established by the minimal event. Tax-General7-204(b) exact amount {taxable * 10}/100 USD before integerUSD half-up display;statutory settlement rounding unresolved"

/-- Minnesota state estate tax: Minn.Stat.291.016 subds1-3,291.03 subd1(b).
Official Revisor2025/2026 editions read2026-11-28; held mn_est_base25.body
SHA256 ac84e8666a704fa2542ec68ef4c9d6a6b77cc5e4116315070acb15453d9c7c7e;
2026 base SHA256 5a4007eca23de93338c49233be7563847d9bea6ec96b682e0a6e304b3ab36a0a.
291.016subd3(b)(4): "$3,000,000 for decedents dying in 2020 and thereafter".
291.03subd1(b): "Not over $7,100,000" taxable estate, "13 percent".
Both2025/2026 nonindexed figures; higher bands remain unresolved here.
Conditional ordinary resident-decedent scenario: value is established federal
net taxable estate before Minnesota exclusion, wholly Minnesota ordinary real
estate, no three-year gifts, special deductions,elections or credits,one child.
Minimal legacy event does not independently verify these stipulated facts. -/
def mnEstateKnown (g : CanonGlobal) (t : Json) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.entity == .household
    && TaxKernel.K.«usState».str (hr g) == "MN"
    && (arr (g.raw.getObjValD TaxKernel.K.«transfers».name)).length == 1
    && mdOnlyKeysZ g.raw ["id","year","country","entity","household","transfers"]
    && mdOnlyKeysZ (hr g) ["id","year","usState","adults"]
    && (arr ((hr g).getObjValD TaxKernel.K.«adults».name)).length == 1
    && (arr ((hr g).getObjValD TaxKernel.K.«adults».name)).all (fun a => mdOnlyKeysZ a ["id","age"])
    && TaxKernel.K.«kind».str t == "inheritance" && TaxKernel.K.«relation».str t == "child"
    && TaxKernel.K.«region».str t == "MN" && (TaxKernel.K.«date».str t).startsWith s!"{g.year}-"
    && mdOnlyKeys t [TaxKernel.K.«id».name,TaxKernel.K.«kind».name,TaxKernel.K.«relation».name,TaxKernel.K.«value».name,TaxKernel.K.«region».name,TaxKernel.K.«date».name]
    && (match t.getObjValAs? Int "value" with
      | .ok value => decide (0 <= value && value <= 10100000)
      | .error _ => false)

def mnEstateCharges (g : CanonGlobal) : List Charge :=
  (arr (g.raw.getObjValD TaxKernel.K.«transfers».name)).zipIdx.flatMap fun (t,i) =>
    if !mnEstateKnown g t then [] else
      let estate := TaxKernel.K.«value».int t
      [charge .estate "Minnesota resident estate regular tax" estate
        --291.016subd3(b)(4),(c):3Mexclusion; taxable estate cannot be belowzero.
        (fun b => pos (b - 3000000))
        --291.03subd1(b):13percent first7.1Mtaxable;wholly-MN apportionment fraction1.
        (fun b => divR .halfUp (b * 1300) BP)
        (event := s!"transfer {i+1}") (level := .state)
        (statute := s!"Minn.Stat.291.016subds1-3,291.03subd1(b);{g.year};Minnesota state;official Revisor https://www.revisor.mn.gov/statutes/{g.year}/cite/291.016 and /291.03,read2026-11-28;291.016subd3(b)(4):$3,000,000 for decedents dying in 2020 and thereafter;291.03subd1(b):Not over $7,100,000 / 13 percent;conditionalordinary resident net-estate scenario,all ordinary realestate Minnesota,no3yeargifts,specialdeductions,elections orcredits;3Mexclusion,13percent first7.1Mtaxable,fraction1;estate liability booked with recipient event;integerUSD display")]

def mnEstateNotes (g : CanonGlobal) : List String :=
  (arr (g.raw.getObjValD TaxKernel.K.«transfers».name)).zipIdx.flatMap fun (t,i) =>
    if TaxKernel.K.«kind».str t != "inheritance" || TaxKernel.K.«region».str t != "MN" then [] else
      if mnEstateKnown g t then
        [s!"4300 grade C transfer {i+1}: Minnesota state estate component under291.016/291.03 is conditional on the stipulated resident decedent,all property ordinary Minnesota realestate,established federal taxable estate before Minnesota exclusion,no3yeargifts,specialdeductions,elections,credits orother transfers. Minimal legacy event does not independently verify these facts. Apportionment fraction1;netestate at most10100000 before3Mexclusion;estate liability booked with recipient event;integerUSD display is not statutory settlement rounding"]
      else
        [s!"4300 grade C transfer {i+1}: Minnesota state estate amount unresolved: supported2025/2026 ordinary resident wholly-Minnesota net-estate scenario requires one child inheritance,matchingdate,established nonnegative netvalue at most10100000 and noadditionalfacts. Higher brackets,other property,situs,gifts,deductions,elections orcredits need their rules;missingcharge does not determinezero liability"]

/-- RCW83.100.020(1)(a)(vii)-(x),83.100.040(2)(a)(i)-(iii),
Laws2025c421secs201-202 and2026c209secs1-2; official signed acts read2026-11-28.
Exclusion beforeJuly2025 "$2,193,000";Jul-Dec2025 "$3,000,000";
Jan-Jun2026 "$3,076,000";Jul-Dec2026 "$3,000,000".
Washington DOR year-specific publication and hashes: WA-estate-law.md in ownus. -/
def waEstateExclusion (year : Nat) (date : String) : Int :=
  let firstHalf := date.take 7 |>.toString
  if year == 2025 then
    if firstHalf <= "2025-06" then 2193000 else 3000000
  else if firstHalf <= "2026-06" then 3076000 else 3000000

/-- RCW83.100.040(2)(a): tax on net estate AFTER the date-specific exclusion.
Ordinary table:10/14/15/16/18/19/19.5/20percent; intermediateJul2025-Jun2026:
10/15/17/19/23/26/30/35percent. Band ends1M,2M,3M,4M,6M,7M,9M.
Each printed figure is quoted in the held signed2026c209sec2 table. -/
def waEstateTaxNumerator (taxable : Int) (intermediate : Bool) : Int :=
  let x := pos taxable
  1000 * min x 1000000
    + (if intermediate then 1500 else 1400) * min 1000000 (pos (x - 1000000))
    + (if intermediate then 1700 else 1500) * min 1000000 (pos (x - 2000000))
    + (if intermediate then 1900 else 1600) * min 1000000 (pos (x - 3000000))
    + (if intermediate then 2300 else 1800) * min 2000000 (pos (x - 4000000))
    + (if intermediate then 2600 else 1900) * min 1000000 (pos (x - 6000000))
    + (if intermediate then 3000 else 1950) * min 2000000 (pos (x - 7000000))
    + (if intermediate then 3500 else 2000) * pos (x - 9000000)

/-- Supported ordinary sole-child resident whole-net-estate event;all propertyWA.
Optional confirmations refine the stipulated scenario;contrary/extra facts unresolved. -/
def waEstateKnown (g : CanonGlobal) (t : Json) : Bool :=
  let h := hr g
  (g.year == 2025 || g.year == 2026) && g.entity == .household
    && TaxKernel.K.«usState».str h == "WA"
    && (arr (g.raw.getObjValD TaxKernel.K.«transfers».name)).length == 1
    && mdOnlyKeysZ g.raw ["id","year","country","entity","household","transfers"]
    && mdOnlyKeysZ h ["id","year","usState","adults","waEstateResidentDecedent",
      "waEstateWholeNetValue","waEstateWhollyWashington","waEstateNoAdditionalRelief"]
    && (["waEstateResidentDecedent","waEstateWholeNetValue","waEstateWhollyWashington",
      "waEstateNoAdditionalRelief"] : List String).all (mdInheritanceFact h)
    && (arr (h.getObjValD TaxKernel.K.«adults».name)).length == 1
    && (arr (h.getObjValD TaxKernel.K.«adults».name)).all (fun a => mdOnlyKeysZ a ["id","age"])
    && TaxKernel.K.«kind».str t == "inheritance" && TaxKernel.K.«relation».str t == "child"
    && TaxKernel.K.«region».str t == "WA"
    && (dateKey? (TaxKernel.K.«date».str t)).isSome
    && (TaxKernel.K.«date».str t).startsWith s!"{g.year}-"
    && mdOnlyKeys t [TaxKernel.K.«id».name,TaxKernel.K.«kind».name,TaxKernel.K.«relation».name,TaxKernel.K.«value».name,TaxKernel.K.«region».name,TaxKernel.K.«date».name]
    && (match t.getObjValAs? Int "value" with
      | .ok value => decide (0 <= value)
      | .error _ => false)

def waEstateCharges (g : CanonGlobal) : List Charge :=
  (arr (g.raw.getObjValD TaxKernel.K.«transfers».name)).zipIdx.flatMap fun (t,i) =>
    if !waEstateKnown g t then [] else
      let date := TaxKernel.K.«date».str t
      let firstHalf := date.take 7 |>.toString
      let intermediate := (g.year == 2025 && firstHalf >= "2025-07")
        || (g.year == 2026 && firstHalf <= "2026-06")
      let exclusion := waEstateExclusion g.year date
      [charge .estate "Washington resident estate regular tax" (TaxKernel.K.«value».int t)
        (fun b => pos (b - exclusion))
        (fun b => divR .halfUp (waEstateTaxNumerator b intermediate) BP)
        (event := s!"transfer {i+1}") (level := .state)
        (statute := s!"RCW83.100.020(1)(a)(vii)-(x),83.100.040(1),(2)(a)(i)-(iii),(b);Laws2025c421secs201-202,2026c209secs1-2;WashingtonSTATE;deathdate{date},exclusion{exclusion};ordinaryresidentwhole netestate,allpropertyWA,no additionaldeductions/credits,situsfraction1;date-specificTableW;estate liability bookedonrecipientevent,integerUSDhalf-updisplay")]

def waEstateNotes (g : CanonGlobal) : List String :=
  (arr (g.raw.getObjValD TaxKernel.K.«transfers».name)).zipIdx.flatMap fun (t,i) =>
    if TaxKernel.K.«kind».str t != "inheritance" || TaxKernel.K.«region».str t != "WA" then [] else
      if !waEstateKnown g t then
        [s!"4300 grade C transfer {i+1}: Washington estate component unresolved: supported ordinary resident whole-net-estate scenario requires one child inheritance,lawful nonnegative total net estate value before state exclusion,allpropertyWashington,no additionalrelief,matching2025/2026 deathdate. Additional,contrary or malformed facts need their provisions;missingcharge doesnot establish zero liability"]
      else
        [s!"4300 grade C transfer {i+1}: Washington estate tax is conditional on the stipulated totalnetestate before stateexclusion,Washingtonresidentdecedent,whollyWashingtonproperty,no additionaldeductions,elections,credits or specialrelief. Minimal recipientevent doesnot independentlyestablishthese facts;confirmwaEstateResidentDecedent,waEstateWholeNetValue,waEstateWhollyWashington,waEstateNoAdditionalRelief=true. Explicitfalse/malformed or additionalfacts suppresscomponent. Deathdate selects the statutory exclusion andTableW;netestate andfilinggrossestate are distinct. Estate liability is bookedonrecipientevent,not a determinationofrecipientpersonal liability;apportionment,farming/QFOBIdeductions,QTIPandother reliefunresolved. IntegerUSDhalf-updisplaywithoutastatutorysettlement-roundingdetermination"]

/-- Md.Tax-General7-304(b)(1),7-309(b)(1),(3)(iii)6, current IN EFFECT text.
2025/2026: cap "16%" of taxable estate over "$5,000,000"; zero DSUE here.
Historic26USC2011(b),2000Edition: adjusted estate is "reduced by $60,000".
Above4,040,000: "290,800 plus 11.2%"; next1M bands12%,12.8%,13.6%,
14.4%,15.2%,then16%. Exact copies,quotes,hashes: MD-estate-law.md in ownus.
This component uses an established net estate wholly Maryland,no other death
 taxes paid,no gifts,elections,credits or unused-spouse exclusion. -/
def mdEstateMills (estate : Int) : Int :=
  if estate <= 5000000 then 0 else
    let adjusted := estate - 60000
    let credit := 290800000
      + 112 * min 1000000 (pos (adjusted - 4040000))
      + 120 * min 1000000 (pos (adjusted - 5040000))
      + 128 * min 1000000 (pos (adjusted - 6040000))
      + 136 * min 1000000 (pos (adjusted - 7040000))
      + 144 * min 1000000 (pos (adjusted - 8040000))
      + 152 * min 1000000 (pos (adjusted - 9040000))
      + 160 * pos (adjusted - 10040000)
    min credit (160 * (estate - 5000000))

/-- Minimal resident-estate event contract,with conditional facts stated in output.
Explicit false or malformed confirmations and additional facts remain unresolved. -/
def mdEstateKnown (g : CanonGlobal) (t : Json) : Bool :=
  let h := hr g
  (g.year == 2025 || g.year == 2026) && g.entity == .household
    && TaxKernel.K.«usState».str h == "MD"
    && (arr (g.raw.getObjValD TaxKernel.K.«transfers».name)).length == 1
    && mdOnlyKeys g.raw [TaxKernel.K.«id».name,TaxKernel.K.«year».name,TaxKernel.K.«country».name,TaxKernel.K.«entity».name,TaxKernel.K.«household».name,TaxKernel.K.«transfers».name]
    && mdOnlyKeys h ["id","year","usState","adults","mdEstateResidentDecedent",
      "mdEstateNetTaxableValue","mdEstateWhollyMaryland","mdEstateNoPriorGifts",
      "mdEstateNoUnusedSpousalExclusion","mdEstateNoOtherDeathTaxes","mdEstateNoSpecialRelief"]
    && (["mdEstateResidentDecedent","mdEstateNetTaxableValue","mdEstateWhollyMaryland",
      "mdEstateNoPriorGifts","mdEstateNoUnusedSpousalExclusion","mdEstateNoOtherDeathTaxes",
      "mdEstateNoSpecialRelief"] : List String).all (mdInheritanceFact h)
    && (arr (h.getObjValD TaxKernel.K.«adults».name)).length == 1
    && (arr (h.getObjValD TaxKernel.K.«adults».name)).all (fun a => mdOnlyKeys a [TaxKernel.K.«id».name,TaxKernel.K.«age».name])
    && TaxKernel.K.«kind».str t == "inheritance" && TaxKernel.K.«relation».str t == "child"
    && TaxKernel.K.«region».str t == "MD"
    && (dateKey? (TaxKernel.K.«date».str t)).isSome
    && (TaxKernel.K.«date».str t).startsWith s!"{g.year}-"
    && mdOnlyKeys t [TaxKernel.K.«id».name,TaxKernel.K.«kind».name,TaxKernel.K.«relation».name,TaxKernel.K.«value».name,TaxKernel.K.«region».name,TaxKernel.K.«date».name]
    && (match t.getObjValAs? Int "value" with
      | .ok value => decide (0 <= value)
      | .error _ => false)

def mdEstateCharges (g : CanonGlobal) : List Charge :=
  (arr (g.raw.getObjValD TaxKernel.K.«transfers».name)).zipIdx.flatMap fun (t,i) =>
    if !mdEstateKnown g t then [] else
      [charge .estate "Maryland resident estate regular tax" (TaxKernel.K.«value».int t) id
        (fun b => divR .halfUp (mdEstateMills b) 1000)
        (event := s!"transfer {i+1}") (level := .state)
        (statute := s!"Md.Tax-General7-304(b)(1),7-309(b)(1),(3)(iii)6;historic26USC2011(b),2000Edition;{g.year};Maryland state resident net estate wholly Maryland,no prior gifts,unusedspousal exclusion,other death taxes or special relief;lesser historic credit and16percentexcessover5000000;estate liability booked at recipient event,integerUSDhalf-up display")]

def mdEstateNotes (g : CanonGlobal) : List String :=
  (arr (g.raw.getObjValD TaxKernel.K.«transfers».name)).zipIdx.flatMap fun (t,i) =>
    if TaxKernel.K.«kind».str t != "inheritance" || TaxKernel.K.«region».str t != "MD" then [] else
      if !mdEstateKnown g t then
        [s!"4300 grade C transfer {i+1}: Maryland resident estate component unresolved: one ordinary resident estate with established net taxable value,all property Maryland,one child,no prior gifts,unused spousal exclusion,other death tax payments,elections or special relief,matching2025/2026 date is required. Additional,contrary or malformed facts require separate treatment. A missing charge does not establish zero liability"]
      else
        [s!"4300 grade C transfer {i+1}: Maryland estate liability is calculated under the stipulated resident net-estate scenario;minimal transfer fields do not independently establish total net estate,domicile,situs,no prior gifts,no unusedspousal exclusion,no other death taxes or special valuation/election/relief. Confirm mdEstateResidentDecedent,mdEstateNetTaxableValue,mdEstateWhollyMaryland,mdEstateNoPriorGifts,mdEstateNoUnusedSpousalExclusion,mdEstateNoOtherDeathTaxes,mdEstateNoSpecialRelief=true;explicit contrary or malformed facts suppress this component. Exact component {mdEstateMills (TaxKernel.K.«value».int t)}/1000USD;integerUSDhalf-up display without statutory settlement-rounding determination. Estate liability is booked on the recipient event;this does not determine the recipient's personal tax liability;child inheritance exemption remains separate"]

/-- CGS12-391(c)(1)(C),(4),(d)(1)(E),(g)(9),(h)(1),2025/2026 ordinary resident estate.
"12% of the excess over the federal basic exclusion amount"; cap "fifteen million dollars".
Official2025CGAchapter217 https://www.cga.ct.gov/2025/pub/chap_217.htm,
heldct_estategift_chapter_2025_estate.body SHA256861a01eb1844e1285bada9e8871aa9be2067e70f24a8f4816be2bde31b333dec.
Read2026-11-28. Legacy ordinary native value is the stipulated netCTtaxableestate,
not a valuation or a beneficiary share; no prior gifts,payments,outside allocation,
credits or private-fund relief in this conditional scenario. A grade-C notice states this scope. -/
def ctEstateExclusion (year : Nat) : Int :=
  -- 2025IRSRevProc2024-40sec2.41:"basic exclusion amount is$13,990,000";
  -- 2026P.L.119-21sec70106/IRC2010(c)(3),IRSRevProc2025-32page8:"$15,000,000 for calendar year2026".
  -- irs.gov/pub/irs-drop/rp-24-40.pdf SHA2564de9db6b6662b5c305a59100a027051628823b42fd5817ea4e383ad4c302af1f;
  -- rp-25-32.pdf SHA256e9ada115fb43a4af5ea326ca91edd40ab0bf29b9be01d2c13d7b8fa96214635b.
  if year == 2026 then 15000000 else 13990000

def ctEstateKnown (g : CanonGlobal) (t : Json) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.entity == .household
    && TaxKernel.K.«usState».str (hr g) == "CT"
    && (arr (g.raw.getObjValD TaxKernel.K.«transfers».name)).length == 1
    && mdOnlyKeys g.raw [TaxKernel.K.«id».name,TaxKernel.K.«year».name,TaxKernel.K.«country».name,TaxKernel.K.«entity».name,TaxKernel.K.«household».name,TaxKernel.K.«transfers».name]
    && mdOnlyKeys (hr g) [TaxKernel.K.«id».name,TaxKernel.K.«year».name,TaxKernel.K.«usState».name,TaxKernel.K.«adults».name]
    && (arr ((hr g).getObjValD TaxKernel.K.«adults».name)).length == 1
    && (arr ((hr g).getObjValD TaxKernel.K.«adults».name)).all (fun a => mdOnlyKeys a [TaxKernel.K.«id».name,TaxKernel.K.«age».name])
    && TaxKernel.K.«kind».str t == "inheritance" && TaxKernel.K.«relation».str t == "child"
    && TaxKernel.K.«region».str t == "CT" && TaxKernel.K.«value».has t && TaxKernel.K.«value».int t >= 0
    && (TaxKernel.K.«date».str t).startsWith s!"{g.year}-"
    && mdOnlyKeys t [TaxKernel.K.«id».name,TaxKernel.K.«kind».name,TaxKernel.K.«relation».name,TaxKernel.K.«value».name,TaxKernel.K.«region».name,TaxKernel.K.«date».name]

def ctEstateCharges (g : CanonGlobal) : List Charge :=
  (arr (g.raw.getObjValD TaxKernel.K.«transfers».name)).zipIdx.flatMap fun (t,i) =>
    if !ctEstateKnown g t then [] else
      let estate := TaxKernel.K.«value».int t
      [charge .estate "Connecticut resident estate regular tax" estate id
        -- CGS12-391(g)(9):"12% of the excess";12-391(d)(1)(E):15Mcap,no priorgiftpayments.
        (fun b => min 15000000 (divR .halfUp (pos (b - ctEstateExclusion g.year) * 1200) BP))
        (event := s!"transfer {i+1}") (level := .state)
        (statute := s!"CGS12-391(c)(1)(C),(4),(d)(1)(E),(g)(9),(h)(1);{g.year};IRSRevProc2024-40sec2.41,RevProc2025-32page8,P.L.119-21sec70106;regular resident estate component at12percent above{ctEstateExclusion g.year},15Mtaxcap;stated netCTtaxableestate,no gifts,payments,out-of-state allocation,credits or special reductions;estate liability booked with recipient transfer,integerUSD interface rounding")]

def ctEstateNotes (g : CanonGlobal) : List String :=
  (arr (g.raw.getObjValD TaxKernel.K.«transfers».name)).zipIdx.flatMap fun (t,i) =>
    if TaxKernel.K.«kind».str t != "inheritance" || TaxKernel.K.«region».str t != "CT" then [] else
      when (ctEstateKnown g t)
        s!"4300 grade C transfer {i+1}: Connecticut regular estate component underCGS12-391 is conditional on stated resident-estate facts: value is established netCTtaxableestate,all property withinCTjurisdiction,no prior gifts,gift tax,credits,payments or private-fund reductions. These facts are not independently established from the transfer; estate liability is booked with recipient event. IntegerUSD half-up display is not a statutory settlement-rounding determination" ++
      when (!ctEstateKnown g t)
        s!"4300 grade C transfer {i+1}: Connecticut estate amount unresolved underCGS12-391: ordinary2025/2026 resident net-estate scenario requires one CTinheritance,matching date and no additional valuation,allocation,gift or credit facts; missing charge does not determine zero liability"

/-- CGS 12-640,12-642(a)(11),(b),(c)(2),12-643(1),(3)(A),(4):
"12% of the excess over the federal basic exclusion amount"; donor pays;
aggregate tax cap "fifteen million dollars". Schedule applies from January 2023,
without sunset; used for 2025/2026 with each year's IRS publication below.
Official 2025 chapter228c https://www.cga.ct.gov/2025/pub/chap_228c.htm;
held official CGA search doc86494 ct_estategift_chapter_2025_gift.body,
SHA25687fd33fae9be5849067c34dd7cb2757de5ea9e8f18aabfbe1c7f4cd628629c61,read2026-11-28.
Legacy ordinary scenario stipulates resident donor,outright cash present interest,
no other or prior gifts,credits,payments or deductions; grade-C notice names these facts. -/
def ctGiftKnown (g : CanonGlobal) (t : Json) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.entity == .household
    && TaxKernel.K.«usState».str (hr g) == "CT"
    && (arr (g.raw.getObjValD TaxKernel.K.«transfers».name)).length == 1
    && mdOnlyKeys g.raw [TaxKernel.K.«id».name,TaxKernel.K.«year».name,TaxKernel.K.«country».name,TaxKernel.K.«entity».name,TaxKernel.K.«household».name,TaxKernel.K.«transfers».name]
    && mdOnlyKeys (hr g) [TaxKernel.K.«id».name,TaxKernel.K.«year».name,TaxKernel.K.«usState».name,TaxKernel.K.«adults».name]
    && (arr ((hr g).getObjValD TaxKernel.K.«adults».name)).length == 1
    && (arr ((hr g).getObjValD TaxKernel.K.«adults».name)).all (fun a => mdOnlyKeys a [TaxKernel.K.«id».name,TaxKernel.K.«age».name])
    && TaxKernel.K.«kind».str t == "gift" && TaxKernel.K.«relation».str t == "child"
    && TaxKernel.K.«region».str t == "CT" && TaxKernel.K.«value».has t && TaxKernel.K.«value».int t >= 0
    && (TaxKernel.K.«date».str t).startsWith s!"{g.year}-"
    && mdOnlyKeys t [TaxKernel.K.«id».name,TaxKernel.K.«kind».name,TaxKernel.K.«relation».name,TaxKernel.K.«value».name,TaxKernel.K.«region».name,TaxKernel.K.«date».name]

def ctGiftCharges (g : CanonGlobal) : List Charge :=
  (arr (g.raw.getObjValD TaxKernel.K.«transfers».name)).zipIdx.flatMap fun (t,i) =>
    if !ctGiftKnown g t then [] else
      -- CGS12-643(1) incorporates IRC2503(b); IRS RP2024-40sec2.43(1),
      -- RP2025-32sec3.42(1): "first $19,000 of gifts to any person
      -- (other than gifts of future interests in property)" in2025 and2026.
      -- Official IRS rp-24-40.pdf SHA2564de9db6b6662b5c305a59100a027051628823b42fd5817ea4e383ad4c302af1f;
      -- rp-25-32.pdf SHA256e9ada115fb43a4af5ea326ca91edd40ab0bf29b9be01d2c13d7b8fa96214635b.
      let taxable := pos (TaxKernel.K.«value».int t - 19000)
      [charge .estate "Connecticut resident gift regular tax" taxable id
        -- CGS12-642(a)(11),(c)(2):12percent excess,15M aggregate cap; no prior payments.
        (fun b => min 15000000 (divR .halfUp (pos (b - ctEstateExclusion g.year) * 1200) BP))
        (event := s!"transfer {i+1}") (level := .state)
        (statute := s!"CGS12-640,12-642(a)(11),(b),(c)(2),12-643(1),(3)(A),(4);{g.year};IRSRevProc2024-40secs2.41/2.43,RevProc2025-32secs2.14/3.42;ordinaryresident cashpresentinterestgift,19000annualexclusion,12percentabove{ctEstateExclusion g.year},15Mtaxcap,nootherorpriorgifts,payments,creditsordeductions;donorliability,IntegerUSD interface half-up display")]

def ctGiftNotes (g : CanonGlobal) : List String :=
  (arr (g.raw.getObjValD TaxKernel.K.«transfers».name)).zipIdx.flatMap fun (t,i) =>
    if TaxKernel.K.«kind».str t != "gift" || TaxKernel.K.«region».str t != "CT" then [] else
      when (ctGiftKnown g t)
        s!"4300 grade C transfer {i+1}: Connecticut regular gift component under CGS12-640/642/643 is conditional on stipulated resident donor,outright cash present interest to one child,no other or prior taxable gifts,payments,credits or deductions. These facts are not independently established from the transfer; amount is donor liability. IntegerUSD half-up display is not a statutory settlement-rounding determination" ++
      when (!ctGiftKnown g t)
        s!"4300 grade C transfer {i+1}: Connecticut gift amount unresolved under CGS12-640/642/643: ordinary2025/2026 resident cashpresentinterest scenario requires one CTgift,matchingdate and no additional valuation,allocation,gift or credit facts; missingcharge does not determinezero liability"

/-! ## Families and hooks -/

/-- Montana 2026 Unemployment Insurance (UI) employer contribution and Administrative Fund Tax (AFT):
- MCA 39-51-1108; MT DLI 2026 UI Employer Taxes: taxable wage base "$47,300" per employee in 2026.
- MCA 39-51-1217, 39-51-1218; MT DLI 2026 Rate-Explanation.pdf (Schedule I):
  Eligible 01-10: 0.00%, 0.00%, 0.00%, 0.02%, 0.22%, 0.42%, 0.62%, 0.82%, 1.02%, 1.22%;
  Deficit 01-10: 2.72%, 2.92%, 3.12%, 3.32%, 3.52%, 3.72%, 3.92%, 4.12%, 4.32%, 6.12%;
  New Employer Schedule I by NAICS industry A-K: A(11) 1.30%, B(21) 1.30%, C(23) 2.00%,
  D(31-33) 1.00%, E(22,48-49) 1.00%, F(42) 1.00%, G(44-45) 1.00%, H(52-53) 1.00%,
  I(51,54-56,61-62,71-72,81,92) 1.10%, K(unclassified/default) 2.00%.
- MCA 39-51-404: AFT is 0.13% for Eligible 01-02 and 0.18% for Eligible 03-10, Deficit 01-10, and New Employers. -/
def mtUiRateBp26 (rateClass naics : String) : Int × Int :=
  let rc := rateClass.toUpper
  if rc == "E01" || rc == "ELIGIBLE01" || rc == "1" then (0, 13)
  else if rc == "E02" || rc == "ELIGIBLE02" || rc == "2" then (0, 13)
  else if rc == "E03" || rc == "ELIGIBLE03" || rc == "3" then (0, 18)
  else if rc == "E04" || rc == "ELIGIBLE04" || rc == "4" then (2, 18)
  else if rc == "E05" || rc == "ELIGIBLE05" || rc == "5" then (22, 18)
  else if rc == "E06" || rc == "ELIGIBLE06" || rc == "6" then (42, 18)
  else if rc == "E07" || rc == "ELIGIBLE07" || rc == "7" then (62, 18)
  else if rc == "E08" || rc == "ELIGIBLE08" || rc == "8" then (82, 18)
  else if rc == "E09" || rc == "ELIGIBLE09" || rc == "9" then (102, 18)
  else if rc == "E10" || rc == "ELIGIBLE10" || rc == "10" then (122, 18)
  else if rc == "D01" || rc == "DEFICIT01" then (272, 18)
  else if rc == "D02" || rc == "DEFICIT02" then (292, 18)
  else if rc == "D03" || rc == "DEFICIT03" then (312, 18)
  else if rc == "D04" || rc == "DEFICIT04" then (332, 18)
  else if rc == "D05" || rc == "DEFICIT05" then (352, 18)
  else if rc == "D06" || rc == "DEFICIT06" then (372, 18)
  else if rc == "D07" || rc == "DEFICIT07" then (392, 18)
  else if rc == "D08" || rc == "DEFICIT08" then (412, 18)
  else if rc == "D09" || rc == "DEFICIT09" then (432, 18)
  else if rc == "D10" || rc == "DEFICIT10" then (612, 18)
  else if naics.startsWith "11" || naics.startsWith "21" then (130, 18)
  else if naics.startsWith "23" then (200, 18)
  else if (["22", "31", "32", "33", "42", "44", "45", "48", "49", "52", "53"] : List String).any (fun p => naics.startsWith p) then (100, 18)
  else if (["51", "54", "55", "56", "61", "62", "71", "72", "81", "92"] : List String).any (fun p => naics.startsWith p) then (110, 18)
  else (200, 18)

def mtUiCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let o := if g.entity == .company then co g else hr g
  if TaxKernel.K.«usState».str o != "MT" then [] else
  let rawWages :=
    if TaxKernel.K.«employerWagesPaid».has o then pos (TaxKernel.K.«employerWagesPaid».int o)
    else if TaxKernel.K.«taxablePayroll».has o then pos (TaxKernel.K.«taxablePayroll».int o)
    else 0
  if rawWages <= 0 then [] else
  let empCount : Int := max 1 (TaxKernel.K.«employeeCount».int o 1)
  let base := min rawWages (empCount * 47300)
  let (uiBp, aftBp) := mtUiRateBp26 (TaxKernel.K.«uiRateClass».str o) (TaxKernel.K.«naics».str o)
  let totBp := uiBp + aftBp
  [charge .sscEmployer "Montana unemployment insurance and administrative fund tax (MT)" base id
    (fun b => divR .halfUp (b * totBp) BP)
    (level := .state)
    (statute := s!"MCA 39-51-404, 39-51-1108, 39-51-1217, 39-51-1218; MT DLI 2026 UI Schedule I: taxable wage base $47,300/employee, UI {uiBp} bp + AFT {aftBp} bp = {totBp} bp")]

/-- K.S.A. 44-710a(a)(1)(B)(i)(a) (tax year 2026): new employer UI contribution rate
1.75% of taxable wages ("Each employer who is not eligible for a rate contribution shall
pay contributions equal to 1.75% of wages paid during each calendar year with regard to
employment, except such employers engaged in the construction industry shall pay a rate
equal to 5.55%"). Construction industry identified by NAICS prefix "23" or constructionIndustry=true. -/
def ksNewEmployerUiCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let o := if g.entity == .company then co g else hr g
  if TaxKernel.K.«usState».str o != "KS" || !TaxKernel.K.«employerNew».bool o || !TaxKernel.K.«taxablePayroll».has o || TaxKernel.K.«taxablePayroll».int o < 0 then [] else
  let base := pos (TaxKernel.K.«taxablePayroll».int o)
  let naics := TaxKernel.K.«naics».str o
  let isConstr := naics.startsWith "23" || TaxKernel.K.«constructionIndustry».bool o
  let bp : Int := if isConstr then 555 else 175
  [charge .sscEmployer "Kansas unemployment insurance new employer contribution (KS)" base id
    (fun b => divR .halfUp (b * bp) BP)
    (level := .state)
    (statute := if isConstr
      then "K.S.A. 44-710a(a)(1)(B)(i)(a) (tax year 2026): 5.55% new employer UI rate for construction industry (NAICS 23)"
      else "K.S.A. 44-710a(a)(1)(B)(i)(a) (tax year 2026): 1.75% new employer UI contribution rate on taxable payroll")]

/-- K.S.A. 79-32,287(a) and K.S.A. 79-32,110(a) (tax year 2026): electing pass-through entity
tax at highest individual income tax rate (5.58% for 2024 and all tax years thereafter) on
electing owners' share of Kansas income. -/
def ksPtetCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let o := if g.entity == .company then co g else hr g
  if TaxKernel.K.«usState».str o != "KS" then [] else
  if !(TaxKernel.K.«ptetElection».bool o || TaxKernel.K.«ksPtetElected».bool o) then [] else
  if !(TaxKernel.K.«ksIncome».has o || TaxKernel.K.«ksPtetIncome».has o) then [] else
  let et := (TaxKernel.K.«entityType».str o).toLower
  if TaxKernel.K.«entityType».has o && !(["partnership", "scorp", "s_corp", "s-corp", "llc", "passthrough", "pass_through", "pass-through"] : List String).contains et then [] else
  let inc := pos (if TaxKernel.K.«ksIncome».has o then TaxKernel.K.«ksIncome».int o else TaxKernel.K.«ksPtetIncome».int o)
  [charge .cit "Kansas pass-through entity tax (KS PTET)" inc id
    (fun b => divR .halfUp (b * 558) BP)
    (level := .state)
    (statute := "K.S.A. 79-32,287(a) and K.S.A. 79-32,110(a) (tax year 2026): electing pass-through entity tax at 5.58% highest individual rate")]

/-- K.S.A. 79-5104(a) and K.S.A. 79-5105(b)(1): motor vehicle class midpoint from trade-in value. -/
def ksVehicleMidpointFromValue (val : Int) : Int :=
  if val < 750 then 375
  else if val < 1500 then 1125
  else if val < 2250 then 1875
  else if val < 3000 then 2625
  else if val < 3750 then 3375
  else if val < 4500 then 4125
  else if val < 5250 then 4875
  else if val < 6000 then 5625
  else if val < 7000 then 6500
  else if val < 8000 then 7500
  else if val < 9000 then 8500
  else if val < 10000 then 9500
  else if val < 11000 then 10500
  else if val < 12000 then 11500
  else if val < 13000 then 12500
  else if val < 14000 then 13500
  else if val < 16000 then 15000
  else if val < 18000 then 17000
  else if val < 20000 then 19000
  else if val <= 22000 then 21000
  else 21000 + 2000 * ((val - 22000 + 1999) / 2000)

/-- K.S.A. 79-5104(a) class 1-20 midpoint by class number (class 20 base $21,000). -/
def ksVehicleMidpointFromClass (cls : Int) : Int :=
  match cls with
  | 1 => 375 | 2 => 1125 | 3 => 1875 | 4 => 2625 | 5 => 3375
  | 6 => 4125 | 7 => 4875 | 8 => 5625 | 9 => 6500 | 10 => 7500
  | 11 => 8500 | 12 => 9500 | 13 => 10500 | 14 => 11500 | 15 => 12500
  | 16 => 13500 | 17 => 15000 | 18 => 17000 | 19 => 19000 | _ => 21000

/-- K.S.A. 8-143(a)-(b) (tax year 2026): annual Kansas motor vehicle registration fee. -/
def ksVehicleRegFee (v : Json) : Int :=
  let vtype := (if TaxKernel.K.«vehicleType».has v then TaxKernel.K.«vehicleType».str v else TaxKernel.K.«vehicleKind».str v).toLower
  let fuel := (TaxKernel.K.«fuelType».str v).toLower
  let weight := TaxKernel.K.«grossWeightLbs».int v 3500
  let isAllEv := (["electric", "all-electric", "ev", "bev"] : List String).contains fuel
  let isPhev := (["phev", "plug-in hybrid", "plugin-hybrid", "plug_in_hybrid"] : List String).contains fuel
  let isHybrid := (["hybrid", "electric hybrid", "hev"] : List String).contains fuel
  if vtype == "motorizedbicycle" || vtype == "moped" then 11
  else if vtype == "motorcycle" then if isAllEv then 30 else 16
  else if vtype == "truck" && weight <= 12000 then
    if isAllEv then 200 else if isPhev || isHybrid then 125 else 40
  else
    if isAllEv then 165 else if isPhev then 100 else if isHybrid then 70
    else if weight > 4500 then 40 else 30

/-- K.S.A. 8-143(a)-(b), K.S.A. 79-5104, K.S.A. 79-5105(a)(2),(b)-(c) (tax year 2026):
Kansas motor vehicle registration fee and county motor vehicle property tax
(class midpoint depreciated 15% compounded per year of age * 20% assessment * county average tax rate;
minimum $24 or $12 for motorcycles; model year 1980 or earlier flat $12 or $6 for motorcycles). -/
def ksVehicleCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let o := hr g
  if TaxKernel.K.«usState».str o != "KS" then [] else
  if !(TaxKernel.K.«ksVehicle».has o || TaxKernel.K.«ksVehicleValue».has o || TaxKernel.K.«ksVehicleClass».has o || TaxKernel.K.«ksVehicleMidpoint».has o) then [] else
  let v := if TaxKernel.K.«ksVehicle».has o then o.getObjValD TaxKernel.K.«ksVehicle».name else o
  let vtype := (if TaxKernel.K.«vehicleType».has v then TaxKernel.K.«vehicleType».str v else TaxKernel.K.«vehicleKind».str v).toLower
  let isMoto := vtype == "motorcycle"
  let regFee := ksVehicleRegFee v
  let regCharge := charge .excise "Kansas motor vehicle registration fee (KS)" regFee id id
    (level := .state)
    (statute := "K.S.A. 8-143(a)-(b) (tax year 2026): annual Kansas motor vehicle license/registration fee")
  let hasRate := TaxKernel.K.«countyAvgMillRate».has v || TaxKernel.K.«countyAvgMillRateHundredths».has v || TaxKernel.K.«countyAvgTaxRateBp».has v
  let propCharge : List Charge :=
    if !hasRate then [] else
    let modelYear := TaxKernel.K.«modelYear».int v 2026
    let midpoint :=
      if TaxKernel.K.«ksVehicleMidpoint».has v then pos (TaxKernel.K.«ksVehicleMidpoint».int v)
      else if TaxKernel.K.«ksVehicleValue».has v then ksVehicleMidpointFromValue (pos (TaxKernel.K.«ksVehicleValue».int v))
      else if TaxKernel.K.«tradeInValue».has v then ksVehicleMidpointFromValue (pos (TaxKernel.K.«tradeInValue».int v))
      else if TaxKernel.K.«ksVehicleClass».has v then ksVehicleMidpointFromClass (TaxKernel.K.«ksVehicleClass».int v)
      else 0
    let propTax : Int :=
      if modelYear <= 1980 then (if isMoto then 6 else 12)
      else
        let age : Nat := min 40 (if modelYear < 2026 then (2026 - modelYear).toNat else 0)
        let (rNum, rDen) : Int × Int :=
          if TaxKernel.K.«countyAvgMillRateHundredths».has v then (pos (TaxKernel.K.«countyAvgMillRateHundredths».int v), 100000)
          else if TaxKernel.K.«countyAvgTaxRateBp».has v then (pos (TaxKernel.K.«countyAvgTaxRateBp».int v), 10000)
          else (pos (TaxKernel.K.«countyAvgMillRate».int v), 1000)
        let num := midpoint * ((85 : Int) ^ age) * 20 * rNum
        let den := ((100 : Int) ^ age) * 100 * rDen
        let raw := divR .halfUp num den
        max (if isMoto then 12 else 24) raw
    [charge .propertyRecurrent "Kansas motor vehicle property tax (KS)" midpoint id (fun _ => propTax)
      (level := .local)
      (statute := "K.S.A. 79-5104 and 79-5105(a)(2),(b)-(c) (tax year 2026): class midpoint depreciated 15%/yr * 20% assessment * county average tax rate ($24 min; $12 motorcycle)")]
  regCharge :: propCharge


/-- NMSA 1978 § 7-3A-10(A)-(D) (tax year 2026): elective New Mexico pass-through entity tax
on distributed net income (less allowable capital gains deduction) at the higher of maximum
PIT or CIT rate (5.9% for tax year 2026). -/
def nmPtetCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let o := if g.entity == .company then co g else hr g
  if TaxKernel.K.«usState».str o != "NM" then [] else
  if !(TaxKernel.K.«ptetElection».bool o || TaxKernel.K.«nmPtetElected».bool o) then [] else
  if !(TaxKernel.K.«pteDistributedNetIncome».has o || TaxKernel.K.«nmPteDistributedNetIncome».has o) then [] else
  let raw := pos (TaxKernel.K.«pteDistributedNetIncome».int o) + pos (TaxKernel.K.«nmPteDistributedNetIncome».int o)
  let cgDed := pos (TaxKernel.K.«nmPteCapitalGainsDeduction».int o)
  let base := pos (raw - cgDed)
  [charge .cit "New Mexico pass-through entity tax (NM PTET)" base id
    (fun b => divR .halfUp (b * 590) BP)
    (level := .state)
    (statute := "NMSA 1978 § 7-3A-10(A)-(D) (tax year 2026): elective pass-through entity tax at 5.9% on distributed net income")]

/-- NMSA 1978 § 7-15A-6(A) (Laws 2026, ch. 4, § 1, eff. July 1, 2026): truck weight-distance
tax rate in hundredths of a mill per mile (27 brackets, >26,000 lbs). -/
def nmTruckWdtRate (wt : Int) : Int :=
  if wt ≤ 26000 then 0
  else if wt ≤ 28000 then 1486
  else if wt ≤ 30000 then 1604
  else if wt ≤ 32000 then 1724
  else if wt ≤ 34000 then 1841
  else if wt ≤ 36000 then 1960
  else if wt ≤ 38000 then 2078
  else if wt ≤ 40000 then 2259
  else if wt ≤ 42000 then 2437
  else if wt ≤ 44000 then 2614
  else if wt ≤ 46000 then 2793
  else if wt ≤ 48000 then 2971
  else if wt ≤ 50000 then 3150
  else if wt ≤ 52000 then 3328
  else if wt ≤ 54000 then 3505
  else if wt ≤ 56000 then 3684
  else if wt ≤ 58000 then 3864
  else if wt ≤ 60000 then 4041
  else if wt ≤ 62000 then 4217
  else if wt ≤ 64000 then 4398
  else if wt ≤ 66000 then 4577
  else if wt ≤ 68000 then 4753
  else if wt ≤ 70000 then 4930
  else if wt ≤ 72000 then 5111
  else if wt ≤ 74000 then 5300
  else if wt ≤ 76000 then 5496
  else if wt ≤ 78000 then 5698
  else 5910

/-- NMSA 1978 § 7-15A-7 (tax year 2026): bus weight-distance tax rate in hundredths of a mill
per mile (15 brackets, >26,000 lbs). -/
def nmBusWdtRate (wt : Int) : Int :=
  if wt ≤ 26000 then 0
  else if wt ≤ 28000 then 1101
  else if wt ≤ 30000 then 1188
  else if wt ≤ 32000 then 1277
  else if wt ≤ 34000 then 1364
  else if wt ≤ 36000 then 1452
  else if wt ≤ 38000 then 1539
  else if wt ≤ 40000 then 1673
  else if wt ≤ 42000 then 1805
  else if wt ≤ 44000 then 1936
  else if wt ≤ 46000 then 2069
  else if wt ≤ 48000 then 2201
  else if wt ≤ 50000 then 2333
  else if wt ≤ 52000 then 2465
  else if wt ≤ 54000 then 2596
  else 2729

/-- NMSA 1978 §§ 7-15A-6, 7-15A-7 (tax year 2026): New Mexico weight distance tax on commercial
vehicles over 26,000 lbs declared gross vehicle weight (trucks: 14.86-59.10 mills/mile from
July 1, 2026 per Laws 2026, ch. 4, § 1, 2/3 rate for 45%+ empty one-way haul; buses:
11.01-27.29 mills/mile). -/
def nmWeightDistanceCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let o := if g.entity == .company then co g else hr g
  if TaxKernel.K.«usState».str o != "NM" then [] else
  if !(TaxKernel.K.«grossVehicleWeight».has o && (TaxKernel.K.«nmMiles».has o || TaxKernel.K.«miles».has o)) then [] else
  let wt := pos (TaxKernel.K.«grossVehicleWeight».int o)
  let miles := pos (if TaxKernel.K.«nmMiles».has o then TaxKernel.K.«nmMiles».int o else TaxKernel.K.«miles».int o)
  if wt ≤ 26000 || miles ≤ 0 then [] else
  let isBus := TaxKernel.K.«isBus».bool o || (TaxKernel.K.«vehicleType».str o).toLower == "bus"
  let rateHm : Int :=
    if isBus then nmBusWdtRate wt
    else
      let rPost := nmTruckWdtRate wt
      if TaxKernel.K.«beforeJuly2026».bool o then divR .halfUp (rPost * 100) 135 else rPost
  let oneWay := !isBus && (TaxKernel.K.«oneWayHaul».bool o || (TaxKernel.K.«emptyMileagePct».int o >= 45 && !TaxKernel.K.«oneWayHaul».has o))
  let rawTax := divR .halfUp (miles * rateHm) 100000
  let tax := if oneWay then divR .halfUp (rawTax * 2) 3 else rawTax
  [charge .excise "New Mexico weight distance tax (NM)" miles id (fun _ => tax)
    (level := .state)
    (statute := if isBus
      then "NMSA 1978 § 7-15A-7 (tax year 2026): bus weight distance tax (11.01 to 27.29 mills/mile)"
      else "NMSA 1978 § 7-15A-6(A)-(B) (Laws 2026, ch. 4, § 1, tax year 2026): truck weight distance tax (14.86 to 59.10 mills/mile; 2/3 rate for 45%+ empty one-way haul)")]

/-- NMSA 1978 §§ 7-26-6(A)-(C), 7-26-7 (tax year 2026): New Mexico coal severance tax
($0.57/ton surface, $0.55/ton underground plus BLS PPI-coal WPU051 indexed surtax from 1992 base
95.0250; 2025 avg 293.2245 gives FY27 eff. July 1, 2026 surtax $1.79 surface / $1.73 underground;
2024 avg 290.1592 gives pre-July 1, 2026 surtax $1.77 surface / $1.71 underground) and uranium
severance tax (3.5% of taxable value). -/
def nmSeveranceCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let o := if g.entity == .company then co g else hr g
  if TaxKernel.K.«usState».str o != "NM" then [] else
  let surfTons := pos (TaxKernel.K.«surfaceCoalTons».int o)
  let ugTons := pos (TaxKernel.K.«undergroundCoalTons».int o)
  let urVal := pos (TaxKernel.K.«uraniumTaxableValue».int o)
  let ppiNum : Int := if TaxKernel.K.«beforeJuly2026».bool o then 2901592 else 2932245
  let ppiBase : Int := 950250
  -- Per § 7-26-6(B)-(C): surtax = $0.60 (surf) / $0.58 (ug) + base * ((PPI_prev - PPI_1992) / PPI_1992), rounded to nearest cent
  let surfSurtaxCents : Int :=
    if TaxKernel.K.«coalSurtaxRateCents».has o then pos (TaxKernel.K.«coalSurtaxRateCents».int o)
    else 60 + divR .halfUp (57 * (ppiNum - ppiBase)) ppiBase
  let ugSurtaxCents : Int :=
    if TaxKernel.K.«coalSurtaxRateCents».has o then pos (TaxKernel.K.«coalSurtaxRateCents».int o)
    else 58 + divR .halfUp (55 * (ppiNum - ppiBase)) ppiBase
  let coalCharge : List Charge :=
    if surfTons == 0 && ugTons == 0 then [] else
    let totalCents := surfTons * (57 + surfSurtaxCents) + ugTons * (55 + ugSurtaxCents)
    let tax := divR .halfUp totalCents 100
    [charge .excise "New Mexico coal severance tax (NM)" (surfTons + ugTons) id (fun _ => tax)
      (level := .state)
      (statute := "NMSA 1978 § 7-26-6(A)-(C) (tax year 2026): coal severance $0.57/ton surface ($0.55/ton underground) plus BLS PPI coal (WPU051) indexed surtax")]
  let urCharge : List Charge :=
    if urVal == 0 then [] else
    [charge .excise "New Mexico uranium severance tax (NM)" urVal id (fun b => divR .halfUp (b * 350) BP)
      (level := .state)
      (statute := "NMSA 1978 § 7-26-7 (tax year 2026): uranium severance tax 3.5% of taxable value")]
  coalCharge ++ urCharge

def keyed (g : CanonGlobal) : Bool :=
  (g.entity == .company && TaxKernel.K.«usState».str (co g) == "PA" && (TaxKernel.K.«corporateIncome».has (co g) || TaxKernel.K.«affiliateIntangibleExpense».has (co g) || TaxKernel.K.«affiliateInterestExpense».has (co g) || TaxKernel.K.«paGrossReceipts».has (co g) || TaxKernel.K.«domesticResearchExpensing».has (co g) || TaxKernel.K.«foreignResearchExpensing».has (co g) || TaxKernel.K.«qualifiedProductionProperty».has (co g) || TaxKernel.K.«sec163jObbbaAdjustment».has (co g) || !(arr ((co g).getObjValD TaxKernel.K.«purchases».name)).isEmpty)) ||
  TaxKernel.K.«usState».has (hr g) || (g.year == 2026 && TaxKernel.K.«hiEstate».has (hr g)) || (g.year == 2026 && TaxKernel.K.«salesTaxState».str (hr g) == "KS") || ((TaxKernel.K.«region».str (hr g)).startsWith "SC-Horry" && TaxKernel.K.«propertyType».has (hr g)) || (arr (g.raw.getObjValD TaxKernel.K.«transfers».name)).any (has · "nyTaxableEstate")
  || (arr (g.raw.getObjValD TaxKernel.K.«purchases».name)).any (has · "salesTaxState") || (arr (g.raw.getObjValD TaxKernel.K.«consumption».name)).any (has · "hotelCity")
  || (arr (g.raw.getObjValD TaxKernel.K.«assets».name)).any (fun j => TaxKernel.K.«propertyState».has j || caKeys.any (has j ·) || nycRegion j || TaxKernel.K.«usPaRegisteredGrossWeightPounds».has j || TaxKernel.K.«usInOriginalRetailPrice».has j || TaxKernel.K.«usOrRegistrationRenewal».has j || ((TaxKernel.K.«region».str j).startsWith "SC-Horry" && TaxKernel.K.«propertyType».has j))
  || (g.year == 2026 && (nycRegion (hr g) || (arr ((hr g).getObjValD TaxKernel.K.«assets».name)).any nycRegion
      || (TaxKernel.K.«propertyState».has (hr g) && (TaxKernel.K.«schoolDistrictLevy».bool (hr g) || TaxKernel.K.«disabledVeteran100Pct».bool (hr g)
          || StatesKeys.householdKeys.any (fun k => has (hr g) k)))
      || (arr ((hr g).getObjValD TaxKernel.K.«assets».name)).any (has · "propertyState")))
  || (g.entity == .company && (StatesKeys.companyKeys.any (fun k => has (co g) k) || (TaxKernel.K.«usState».str (co g) == "IL" && ["ptetElection", "ilPtetElected", "nonresidentDistributiveShare", "ilNonresidentShare"].any (has (co g) ·)) || (TaxKernel.K.«usState».str (co g) == "NC" && ["ncNetWorth", "ncNetIncome", "ptetElection"].any (has (co g) ·)) || (TaxKernel.K.«usState».str (co g) == "WV" && ["coalGrossProceeds", "gasGrossProceeds", "oilGrossProceeds", "cbmGrossProceeds", "wvSales", "missingK1Count", "latePteReturnCount", "missingNrw4Count", "ptetElection", "personalPropertyTaxPaid", "taxUnderpayment", "militaryIncentiveWages", "disabledVetWages", "nationalGuardWages"].any (has (co g) ·))))  -- usbaws1 30 Nov 2026: seattleBo added (the B&O branch was unreachable)
  || (g.entity == .company && g.year == 2026 && TaxKernel.K.«usState».str (co g) == "MN" && TaxKernel.K.«ptetElection».has (co g))
  || (g.entity == .company && g.year == 2026 && (TaxKernel.K.«hiPtet».has (co g) || (TaxKernel.K.«usState».str (co g) == "HI" && ["ptetElection", "hiPtetElected"].any (has (co g) ·))))  -- HRS s. 235-51.5 (2026): routes companies to hiPtetCompanyCharges
  || (g.entity == .company && (g.year == 2025 || g.year == 2026) && (TaxKernel.K.«utPtet».has (co g) || (TaxKernel.K.«usState».str (co g) == "UT" && ["ptetElection", "utPtetElected"].any (has (co g) ·))))
  || (g.entity == .company && g.year == 2026 && TaxKernel.K.«usState».str (co g) == "AL" && ["netIncome", "alNetIncome", "fedTax", "federalIncomeTax", "alSalesShare", "alSales", "ptetElection", "alPtetElected", "nonresidentPartnerShare"].any (has (co g) ·))
  || (g.entity == .company && g.year == 2026 && TaxKernel.K.«usState».str (co g) == "MO" && ["ptetElection", "moPtetElected", "moPtet", "ptetCredit", "moPtetCredit", "moCorporateIncome"].any (has (co g) ·))
  || (g.entity == .company && g.year == 2026 && TaxKernel.K.«usState».str (co g) == "WI" && ["ptetElection", "wiPtet"].any (has (co g) ·))
  || (g.entity == .company && g.year == 2026 && TaxKernel.K.«usState».str (co g) == "KS" && ["employerNew", "ptetElection", "ksPtetElected"].any (has (co g) ·))
  || (g.entity == .company && g.year == 2026 && TaxKernel.K.«usState».str (co g) == "MT" && ["employerWagesPaid", "taxablePayroll"].any (has (co g) ·))
  || (g.entity == .company && g.year == 2026 && TaxKernel.K.«usState».str (co g) == "SC" && ["grossReceipts", "accommodationsReceipts", "hospitalityReceipts", "preparedMealsReceipts"].any (has (co g) ·))
  || (g.entity == .company && (g.year == 2025 || g.year == 2026) && TaxKernel.K.«usState».str (co g) == "SC" && ["ptetElection", "scPtetElected", "scSourceIncome", "scActiveTradeBusinessIncome", "activeTradeBusinessIncome", "scPtetIncome", "ptetIncome"].any (has (co g) ·))
  || (g.year == 2026 && ((arr (g.raw.getObjValD TaxKernel.K.«assets».name)) ++ (arr ((hr g).getObjValD TaxKernel.K.«assets».name))).any (fun j => TaxKernel.K.«kind».str j == "vehicle" && (TaxKernel.K.«region».str j).startsWith "SC-"))
  || (g.entity == .company && g.year == 2026 && TaxKernel.K.«usState».str (co g) == "WV" && ["wvUtilityGrossIncome", "wvGasStorageDekatherms", "wvElectricCapacityKw", "wvElectricOutOfStateKwh", "wvFireworksRetailSales", "wvCorpIncome", "wvUnitaryUsIncome", "wvCombinedGroupIncome", "wvPropertyMarketValue", "wvPropertyAssessedValue", "wvTaxableSales", "wvFuelSales", "wvJuneAcceleratedSales"].any (has (co g) ·))
  || (g.entity == .company && g.year == 2026 && TaxKernel.K.«usState».str (co g) == "NM" && ["ptetElection", "nmPtetElected", "pteDistributedNetIncome", "nmPteDistributedNetIncome", "grossVehicleWeight", "surfaceCoalTons", "undergroundCoalTons", "uraniumTaxableValue"].any (has (co g) ·))
  || (g.entity == .company && g.year == 2026 && TaxKernel.K.«usState».str (co g) == "NY" && ["nyPremiums", "nyAccidentHealthPremiums", "nyOtherPremiums", "nyTelecomReceipts", "nyMobileTelecomReceipts", "nyUtilityGrossIncome", "lifeInsurer"].any (has (co g) ·))
  || (g.entity == .company && (g.year == 2025 || g.year == 2026) && TaxKernel.K.«usState».str (co g) == "MI" && ["ptetElection", "miPtet", "miPtetElected", "employerWithholding", "supplementalWages", "miWithholding", "withholdingExemptions"].any (has (co g) ·))
  || (g.entity == .company && g.year == 2026 && TaxKernel.K.«usState».str (co g) == "AZ" && ["ptetElection", "azPtetElected"].any (has (co g) ·))
  || (g.year ≥ 2025 && ((arr (g.raw.getObjValD TaxKernel.K.«assets».name)) ++ (arr ((hr g).getObjValD TaxKernel.K.«assets».name))).any (fun a => TaxKernel.K.«region».str a == "PA" && !TaxKernel.K.«usPaRegisteredGrossWeightPounds».has a && (TaxKernel.K.«retired».bool (hr g) || TaxKernel.K.«retired».bool g.raw || TaxKernel.K.«retired».bool a || TaxKernel.K.«disabledVeteran100Pct».bool (hr g) || TaxKernel.K.«disabledVeteran100Pct».bool g.raw || TaxKernel.K.«disabledVeteran100Pct».bool a || TaxKernel.K.«exPow».bool (hr g) || TaxKernel.K.«exPow».bool g.raw || TaxKernel.K.«medalOfHonor».bool (hr g) || TaxKernel.K.«medalOfHonor».bool g.raw || TaxKernel.K.«purpleHeart».bool (hr g) || TaxKernel.K.«purpleHeart».bool g.raw)))

/-- City of Hartford municipal FY2026/FY2027 Tax Levy Ordinances,operative paragraph1.
Final adopted substitutes https://hartford.civicweb.net/document/139628/ (2025 bill)
and https://hartford.civicweb.net/document/158986/ (2026 bill),read2026-11-28.
SHA2561d4b81610792ec7e759ed98807cfab827b96d3b16e6b2285f571e35cb03aaea7;
SHA2564e69632f5141821c45dcec8611081cf28fe8fee91772fdbefc60798a5cda0471.
Minutes140254(2025-05-21,8-1) and159467(2026-05-20,9-0) link these substitutes.
Input assessed is established net taxable assessment,not market valuation;
ordinary full-year listed real estate,no relief or district additions is conditional. -/
def hartfordRealCandidate (j : Json) : Bool :=
  TaxKernel.K.«region».str j == "CT-HARTFORD" &&
    (["home","realEstate"] : List String).contains (TaxKernel.K.«kind».str j)

def hartfordRealKnown (j : Json) (year : Nat) : Bool :=
  (year == 2025 || year == 2026) && hartfordRealCandidate j
    && TaxKernel.K.«assessed».has j && TaxKernel.K.«assessed».int j >= 0
    && (j.getObjValD TaxKernel.K.«assessed».name).compress == toString (TaxKernel.K.«assessed».int j)
    && mdOnlyKeys j ["id","kind","region","assessed","value",
      "hartfordOrdinaryTaxable","hartfordFullYear","hartfordNoDistrict","hartfordNoRelief","exempt"]
    && (["hartfordOrdinaryTaxable","hartfordFullYear","hartfordNoDistrict","hartfordNoRelief"] : List String).all
      (fun k => !has j k || (j.getObjValD k).compress == "true")
    && (!TaxKernel.K.«exempt».has j || (j.getObjValD TaxKernel.K.«exempt».name).compress == "false")

def hartfordRealRate (year : Nat) : Int :=
  --FY2026 paragraph1:"sixty-eight with0.95 of a mill(68.95)" onOct2024list,firstdueJuly2025.
  --FY2027 paragraph1:"sixty-nine with0.95 of a mill(69.95)" onOct2025list,firstdueJuly2026.
  if year == 2026 then 6995 else 6895

def hartfordRealF : Family :=
  { name := "4100 City of Hartford ordinary real estate levy", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      (arr (g.raw.getObjValD TaxKernel.K.«assets».name)).zipIdx.flatMap fun (j,i) =>
        if !hartfordRealKnown j g.year then [] else
          let base := TaxKernel.K.«assessed».int j
          [charge .propertyRecurrent "City of Hartford ordinary real estate levy" base id
            (fun b => divR .halfUp (b * hartfordRealRate g.year) 100000)
            (event := s!"asset {i+1}") (level := .local)
            (statute := s!"City of Hartford FY{g.year+1} Tax Levy Ordinance operativeparagraph1,adoptedsubstitute{if g.year == 2026 then 158986 else 139628};Oct{g.year-1}GrandList,firstdueJuly{g.year};{if g.year == 2026 then "69.95" else "68.95"}mills;stipulated net taxableassessment,ordinaryfull-year realestate,no relief/district additions;municipal component,integerUSD half-up display")] }

def hartfordRealNotes (g : CanonGlobal) : List String :=
  (arr (g.raw.getObjValD TaxKernel.K.«assets».name)).zipIdx.flatMap fun (j,i) =>
    if !hartfordRealCandidate j then [] else
      if !hartfordRealKnown j g.year then
        [s!"4100 grade C asset {i+1}: City of Hartford real estate levy unresolved; require supplied nonnegative integer net taxable assessed amount,2025/2026 billing year,ordinary full-year listed property and no relief or special-service district additions. Missing assessment,contrary exemption/district/period facts,explicit propertyState metadata,manual rates or other asset facts need their provisions;missing charge does not determine zero liability"]
      else
        [s!"4100 grade C asset {i+1}: City of Hartford ordinary real estate component on stipulated net taxable assessment is conditional on ordinary full-year listed property,no relief/exemption and no special-service district additions. Confirm hartfordOrdinaryTaxable,hartfordFullYear,hartfordNoDistrict,hartfordNoRelief=true and exempt=false. No market-value assessment or exemption entitlement is calculated;district levies,relief,installment dates,delinquency interest and statutory settlement rounding remain unresolved. Exact annual component {TaxKernel.K.«assessed».int j * hartfordRealRate g.year}/100000 USD before integerUSD half-up display"]

/-- City of Hartford municipal FY2026/FY2027 Tax Levy Ordinances paragraph1,
motor-vehicle exception pursuant to CGS12-71e;finaladoptedsubstitutes139628/158986.
https://hartford.civicweb.net/document/139628/ (bill firstdueJuly2025,Oct2024list),
https://hartford.civicweb.net/document/158986/ (bill firstdueJuly2026,Oct2025list).
Read2026-11-28;finalrenderedHTML SHA256
1d4b81610792ec7e759ed98807cfab827b96d3b16e6b2285f571e35cb03aaea7,
4e69632f5141821c45dcec8611081cf28fe8fee91772fdbefc60798a5cda0471.
Eachyear:"thirty-two with0.46 of a mill(32.46) ... motor vehicles within the City".
Established net taxable assessment and ordinary full-year listed car are stipulated;
no valuation ratio,depreciation,abatement or registration-time assessment is inferred. -/
def hartfordVehicleCandidate (j : Json) : Bool :=
  TaxKernel.K.«region».str j == "CT-HARTFORD" && TaxKernel.K.«kind».str j == "vehicle"

def hartfordVehicleKnown (j : Json) (year : Nat) : Bool :=
  (year == 2025 || year == 2026) && hartfordVehicleCandidate j
    && TaxKernel.K.«vehicleKind».str j == "car"
    && TaxKernel.K.«assessed».has j && TaxKernel.K.«assessed».int j >= 0
    && (j.getObjValD TaxKernel.K.«assessed».name).compress == toString (TaxKernel.K.«assessed».int j)
    && mdOnlyKeys j ["id","kind","vehicleKind","region","assessed","value","firstRegYear",
      "hartfordVehicleOrdinary","hartfordVehicleFullYear","hartfordVehicleNoRelief",
      "hartfordVehicleNoDistrict","exempt"]
    && (!TaxKernel.K.«firstRegYear».has j || ((j.getObjValD TaxKernel.K.«firstRegYear».name).compress == toString (TaxKernel.K.«firstRegYear».int j)
      && 0 <= TaxKernel.K.«firstRegYear».int j && TaxKernel.K.«firstRegYear».int j <= Int.ofNat year))
    && (["hartfordVehicleOrdinary","hartfordVehicleFullYear","hartfordVehicleNoRelief",
      "hartfordVehicleNoDistrict"] : List String).all
      (fun k => !has j k || (j.getObjValD k).compress == "true")
    && (!TaxKernel.K.«exempt».has j || (j.getObjValD TaxKernel.K.«exempt».name).compress == "false")

def hartfordVehicleF : Family :=
  { name := "4100 City of Hartford ordinary motor vehicle levy", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      (arr (g.raw.getObjValD TaxKernel.K.«assets».name)).zipIdx.flatMap fun (j,i) =>
        if !hartfordVehicleKnown j g.year then [] else
          let base := TaxKernel.K.«assessed».int j
          [charge .propertyRecurrent "City of Hartford ordinary motor vehicle levy" base id
            --FY2026/FY2027 paragraph1vehicleexception:"32.46 ... mills on the dollar".
            (fun b => divR .halfUp (b * 3246) 100000)
            (event := s!"asset {i+1}") (level := .local)
            (statute := s!"City of Hartford FY{g.year+1} Tax Levy Ordinance paragraph1motorvehicleexception,CGS12-71e,finaladoptedsubstitute{if g.year == 2026 then 158986 else 139628};Oct{g.year-1}GrandList,firstdueJuly{g.year};32.46mills onstipulated net taxableassessment,ordinaryfull-yearCitylistedcar,no relief/districtadditions;localcomponent,integerUSD half-up display")] }

def hartfordVehicleNotes (g : CanonGlobal) : List String :=
  (arr (g.raw.getObjValD TaxKernel.K.«assets».name)).zipIdx.flatMap fun (j,i) =>
    if !hartfordVehicleCandidate j then [] else
      if !hartfordVehicleKnown j g.year then
        [s!"4100 grade C asset {i+1}: City of Hartford motor vehicle levy unresolved;require supplied nonnegative integer net taxable assessed amount,car,2025/2026 billing year and ordinary full-year listed status with no relief/exemption/districtaddition. Contrary or malformed facts,other vehicleclasses,missing assessment,manualrates and explicitpropertyState metadata need their provisions;missing charge does not determine zero liability"]
      else
        [s!"4100 grade C asset {i+1}: City of Hartford motor vehicle component is conditional on stipulated ordinary full-year listed car,established net taxable assessment,no relief/exemption or districtaddition. Confirm hartfordVehicleOrdinary,hartfordVehicleFullYear,hartfordVehicleNoRelief,hartfordVehicleNoDistrict=true and exempt=false. Market valuation,depreciation,assessment ratio,registration-periodproration,abatement eligibility,districtlevies,installmentallocation,interest and statutorysettlementrounding are unresolved;exact annual component {TaxKernel.K.«assessed».int j * 3246}/100000 USD before integerUSD half-up display"]

/-- RCW82.87.020(7),(16),.040(1),.060(1),.100(1)(b),.150;
Washington STATE ordinary single-person brokerage-share scenario,2025/2026.
Official chapter https://app.leg.wa.gov/RCW/default.aspx?cite=82.87&full=true,
held exchange/law/US/wa_cg_rcw.body SHA256
85dc9a642305939f1440ad349a2ef0d36479f80d8ee03d83b7171d6a4cbda68a.
DOR indexed publication read2026-11-28,Updated Amounts table:
"Tax Year ... 2025 2026", "Standard Deduction ... 278,000 290,000".
https://dor.wa.gov/taxes-rates/other-taxes/capital-gains-tax/do-you-owe-capital-gains-tax
SHA2568732cf665eafe6c938717039e4471e30825369a3a2a518d676d784378a2b9fc5.
The stated ordinary scenario has WA domicile at sale,legal ownership,nonexempt
brokerage shares,no other gains/losses/deductions/credits. These conditions are
stipulated rather than inferred from the state label;contrary facts are unresolved. -/
def waCapitalCandidate (g : CanonGlobal) : Bool :=
  g.entity != .company && TaxKernel.K.«usState».str (hr g) == "WA"
    && (!g.disposals.isEmpty || g.household.capitalGains != 0)

def waCapitalKnown (g : CanonGlobal) : Bool :=
  let h := hr g
  (g.year == 2025 || g.year == 2026) && waCapitalCandidate g
    && g.household.adults.length == 1 && !g.household.married
    && g.incomes.isEmpty && g.household.capitalGains == 0
    && mdOnlyKeys h ["id","year","usState","adults","blind","married",
      "waCapitalDomiciledAtSale","waCapitalLegalOwner","waCapitalNonexemptBrokerage",
      "waCapitalNoOtherGainsLosses","waCapitalNoOtherDeductionsCredits"]
    && (["waCapitalDomiciledAtSale","waCapitalLegalOwner","waCapitalNonexemptBrokerage",
      "waCapitalNoOtherGainsLosses","waCapitalNoOtherDeductionsCredits"] : List String).all
        (mdInheritanceFact h)
    && (arr (g.raw.getObjValD TaxKernel.K.«disposals».name)).length == 1
    && (arr (g.raw.getObjValD TaxKernel.K.«disposals».name)).all (fun d =>
      mdOnlyKeys d [TaxKernel.K.«id».name,TaxKernel.K.«kind».name,TaxKernel.K.«cost».name,TaxKernel.K.«proceeds».name,TaxKernel.K.«heldMonths».name,TaxKernel.K.«date».name]
        && TaxKernel.K.«kind».str d == "listedShares"
        && TaxKernel.K.«cost».has d && TaxKernel.K.«proceeds».has d && TaxKernel.K.«heldMonths».has d
        && (d.getObjValD TaxKernel.K.«cost».name).compress == toString (TaxKernel.K.«cost».int d)
        && (d.getObjValD TaxKernel.K.«proceeds».name).compress == toString (TaxKernel.K.«proceeds».int d)
        && (d.getObjValD TaxKernel.K.«heldMonths».name).compress == toString (TaxKernel.K.«heldMonths».int d)
        && TaxKernel.K.«cost».int d >= 0 && TaxKernel.K.«proceeds».int d >= 0
        && TaxKernel.K.«heldMonths».int d >= 0
        && SharedFacts.validDate (TaxKernel.K.«date».str d)
        && (TaxKernel.K.«date».str d).startsWith s!"{g.year}-")

def waCapitalDeduction (year : Nat) : Int :=
  -- RCW82.87.060(1),.150;DOR Updated Amounts:"2025 2026 ... 278,000 290,000".
  if year == 2026 then 290000 else 278000

def waCapitalTaxNumerator (year : Nat) (gain : Int) : Int :=
  let base := pos (gain - waCapitalDeduction year)
  -- RCW82.87.040(1)(a):"seven percent";(b):"Beginning January1,2025",
  -- "2.90 percent ... Washington capital gains exceeding $1,000,000".
  base * 700 + pos (base - 1000000) * 290

def waCapitalCharges (g : CanonGlobal) : List Charge :=
  if !waCapitalKnown g then [] else
  let d := (arr (g.raw.getObjValD TaxKernel.K.«disposals».name)).headD Json.null
  -- RCW82.87.020(7):"held for more than one year";short-term sale is outside this levy.
  if TaxKernel.K.«heldMonths».int d <= 12 then [] else
  let gain := TaxKernel.K.«proceeds».int d - TaxKernel.K.«cost».int d
  [charge .pit "Washington capital gains excise tax" gain
    (fun b => pos (b - waCapitalDeduction g.year))
    (fun b => divR .halfUp (b * 700 + pos (b - 1000000) * 290) BP)
    (event := "annual capital gains") (level := .state)
    (statute := s!"RCW82.87.020(7),(16),.040(1)(a)-(b),.060(1),.100(1)(b),.150;WashingtonSTATE;{g.year}DORstandard deduction{waCapitalDeduction g.year};7percent plus2.9percent onpostdeduction excessover1000000;ordinarysingle-person WA-domiciled-at-sale legalowner nonexemptbrokerage listedshares heldover1year,noothergains/losses/deductions/credits;integerUSD half-up display")] 

def waCapitalNotes (g : CanonGlobal) : List String :=
  if !waCapitalCandidate g then [] else
  if !waCapitalKnown g then
    ["1100 grade C: Washington capital gains excise unresolved;requires ordinary single-person2025/2026 brokerage scenario,one dated listed-share sale with integer cost/proceeds/holdingperiod,WA domicile atsale,legalownership,noexemption and noother gains/losses/deductions/credits;directcapitalGains,multipleowners/events and specialfacts need further provisions;missing amount does not determinezero liability"]
  else
    [s!"1100 grade C: WashingtonSTATE capital gains excise on stipulated ordinary single-person brokerage facts,conditional on WA domicile atsale,legalownership,nonexemptshares and noothergains/losses/deductions/credits. Optional waCapitalDomiciledAtSale,waCapitalLegalOwner,waCapitalNonexemptBrokerage,waCapitalNoOtherGainsLosses,waCapitalNoOtherDeductionsCredits confirm these facts;false/malformed gives unresolved. RCW82.87.050/.070/.080/.100(2)/.160 exceptions,otherstate/BandOcredits,loss carryforwards,jointreturns and multieventnetting not calculated. {g.year}DORindexed deduction{waCapitalDeduction g.year};wholeUSD display is not statutorysettlement rounding"]

def stateF : Family :=
  { name := "state and local taxes (optional inputs: state income, estate, sales, occupancy, property, franchise)", covers := [],
    run := fun _ g prev =>
      if !keyed g then [] else
      (if g.entity == .company then companyCharges g prev ++ NyPit.companyCharges g ++ StatePitB3.ptetCompanyCharges g ++ StatePitB2.ncCompanyCharges g ++ UsGlobal.WvPit.wvCompanyCharges g ++ alCompanyCharges g ++ mnCompanyCharges g ++ moCompanyCharges g ++ utPtetCompanyCharges g ++ hiPtetCompanyCharges g ++ wiCompanyCharges g else statePit g ++ PaPit.nonresCharges g ++ UsGlobal.StateParams26.nonres26 g ++ PaPit.inheritanceCharges g ++ NyPit.transferCharges g ++ MaEstate.charges g ++ waCapitalCharges g ++ mdInheritanceCharges g ++ waEstateCharges g ++ mnEstateCharges g ++ mdEstateCharges g ++ ctEstateCharges g ++ ctGiftCharges g ++ hiEstateCharges g
        ++ (arr (g.raw.getObjValD TaxKernel.K.«transfers».name)).zipIdx.filterMap (fun (t, i) =>
          if !TaxKernel.K.«nyTaxableEstate».has t then none else
          -- usb1 30 Nov 2026: N.Y. Tax Law § 954 (a) (3): taxable gifts (IRC § 2503) within three years of death, deaths before 2032
          let e := pos (TaxKernel.K.«nyTaxableEstate».int t) + (if g.year < 2032 then pos (TaxKernel.K.«nyGiftsWithin3Years».int t) else 0)
          some (charge .estate "New York estate tax" e id (fun _ => nyEstateTax g.year e) (event := s!"transfer {i + 1}") (level := .state)
            (statute := "N.Y. Tax Law § 952 (b), (c): basic exclusion amount, phased out between 100 % and 105 % and lost above (booked on the recipient's line)"))))
      ++ salesCharges g ++ hotelCharges g ++ propertyCharges g ++ fairfaxVehicleCharges g ++ scHorryVehicleCharges g ++ scHorryPropertyCharges g ++ scLocalBusinessCharges g ++ scWithholdingCharges g ++ scPtetCharges g ++ paTruckCharges g ++ paVehicleSpecialCharges g ++ IndianaVehicle.charges g ++ OregonVehicle.charges g ++ ksNewEmployerUiCharges g ++ mtUiCharges g ++ ksPtetCharges g ++ ksVehicleCharges g ++ nmPtetCharges g ++ nmWeightDistanceCharges g ++ nmSeveranceCharges g ++ alWithholdingCharges g ++ alPtetCompositeCharges g }

/-- F.S. 201.02(1)(a), 2025 and 2026: "on each $100 of the consideration
therefor the tax shall be 70 cents"; "for each $100 or fractional part thereof".
USD output uses the adapter's whole-dollar half-up convention. -/
def flDeedAmount (consideration : Int) : Int :=
  divR .halfUp (70 * ((pos consideration + 99) / 100)) 100

/-- F.S. 201.02(1)(a), 201.031(1); Florida DOR documentary-stamp page,
read 2026-11-28: Miami-Dade "60 cents on each $100, or portion thereof";
county surtax "45 cents"; "not due ... only a single-family dwelling".
2025 Miami-Dade county-rate publication is unread; report unresolved instead.
Whole-dollar charge fields are accompanied by exact-cent diagnostics when needed. -/
def flMiamiDade (j : Json) : Bool :=
  let county := (TaxKernel.K.«county».str j).toLower
  county == "miami-dade" || county == "miami dade" || TaxKernel.K.«region».str j == "FL-Miami-Dade"

def flDeedPurchase (j : Json) : Bool :=
  let p := parsePurchase j
  p.kind.isRealEstate && [UsGlobal.UsPlace.«FL», UsGlobal.UsPlace.«FL-Escambia», UsGlobal.UsPlace.«FL-Miami-Dade»].contains (UsGlobal.UsPlace.ofText p.region)

def flDeedCents (base rate : Int) : Int := rate * ((pos base + 99) / 100)

/-- CGS12-494(a)(1),(b)(2)(A),(C)(i)-(ii),12-495; state level Connecticut.
Official CGA chapter223 heldct_conveyance_chapter_2025.body,read2026-11-28,
SHA256a02ecdf664a642150b140d01d3a0f8f46576190a3156063b335f9c2892dccbe0.
Publisher version date not stated;12-494(b)(2)(C) applies on and after2020-07-01,
continuing nonindexed rates in2025/2026;12-494(d)'s2026 index concerns revenue allocation.
Residential use,recorded deed,single-estate scope,grantor role and nonexempt status
require explicit typed input facts; missing or contrary facts withhold the amount with gradeC. -/
def ctDeedCandidate (j : Json) : Bool :=
  TaxKernel.K.«region».str j == "CT" && TaxKernel.K.«kind».str j == "realEstate"

def ctDeedKnown (g : CanonGlobal) (j : Json) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.entity == .household
    && TaxKernel.K.«usState».str (hr g) == "CT" && ctDeedCandidate j
    && (arr (g.raw.getObjValD TaxKernel.K.«purchases».name)).length == 1
    && mdOnlyKeys g.raw [TaxKernel.K.«id».name,TaxKernel.K.«year».name,TaxKernel.K.«country».name,TaxKernel.K.«entity».name,TaxKernel.K.«household».name,TaxKernel.K.«purchases».name]
    && mdOnlyKeys j ["id","kind","region","price","date","ctDeedResidential",
      "ctDeedRecorded","ctDeedSingleEstate","ctDeedGrantor","ctDeedExempt"]
    && TaxKernel.K.«price».has j && TaxKernel.K.«price».int j >= 0
    && (j.getObjValD TaxKernel.K.«price».name).compress == toString (TaxKernel.K.«price».int j)
    && (dateKey? (TaxKernel.K.«date».str j)).isSome
    && (TaxKernel.K.«date».str j).startsWith s!"{g.year}-"
    --CGS12-494(b)(2),12-495: residential estate,recorded deed and grantor role require explicit facts.
    && (["ctDeedResidential","ctDeedRecorded","ctDeedSingleEstate","ctDeedGrantor"] : List String).all
      (fun k => (j.getObjValD k).compress == "true")
    --CGS12-498: ordinary component requires explicit nonexempt status; absence is unresolved.
    && (j.getObjValD TaxKernel.K.«ctDeedExempt».name).compress == "false"

def ctDeedCents (consideration : Int) : Int :=
  let b := pos consideration
  if b < 2000 then 0 else
    --12-494(a):"equals or exceeds two thousand dollars";
    --(b)(2)(A):"three-quarters of one per cent" to800000=75basis points;
    --(C)(i):"one and one-quarter per cent" to2500000=125basis points;
    --(C)(ii):"two and one-quarter per cent" above2500000=225basis points.
    divR .halfUp (75 * min b 800000 + 125 * min (pos (b - 800000)) 1700000
      + 225 * pos (b - 2500000)) 100

/-- Chicago Municipal Code 3-33-030(A),(F), enacted 2008-02-06 and SO2011-8885.
Both 2025/2026: "$3.75 per $500.00 ... or fraction thereof"; the CTA portion
"shall be paid by the transferor". Buyer incidence is confirmed by Chicago Finance,
https://www.chicago.gov/city/en/depts/fin/supp_info/revenue/tax_list/real_property_transfertax.html,
read 2026-11-28, SHA256 0338ba358933b748705d0cdb1a31db0585caf820f4f74daf86736f857e7bd9a7.
Held enactments: exchange/law/US/il_chicago_journal_20080206_pp19933_19937.pdf
SHA256 e398295b6e338312a8a815bcedfd3b75ab1820d14b6d06f5447a37088b366fd2;
il_chicago_management_2012_pdf.body SHA256
eaef483ec8118b9df2e58d6a3435c4eb3bdd664b33fd8dd9b94dfa504537602b.
The narrow household home-purchase scope denotes the stipulated ordinary taxable
private cash conveyance. Supplied special facts are outside this scope. -/
def chicagoPurchase (j : Json) : Bool :=
  TaxKernel.K.«region».str j == "IL-CHICAGO"
    && (["home","realEstate"] : List String).contains (TaxKernel.K.«kind».str j)

def chicagoPurchaseKnown (g : CanonGlobal) (j : Json) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.entity == .household
    && mdOnlyKeys g.raw [TaxKernel.K.«id».name,TaxKernel.K.«year».name,TaxKernel.K.«country».name,TaxKernel.K.«entity».name,TaxKernel.K.«household».name,TaxKernel.K.«purchases».name]
    && mdOnlyKeys (hr g) [TaxKernel.K.«id».name,TaxKernel.K.«year».name,TaxKernel.K.«usState».name,TaxKernel.K.«adults».name]
    && (TaxKernel.K.«usState».str (hr g) == "IL" || TaxKernel.K.«usState».str (hr g) == "")
    && mdOnlyKeys j [TaxKernel.K.«id».name,TaxKernel.K.«kind».name,TaxKernel.K.«region».name,TaxKernel.K.«price».name,TaxKernel.K.«date».name,TaxKernel.K.«usChicagoOrdinaryTaxableTransfer».name]
    --3-33-030(A): ordinary taxable home purchase is the supplied scenario;
    --an optional contrary or malformed fact does not establish that scenario.
    && (match j.getObjVal? TaxKernel.K.«usChicagoOrdinaryTaxableTransfer».name with
      | .error _ => true
      | .ok v => v.compress == "true")
    && TaxKernel.K.«price».has j && TaxKernel.K.«price».int j >= 0
    && (j.getObjValD TaxKernel.K.«price».name).compress == toString (TaxKernel.K.«price».int j)
    && (dateKey? (TaxKernel.K.«date».str j)).isSome
    && (TaxKernel.K.«date».str j).startsWith s!"{g.year}-"
    && (arr ((hr g).getObjValD TaxKernel.K.«adults».name)).length == 1
    && (arr ((hr g).getObjValD TaxKernel.K.«adults».name)).all
      (fun a => mdOnlyKeys a [TaxKernel.K.«id».name,TaxKernel.K.«age».name])

/-- 3-33-030(A): 375 cents per whole or fractional $500 unit.
The under-$500 transfer exemption is stated on the official Chicago Finance page. -/
def chicagoCityCents (price : Int) : Int :=
  if price < 500 then 0 else 375 * ((price + 499) / 500)

def chicagoCityF : Family :=
  { name := "4400 Chicago purchaser real property transfer city tax", covers := [.transactions],
    run := fun _ g _ =>
      (arr (g.raw.getObjValD TaxKernel.K.«purchases».name)).zipIdx.flatMap fun (j,i) =>
        if !chicagoPurchase j || !chicagoPurchaseKnown g j || TaxKernel.K.«price».int j < 500 then [] else
          let base := TaxKernel.K.«price».int j
          [charge .transactions "Chicago purchaser real property transfer city tax" base id
            (fun b => divR .halfUp (chicagoCityCents b) 100)
            (event := s!"purchase {i+1}") (level := .local)
            (statute := s!"Chicago Municipal Code3-33-030(A);{g.year};Chicago municipality,Illinois;buyer City portion: $3.75 per $500 or fraction;ordinary taxable cash purchase scope;exact city tax {chicagoCityCents base} cents;integerUSD half-up display;CTA seller tax is separately unresolved")] }

def chicagoCityNotes (g : CanonGlobal) : List String :=
  (arr (g.raw.getObjValD TaxKernel.K.«purchases».name)).zipIdx.flatMap fun (j,i) =>
    if !chicagoPurchase j then [] else
    if !chicagoPurchaseKnown g j then
      [s!"4400 grade C purchase {i+1}: Chicago real property transfer tax unresolved: the supported scenario is a completed ordinary taxable private cash home purchase with legally established full consideration,no exemption or relief,same-year date and supported household buyer scope. Supplied contrary or special facts and malformed confirmation require separate treatment. A missing charge does not establish zero liability. City purchaser and CTA transferor liabilities require separate incidence;exempt-transferor substitution and unpaid-tax joint liability under3-33-030(F) remain unresolved"]
    else
      [s!"4400 grade C purchase {i+1}: Chicago City purchaser component applies to the stipulated ordinary taxable private cash home-purchase scope under3-33-030(A);exact tax {chicagoCityCents (TaxKernel.K.«price».int j)} cents,integerUSD half-up display without a statutory whole-dollar settlement determination. The separate CTA portion under3-33-030(F),$1.50 per $500 or fraction,is normally paid by the transferor and is not assigned to this purchaser. Seller liability,exempt-transferor substitution,unpaid-tax joint liability,refund qualification,state and county transfer components remain unresolved"]

/-- Pennsylvania STATE realty transfer tax, ordinary private fee-simple cash sale.
72 P.S. 8101-C (Value(1)),8102-C; Act77(1986) secs8-9,pp329-330:
"a State tax at the rate of one per cent of the value ... real estate".
Official held act: exchange/law/US/pa_rtt_1986_act77.body,
SHA256244867b0734919fca7b7fd05e474f5808a12f182e85e891c23faa32e72feead9.
61 Pa.Code91.111(a): "State tax at the rate of 1% of the value of the realty";
91.132(a): "total agreed consideration for the sale which is paid or to be paid".
Official pages read2026-11-28,consolidated through September5,2026:
https://www.pacodeandbulletin.gov/Display/pacode?file=/secure/pacode/data/061/chapter91/s91.111.html
SHA2560c4ab8a94328a6c610e69a3a1d3e83838a82c630bd3d90b68fdcc081980584a5;
https://www.pacodeandbulletin.gov/Display/pacode?file=/secure/pacode/data/061/chapter91/s91.132.html
SHA256d95752d15da81e27931e62e71afeb3ce396dcd0c5e35a7d80e5260e67e89a427.
Rate effective1988;consideration branch amended2007;nonindexed,unchanged both2025/2026.
Ordinary taxable private arm-length whole-interest sale,no additional consideration
or surviving liens is stipulated;unsupported/contrary facts remain unresolved. -/
def paDeedCandidate (j : Json) : Bool :=
  TaxKernel.K.«region».str j == "PA" && TaxKernel.K.«kind».str j == "realEstate"

def paDeedKnown (g : CanonGlobal) (j : Json) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.entity == .household
    && (arr (g.raw.getObjValD TaxKernel.K.«purchases».name)).length == 1
    && mdOnlyKeys g.raw [TaxKernel.K.«id».name,TaxKernel.K.«year».name,TaxKernel.K.«entity».name,TaxKernel.K.«country».name,TaxKernel.K.«household».name,TaxKernel.K.«purchases».name]
    && mdOnlyKeys (hr g) [TaxKernel.K.«id».name,TaxKernel.K.«year».name,TaxKernel.K.«usState».name,TaxKernel.K.«adults».name]
    && TaxKernel.K.«usState».str (hr g) == "PA"
    && (arr ((hr g).getObjValD TaxKernel.K.«adults».name)).length == 1
    && (arr ((hr g).getObjValD TaxKernel.K.«adults».name)).all (fun a => mdOnlyKeys a [TaxKernel.K.«id».name,TaxKernel.K.«age».name])
    && paDeedCandidate j
    && mdOnlyKeys j ["id","kind","region","county","date","price","assessmentValue",
      "paDeedArmLength","paDeedFeeSimple","paDeedPrivateParties",
      "paDeedNoExemption","paDeedNoAdditionalConsideration","familyTransfer"]
    && (!TaxKernel.K.«familyTransfer».bool j || !TaxKernel.K.«paDeedNoExemption».has j)
    && (["paDeedArmLength","paDeedFeeSimple","paDeedPrivateParties",
      "paDeedNoExemption","paDeedNoAdditionalConsideration"] : List String).all
        (mdInheritanceFact j)
    && TaxKernel.K.«price».has j && TaxKernel.K.«price».int j >= 0
    && (j.getObjValD TaxKernel.K.«price».name).compress == toString (TaxKernel.K.«price».int j)
    && (!TaxKernel.K.«assessmentValue».has j || (TaxKernel.K.«assessmentValue».int j >= 0
      && (j.getObjValD TaxKernel.K.«assessmentValue».name).compress == toString (TaxKernel.K.«assessmentValue».int j)))
    && SharedFacts.validDate (TaxKernel.K.«date».str j)
    && (TaxKernel.K.«date».str j).startsWith s!"{g.year}-"

/-- 56 Pa.B. 4325 (July 18, 2026): PA Department of Revenue 2025 Common Level Ratio Real Estate
Valuation Factors, effective July 1, 2026 through June 30, 2027 (Philadelphia 1.06 applies
July 1, 2026 through December 31, 2026 per footnote (a)). Stored in hundredths. -/
def paDeedClr2026H2Rows : List (String × Int) := [
  ("adams", 148),
  ("allegheny", 203),
  ("armstrong", 407),
  ("beaver", 134),
  ("bedford", 191),
  ("berks", 312),
  ("blair", 128),
  ("bradford", 599),
  ("bucks", 1786),
  ("butler", 1667),
  ("cambria", 893),
  ("cameron", 503),
  ("carbon", 581),
  ("centre", 610),
  ("chester", 327),
  ("clarion", 100),
  ("clearfield", 521),
  ("clinton", 193),
  ("columbia", 735),
  ("crawford", 633),
  ("cumberland", 156),
  ("dauphin", 261),
  ("delaware", 183),
  ("elk", 556),
  ("erie", 199),
  ("fayette", 246),
  ("forest", 877),
  ("franklin", 1389),
  ("fulton", 495),
  ("greene", 275),
  ("huntingdon", 800),
  ("indiana", 142),
  ("jefferson", 524),
  ("juniata", 1351),
  ("lackawanna", 100),
  ("lancaster", 200),
  ("lawrence", 220),
  ("lebanon", 192),
  ("lehigh", 213),
  ("luzerne", 114),
  ("lycoming", 229),
  ("mckean", 208),
  ("mercer", 952),
  ("mifflin", 483),
  ("monroe", 227),
  ("montgomery", 336),
  ("montour", 223),
  ("northampton", 621),
  ("northumberland", 1053),
  ("perry", 100),
  ("philadelphia", 106),
  ("pike", 1124),
  ("potter", 621),
  ("schuylkill", 100),
  ("snyder", 1087),
  ("somerset", 552),
  ("sullivan", 247),
  ("susquehanna", 613),
  ("tioga", 125),
  ("union", 233),
  ("venango", 205),
  ("warren", 100),
  ("washington", 147),
  ("wayne", 149),
  ("westmoreland", 1149),
  ("wyoming", 901),
  ("york", 205)
]

-- provenance: statute (expected table parsed from the official source law/pa_bulletin_56-4325_clr_20261128.html (56 Pa.B. 4325, 18 July 2026;
-- sha256 in UsGlobal/TableAnchorsPa.lean); parser the build tools)
/-- The factors of all 67 counties are the Department of Revenue's notice (Philadelphia 1.06, footnote (a)). -/
theorem paDeedClr2026H2Rows_matches_source : paDeedClr2026H2Rows = UsTableAnchors.expectedPaDeedClr2026H2 := by
  decide +kernel

/-- The CLR factor of a county (name trimmed, lower case) in `paDeedClr2026H2Rows`; `none` for any other name. -/
def paDeedClr2026H2 (county : String) : Option Int :=
  paDeedClr2026H2Rows.lookup county.trimAscii.toString.toLower

def paDeedPurchases (g : CanonGlobal) : List Json :=
  let top := arr (g.raw.getObjValD TaxKernel.K.«purchases».name)
  let nested :=
    if g.entity == .company then arr ((co g).getObjValD TaxKernel.K.«purchases».name)
    else arr ((hr g).getObjValD TaxKernel.K.«purchases».name)
  top ++ nested

def paDeedDecimalFactor (j : Json) (k : String) : Option (Int × Int) :=
  match j.getObjVal? k with
  | .ok (.num n) =>
    if n.mantissa > 0 then some (n.mantissa, Int.ofNat (10 ^ n.exponent)) else none
  | _ => none

/-- 72 P.S. § 8101-C ("Value"); 61 Pa. Code §§ 91.131, 91.135: computed value = assessed value × CLR factor.
Returns `some computedVal` only when the input explicitly supplies `computedValue`, a CLR factor
(`clrFactorHundredths`, `clrFactor`, `commonLevelRatioFactor`), or `useComputedValue = true` with a
non-negative `assessmentValue` and a county in the 56 Pa.B. 4325 table (2026 H2). -/
def paDeedComputedValue? (year : Nat) (j : Json) : Option Int :=
  if TaxKernel.K.«computedValue».has j && TaxKernel.K.«computedValue».int j >= 0 then
    some (TaxKernel.K.«computedValue».int j)
  else
    let assessed := if TaxKernel.K.«assessmentValue».has j then TaxKernel.K.«assessmentValue».int j else TaxKernel.K.«assessedValue».int j
    let hasAssessed := (TaxKernel.K.«assessmentValue».has j || TaxKernel.K.«assessedValue».has j) && assessed >= 0
    if !hasAssessed then none
    else if TaxKernel.K.«clrFactorHundredths».has j && TaxKernel.K.«clrFactorHundredths».int j > 0 then
      some (divR .halfUp (assessed * TaxKernel.K.«clrFactorHundredths».int j) 100)
    else match paDeedDecimalFactor j "clrFactor" with
    | some (num, den) => some (divR .halfUp (assessed * num) den)
    | none => match paDeedDecimalFactor j "commonLevelRatioFactor" with
      | some (num, den) => some (divR .halfUp (assessed * num) den)
      | none =>
        if TaxKernel.K.«useComputedValue».bool j && year == 2026 then
          let dt := TaxKernel.K.«date».str j
          if dt == "" || dt >= "2026-07-01" then
            match paDeedClr2026H2 (TaxKernel.K.«county».str j) with
            | some f => some (divR .halfUp (assessed * f) 100)
            | none => none
          else none
        else none

def paDeedBase? (year : Nat) (j : Json) : Option Int :=
  match paDeedComputedValue? year j with
  | some cv => some cv
  | none =>
    if TaxKernel.K.«price».has j && TaxKernel.K.«price».int j >= 0 then some (TaxKernel.K.«price».int j)
    else if TaxKernel.K.«amount».has j && TaxKernel.K.«amount».int j >= 0 then some (TaxKernel.K.«amount».int j)
    else none

/-- Extended PA 1% realty transfer tax scope under 72 P.S. §§ 8101-C ("Person": "Every natural person,
association, or corporation"), 8102-C ("Every person ... a State tax at the rate of one per cent of the
value of the real estate"); 61 Pa. Code §§ 91.111, 91.131, 91.132, 91.135:
(1) corporate deeds (`entity == .company`, 2025-2026, single or multiple purchases);
(2) CLR computed-value transfers (`paDeedComputedValue?` explicit);
(3) multiple household purchases or household-nested purchases (2026, or 2025 with `amount`/nested).
Leaves `paDeedKnown` untouched so single-purchase grade-C household refusal checks stay intact. -/
def paDeedExtKnown (g : CanonGlobal) (j : Json) : Bool :=
  let noNegFlag (k : String) : Bool :=
    match j.getObjVal? k with | .ok (.bool false) => false | _ => true
  let hasCv := (paDeedComputedValue? g.year j).isSome
  let baseOk := (paDeedBase? g.year j).isSome
  let flagsOk :=
    noNegFlag "paDeedFeeSimple" && noNegFlag "paDeedPrivateParties"
    && noNegFlag "paDeedNoExemption" && noNegFlag "paDeedNoAdditionalConsideration"
    && (hasCv || noNegFlag "paDeedArmLength")
  (g.year == 2025 || g.year == 2026) && paDeedCandidate j && baseOk && flagsOk &&
    (g.entity == .company
      || hasCv
      || (g.entity == .household && g.year >= 2026 &&
          ((paDeedPurchases g).length >= 2 || (arr ((hr g).getObjValD TaxKernel.K.«purchases».name)).length >= 1 || TaxKernel.K.«amount».has j))
      || (g.entity == .household && g.year == 2025 &&
          ((arr ((hr g).getObjValD TaxKernel.K.«purchases».name)).length >= 1 || TaxKernel.K.«amount».has j)))

def paDeedF : Family :=
  { name := "4400 Pennsylvania ordinary realty transfer state tax", covers := [.transactions],
    run := fun _ g _ =>
      (paDeedPurchases g).zipIdx.flatMap fun (j,i) =>
        let std := paDeedKnown g j
        let ext := !std && paDeedExtKnown g j
        if !std && !ext then [] else
        let base := if std then TaxKernel.K.«price».int j else (paDeedBase? g.year j).getD 0
        -- 72 P.S. 8102-C.3(6) (Act 1986-77 s.11; 61 Pa.Code 91.193(b)(6)): the tax "shall not be
        -- imposed upon ... A transfer between husband and wife, ... between parent and child or
        -- the spouse of such child, between brother or sister ... and between a grandparent and
        -- grandchild"; familyTransfer=true is the supplied relationship fact. The one-year
        -- subsequent-transfer recapture is not modelled.
        let fam := TaxKernel.K.«familyTransfer».bool j || TaxKernel.K.«exempt».bool j
        let stat :=
          if std then
            s!"72 P.S.8101-C(Value1),8102-C;61Pa.Code91.111(a)-(b),91.132(a);Pennsylvania STATE;{g.year};1% of stipulated total agreed consideration in ordinary private arm-length fee-simple sale,including no additional consideration or surviving liens;assessmentValue not used in this consideration branch;full state transaction liability under joint/several duty,party sharing not determined;local levies excluded;integerUSD half-up display"
          else
            let mode := if (paDeedComputedValue? g.year j).isSome then "computed value (assessed × CLR factor, 61 Pa. Code § 91.135; 56 Pa.B. 4325)" else "agreed consideration (61 Pa. Code § 91.132(a))"
            s!"72 P.S. §§ 8101-C, 8102-C; 61 Pa. Code §§ 91.111(a), 91.131, 91.132, 91.135; Pennsylvania STATE; {g.year}; 1% of {mode} (base {base}); local levies excluded"
        [charge .transactions "Pennsylvania realty transfer state tax" base id
          --61Pa.Code91.111(a):"rate of 1%";91.132(a):"total agreed consideration";91.135:"computed value".
          (fun b => if fam then 0 else divR .halfUp b 100)
          (event := s!"purchase {i+1}") (level := .state)
          (statute := stat)] }

def paDeedNotes (g : CanonGlobal) : List String :=
  (arr (g.raw.getObjValD TaxKernel.K.«purchases».name)).zipIdx.flatMap fun (j,i) =>
    if !paDeedCandidate j then [] else
    if !paDeedKnown g j then
      [s!"4400 grade C purchase {i+1}: Pennsylvania STATE realty transfer tax unresolved;requires one ordinary private arm-length fee-simple taxable cash sale,full consideration,valid same-year2025/2026 date and supported household scope;contrary/malformed or additional lien,exemption,partial-interest,assignment/construction facts require their provisions;missing amount does not determine zero liability"]
    else
      [s!"4400 grade C purchase {i+1}: Pennsylvania STATE amount is conditional on stipulated completed taxable private arm-length fee-simple sale,no exemption,additional consideration,assignment/construction or surviving lien. Optional paDeedArmLength,paDeedFeeSimple,paDeedPrivateParties,paDeedNoExemption,paDeedNoAdditionalConsideration confirm that scope;false/malformed withholds this component. 61Pa.Code91.111(b) imposes joint/several state payment duty;private cost sharing and municipal/county amounts not determined. 91.132(a) uses consideration {TaxKernel.K.«price».int j},not county assessment;exact state tax {TaxKernel.K.«price».int j} cents before wholeUSD half-up display;statutory settlement rounding unread"]

def ctDeedF : Family :=
  { name := "4400 Connecticut residential conveyance state tax", covers := [.transactions],
    run := fun _ g _ =>
      (arr (g.raw.getObjValD TaxKernel.K.«purchases».name)).zipIdx.flatMap fun (j,i) =>
        if !ctDeedKnown g j || TaxKernel.K.«price».int j < 2000 then [] else
          let base := TaxKernel.K.«price».int j
          [charge .transactions "Connecticut residential conveyance state tax" base id
            (fun b => divR .halfUp (ctDeedCents b) 100)
            (event := s!"purchase {i+1}") (level := .state)
            (statute := s!"CGS12-494(a)(1),(b)(2)(A),(C)(i)-(ii),12-495;{g.year};Connecticut state only;explicitly confirmed single residential estate,recorded nonexempt deed,full consideration,entity is grantor;0.75percent to800000,1.25percent to2500000,2.25percent above;class tax {ctDeedCents base} cents;integerUSD half-up display,municipal tax and other provisions unresolved")] }

def ctDeedNotes (g : CanonGlobal) : List String :=
  (arr (g.raw.getObjValD TaxKernel.K.«purchases».name)).zipIdx.flatMap fun (j,i) =>
    if !ctDeedCandidate j then [] else
      if !ctDeedKnown g j then
        [s!"4400 grade C purchase {i+1}: Connecticut conveyance amount unresolved for these facts; ordinary state component requires a single residential estate,completed recorded deed,full nonnegative legal consideration,grantor status,no exemption and matching2025/2026 date. Nonresidential use,foreclosure,exemptions,multiple deeds/estates and additional facts need their provisions; missing charge does not determine zero liability"]
      else
        [s!"4400 grade C purchase {i+1}: Connecticut state conveyance component uses explicit supplied single residential estate,recorded nonexempt deed,full consideration and entity-grantor facts under CGS12-494/495. ctDeedResidential,ctDeedRecorded,ctDeedSingleEstate,ctDeedGrantor=true and ctDeedExempt=false are required; their legal accuracy is not independently adjudicated. Below2000 the ordinary component is outside the statutory charge. Municipal12-494(a)(2),(c),exemption adjudication under12-498,credits and statutory settlement rounding are unresolved; exact state class tax {ctDeedCents (TaxKernel.K.«price».int j)} cents,integerUSD half-up display;event booking does not determine purchaser liability"]

def flDeedF : Family :=
  { name := "4400 Florida ordinary deed documentary stamp tax", covers := [.transactions],
    run := fun _ g _ =>
      if g.year != 2025 && g.year != 2026 then [] else
      (arr (g.raw.getObjValD TaxKernel.K.«purchases».name)).zipIdx.flatMap fun (j, i) =>
        let p := parsePurchase j
        let miami := flMiamiDade j
        -- F.S.201.02(1)(a),2025/2026: tax upon deeds; Miami-Dade requires explicit completed-deed confirmation (QA3#79).
        if !flDeedPurchase j || !TaxKernel.K.«usFlDeedOrdinary».bool j (!miami)
            || (miami && g.year != 2026) then []
        else
          let base := pos (TaxKernel.K.«usFlDeedTaxableConsideration».int j p.price)
          let exempt := TaxKernel.K.«usFlDeedExempt».bool j
          let rate : Int := if miami then 60 else 70
          let state := charge .transactions "Florida ordinary deed documentary stamp tax" base id
            (fun b => if exempt then 0 else divR .halfUp (flDeedCents b rate) 100)
            (event := s!"purchase {i + 1}") (level := .state)
            (statute := "Florida Statutes 201.02(1)(a), (6)-(8), 201.031(1); official 2025/2026 Senate editions and Florida DOR page read 2026-11-28: ordinary completed deed, full consideration, supplied exemption; 70 cents per $100 or portion outside Miami-Dade, 60 cents in Miami-Dade for 2026")
          [state] ++
            if miami && TaxKernel.K.«usFlDeedSingleFamilyOnly».has j && !TaxKernel.K.«usFlDeedSingleFamilyOnly».bool j then
              [charge .transactions "Miami-Dade documentary stamp surtax" base id
                (fun b => if exempt then 0 else divR .halfUp (flDeedCents b 45) 100)
                (event := s!"purchase {i + 1}") (level := .local)
                (statute := "Florida Statutes 201.031(1), county level Miami-Dade; Florida DOR current page read 2026-11-28: 45 cents per $100 or portion; applies only when the document does not transfer solely a single-family dwelling")]
            else [] }

def flDeedNotes (g : CanonGlobal) : List String :=
  (arr (g.raw.getObjValD TaxKernel.K.«purchases».name)).zipIdx.flatMap fun (j, i) =>
    if !flDeedPurchase j || TaxKernel.K.«usFlDeedExempt».bool j then [] else
      let miami := flMiamiDade j
      let base := pos (TaxKernel.K.«usFlDeedTaxableConsideration».int j (parsePurchase j).price)
      let rate : Int := if miami then 60 else 70
      let cents := flDeedCents base rate
      when (miami && g.year != 2026)
        s!"4400 grade C purchase {i + 1}: Miami-Dade applicable year rate is unread for {g.year}; absent amounts do not establish zero liability" ++
      when (miami && !TaxKernel.K.«usFlDeedOrdinary».has j)
        s!"4400 grade C purchase {i + 1}: Miami-Dade state documentary stamp calculation is conditional on an ordinary completed taxable deed; supply usFlDeedOrdinary to confirm document status" ++
      when (miami && g.year == 2026 && !TaxKernel.K.«usFlDeedSingleFamilyOnly».has j)
        s!"4400 grade C purchase {i + 1}: Miami-Dade county surtax is unresolved; supply usFlDeedSingleFamilyOnly. F.S.201.031(1) excludes a document transferring only a single-family dwelling; absent surtax does not establish zero liability" ++
      when ((!miami || g.year == 2026) && TaxKernel.K.«usFlDeedOrdinary».bool j (!miami) && cents % 100 != 0)
        s!"4400 grade C purchase {i + 1}: exact Florida state documentary stamp tax is {cents} cents; charge fields use integer USD and half-up display rounding, without a statutory whole-dollar rounding determination" ++
      when (miami && g.year == 2026 && TaxKernel.K.«usFlDeedOrdinary».bool j (!miami) && TaxKernel.K.«usFlDeedSingleFamilyOnly».has j && !TaxKernel.K.«usFlDeedSingleFamilyOnly».bool j && flDeedCents base 45 % 100 != 0)
        s!"4400 grade C purchase {i + 1}: exact Miami-Dade county surtax is {flDeedCents base 45} cents; charge fields use integer USD and half-up display rounding, without a statutory whole-dollar rounding determination"

/-- D.C.Law25-217 Section6073, 18DCMR401.19: "Unladen vehicle weight"
by city-mpg bands20-or-less,21-25,26-30,31-39,40-or-more and electric:
3499lb-or-less:9.0%,5.0%,3.1%,2.2%,1.5%,1.0%;3500-4999lb:
10.0%,6.0%,4.1%,3.2%,2.5%,2.0%;5000lb-or-more:
11.0%,7.0%,5.1%,4.2%,3.5%,3.0%. DMV publishes these from2025-02-17. -/
def dcTitleRate (weight cityMpg : Int) (electric : Bool) : Int :=
  let first : Int := if electric then 100 else
    if cityMpg <= 20 then 900 else if cityMpg <= 25 then 500
    else if cityMpg <= 30 then 310 else if cityMpg <= 39 then 220 else 150
  first + (if weight <= 3499 then 0 else if weight <= 4999 then 100 else 200)

/-- D.C. Code § 50-2201.03(j)(1) statutory weight-class excise tax rates (basis points):
"Class I (3,499 pounds or less) 6%; Class II (3,500-4,999 pounds) 7%;
Class III (5,000 pounds or greater) 8%."
Applies without the § 50-2201.03(j)(1A) fuel-efficiency modification to trailers
(§ 50-2201.03(j)(1A)(G)(i)(II)), EITC claimants (§ 50-2201.03(j)(1A)(G)(i)(I);
DC DMV Vehicle Title and Excise Tax Fees page read 2026-12-04: EITC claimants may elect
weight class 6%/7%/8% or MPG schedule depending on lowest cost), and non-passenger
motor vehicles without window-label city MPG (§ 50-2201.03(j)(1), (1A)(B)). -/
def dcTitleBaseRate (weight : Int) : Int :=
  if weight <= 3499 then 600 else if weight <= 4999 then 700 else 800

def dcTitleHasMpgInfo (j : Json) : Bool :=
  let fuel := TaxKernel.K.«fuel».str j
  ["gasoline", "diesel", "hybrid", "electric"].contains fuel
    && (fuel == "electric" || TaxKernel.K.«cityMpg».int j > 0)

def dcTitleEffectiveRate (j : Json) : Int :=
  let w := TaxKernel.K.«unladenWeightLb».int j
  let vk := TaxKernel.K.«vehicleKind».str j
  let baseR := dcTitleBaseRate w
  if vk == "trailer" then baseR
  else if j.getObjValD TaxKernel.K.«dcEitcClaimedAndReceived».name == Json.bool true then
    if dcTitleHasMpgInfo j then
      min baseR (dcTitleRate w (TaxKernel.K.«cityMpg».int j) (TaxKernel.K.«fuel».str j == "electric"))
    else baseR
  else if dcTitleHasMpgInfo j then
    dcTitleRate w (TaxKernel.K.«cityMpg».int j) (TaxKernel.K.«fuel».str j == "electric")
  else baseR

def dcTitlePurchases (g : CanonGlobal) : List Json :=
  arr (g.raw.getObjValD TaxKernel.K.«purchases».name) ++ arr (g.household.raw.getObjValD TaxKernel.K.«purchases».name)

-- Code50-2201.03(j)(1): a possible purchase triggers a notice; title issuance must be explicit to price it.
def dcTitleCandidate (j : Json) : Bool :=
  TaxKernel.K.«kind».str j == "vehicle" && TaxKernel.K.«region».str j == "DC"
    && j.getObjValD TaxKernel.K.«dcTitleIssued».name != Json.bool false

/-- Code50-2201.03(j)(1)-(2), (1A)(G): tax at title issuance on determined fair-market
value. The fixture's assessed is stipulated FMV; fairMarketValue also accepted.
For 2025: unchanged (dated ordinary passenger-sale titles from 2025-02-17 with
dcEitcClaimedAndReceived=false).
For 2026: also models trailers (§ 50-2201.03(j)(1A)(G)(i)(II)), EITC claimants
(§ 50-2201.03(j)(1A)(G)(i)(I), lowest of 6%/7%/8% weight class or MPG schedule),
and non-passenger motor vehicles (suv, truck, van, motorcycle, commercial).
Exemption eligibility under (j)(1),(3) is supplied as dcTitleExempt. -/
def dcTitleKnown (j : Json) (year : Nat) : Bool :=
  let date := TaxKernel.K.«date».str j
  let vk := TaxKernel.K.«vehicleKind».str j
  let common := (TaxKernel.K.«fairMarketValue».has j || TaxKernel.K.«assessed».has j)
    && TaxKernel.K.«unladenWeightLb».int j > 0
    && j.getObjValD TaxKernel.K.«dcTitleIssued».name == Json.bool true
    && j.getObjValD TaxKernel.K.«dcTitleOrdinarySale».name == Json.bool true
    && ([Json.bool false, Json.bool true].contains (j.getObjValD TaxKernel.K.«dcTitleExempt».name))
  if year == 2025 then
    date.startsWith "2025-" && decide (date >= "2025-02-17") && common
      && dcTitleHasMpgInfo j
      && ["car", "passenger"].contains vk
      && j.getObjValD TaxKernel.K.«dcEitcClaimedAndReceived».name == Json.bool false
  else if year == 2026 then
    date.startsWith "2026-" && common && (
      if vk == "trailer" then true
      else if j.getObjValD TaxKernel.K.«dcEitcClaimedAndReceived».name == Json.bool true then
        ["car", "passenger", "suv", "truck", "van", "motorcycle", "commercial"].contains vk
      else if j.getObjValD TaxKernel.K.«dcEitcClaimedAndReceived».name == Json.bool false then
        (["car", "passenger", "suv", "truck", "van", "motorcycle", "commercial"].contains vk && dcTitleHasMpgInfo j)
          || ["motorcycle", "commercial"].contains vk
      else false)
  else false

def dcTitleF : Family :=
  { name := "5121 District of Columbia vehicle titling excise", covers := [.excise],
    run := fun _ g _ =>
      (dcTitlePurchases g).zipIdx.filterMap fun (j, i) =>
        if !dcTitleCandidate j || !dcTitleKnown j g.year then none else
        let fmv := pos (TaxKernel.K.«fairMarketValue».int j (TaxKernel.K.«assessed».int j))
        let rate := dcTitleEffectiveRate j
        some (charge .excise "District of Columbia vehicle titling excise" fmv id
          (fun b => if TaxKernel.K.«dcTitleExempt».bool j then 0 else bp b rate)
          (event := s!"purchase {i + 1}") (level := .state)
          (statute := "D.C. Code § 50-2201.03(j)(1), (1A)(G), (2), (3); D.C. Law 25-217 §§ 6072-6073, 18 DCMR § 401.19; DC DMV Vehicle Title and Excise Tax Fees (read 2026-12-04): 2026 includes MPG/weight schedule, EITC election (lowest of 6%/7%/8% weight class or MPG schedule), trailers (6%/7%/8%), and non-passenger kinds; fees separate")) }

def dcTitleNotes (g : CanonGlobal) : List String :=
  when ((dcTitlePurchases g).any (fun j =>
      dcTitleCandidate j && !dcTitleKnown j g.year))
    "5121 grade C: District of Columbia titling excise is unresolved for this purchase: require explicit dcTitleIssued=true, dcTitleOrdinarySale=true, boolean dcTitleExempt, same-year title date (from 2025-02-17 in 2025), determined fairMarketValue or stipulated assessed FMV, unladenWeightLb, and for non-trailer/non-EITC vehicles fuel and cityMpg (except electric, motorcycle, commercial in 2026). This notice does not establish zero liability"

/-- Washington STATE motor-vehicle retail supplements, RCW82.08.020(3),.817.
2025 c417(ESSB5801) secs201,203 effectiveJanuary1,2026:
"additional tax of ((three-tenths)) five-tenths of one percent";
"additional tax of eight percent" on excess over the deduction.
Held signed act exchange/law/US/wa_sales_act5801.body SHA256
 a89ae0f23560760951198a3bac5837b6e509b464df9f3dc72055d443d82ecb31.
2026 c255(ESHB2711) secs101,201 effectiveJuly1,2026,
exchange/law/US/wa_sales_act2711.body SHA256
5fe6c0d5d1e336938d828758616204fde4b37f991be7e6a59167412141c036b0.
Current RCW82.08.817 official held copy SHA256
8047169b21ca5c55dbf3682c8a087b5e030ff404cc0dbf349950d237424a369a.
DOR https://dor.wa.gov/taxes-rates/other-taxes/luxury-motor-vehicle-tax,
read2026-11-28 SHA256e588a1d8c02249ea658057519a2fdf631e399980c5bd34e45c21d2927e237d59:
"Jan. 1, 2026, through Jun. 30, 2026 ... $100,000 per vehicle";
"July 1, 2026 – June 30, 2027 $102,000".
Ordinary noncommercial passenger-car dealer sale,GVWR<=10000lb,no trade-in,
exemption,rental/lease or local rate are stipulated;contrary facts unresolved. -/
def waMotorSaleCandidate (p : Json) : Bool :=
  TaxKernel.K.«kind».str p == "vehicle" && TaxKernel.K.«region».str p == "WA"

def waMotorSaleKnown (g : CanonGlobal) (p : Json) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.entity == .household
    && TaxKernel.K.«usState».str (hr g) == "WA"
    && mdOnlyKeys g.raw [TaxKernel.K.«id».name,TaxKernel.K.«country».name,TaxKernel.K.«entity».name,TaxKernel.K.«year».name,TaxKernel.K.«date».name,TaxKernel.K.«household».name,TaxKernel.K.«purchases».name]
    && mdOnlyKeys (hr g) [TaxKernel.K.«id».name,TaxKernel.K.«year».name,TaxKernel.K.«usState».name,TaxKernel.K.«adults».name]
    && (arr ((hr g).getObjValD TaxKernel.K.«adults».name)).length == 1
    && (arr ((hr g).getObjValD TaxKernel.K.«adults».name)).all (fun a => mdOnlyKeys a [TaxKernel.K.«id».name,TaxKernel.K.«age».name])
    && (arr (g.raw.getObjValD TaxKernel.K.«purchases».name)).length == 1
    && waMotorSaleCandidate p && TaxKernel.K.«salesTaxState».str p == "WA"
    -- RCW82.08.020(3),.817(4)(b): nonexemption must be a well-typed supplied fact.
    && (match p.getObjVal? TaxKernel.K.«exemption».name with
      | .ok (.str s) => s == ""
      | _ => false)
    && TaxKernel.K.«localRateBp».has p && (p.getObjValD TaxKernel.K.«localRateBp».name).compress == "0"
    && TaxKernel.K.«price».has p && TaxKernel.K.«price».int p >= 0
    && (p.getObjValD TaxKernel.K.«price».name).compress == toString (TaxKernel.K.«price».int p)
    && SharedFacts.validDate (TaxKernel.K.«date».str p)
    && (TaxKernel.K.«date».str p).startsWith s!"{g.year}-"
    && mdOnlyKeys p ["id","kind","region","salesTaxState","price","date","localRateBp","exemption",
      "vehicleKind","gvwrPounds","waVehiclePassengerCar","waVehicleNoncommercial",
      "waVehicleDealerRetail","waVehicleNoTradeIn","waVehicleNoExemption"]
    && (!TaxKernel.K.«vehicleKind».has p || TaxKernel.K.«vehicleKind».str p == "car")
    && (!TaxKernel.K.«gvwrPounds».has p || ((p.getObjValD TaxKernel.K.«gvwrPounds».name).compress == toString (TaxKernel.K.«gvwrPounds».int p)
      && TaxKernel.K.«gvwrPounds».int p > 0 && TaxKernel.K.«gvwrPounds».int p <= 10000))
    && (["waVehiclePassengerCar","waVehicleNoncommercial","waVehicleDealerRetail",
      "waVehicleNoTradeIn","waVehicleNoExemption"] : List String).all (mdInheritanceFact p)

def waMotorAddonBp (year : Nat) : Int :=
  --RCW82.08.020(3),ESSB5801sec201effectiveJan1,2026:0.3% becomes0.5%.
  if year == 2026 then 50 else 30

def waMotorLuxuryDeduction (date : String) : Int :=
  --RCW82.08.817(2):"$100,000 for fiscal year 2026";DORdatedtable:"$102,000" July1,2026.
  if decide (date >= "2026-07-01") then 102000 else 100000

def waMotorSaleF : Family :=
  { name := "5112 Washington motor vehicle retail supplements", covers := [.salesTax],
    run := fun _ g _ =>
      (arr (g.raw.getObjValD TaxKernel.K.«purchases».name)).zipIdx.flatMap fun (p,i) =>
        if !waMotorSaleKnown g p then [] else
        let price := TaxKernel.K.«price».int p
        let date := TaxKernel.K.«date».str p
        [charge .salesTax "Washington motor vehicle retail add-on" price id
          (fun b => divR .halfUp (b * waMotorAddonBp g.year) BP)
          (event := s!"purchase {i+1}") (level := .state)
          (statute := s!"RCW82.08.020(3);2025c417sec201effective2026-01-01,2026c255sec101;Washington STATE;{date};ordinary nonexempt passenger-car dealer sale,no trade-in/rental/lease,localratezero;{if g.year == 2026 then "0.5" else "0.3"}% additional retail tax;ordinary retail tax remains separate;integerUSD half-up display")] ++
        (if g.year != 2026 then [] else
          [charge .salesTax "Washington luxury motor vehicle retail tax" price
            (fun b => pos (b - waMotorLuxuryDeduction date))
            --RCW82.08.817(1)(b)(i):excess "multiplied by eight percent".
            (fun b => divR .halfUp (b * 800) BP)
            (event := s!"purchase {i+1}") (level := .state)
            (statute := s!"RCW82.08.817(1)(a),(b)(i),(2),(4);2025c417sec203effective2026-01-01,2026c255sec201;Washington STATE;{date};8% of price-plus-trade-in excess over dated DOR deduction{waMotorLuxuryDeduction date};stipulated passenger-car dealer sale,GVWR<=10000lb,noncommercial,no trade-in/exemption/rental/lease;ordinary retail andmotor add-on taxes remain separate;integerUSD half-up display")]) }

def waMotorSaleNotes (g : CanonGlobal) : List String :=
  (arr (g.raw.getObjValD TaxKernel.K.«purchases».name)).zipIdx.flatMap fun (p,i) =>
    if !waMotorSaleCandidate p then [] else
    if !waMotorSaleKnown g p then
      [s!"5112 grade C purchase {i+1}: Washington vehicle-specific retail supplements unresolved;requires supported2025/2026 single household passenger-car dealer sale inWA,nonnegative integer fullprice,valid same-year date,exemption empty,localRateBp=0,noncommercial GVWR<=10000lb and no trade-in/rental/lease;contrary/malformed/additional facts need their provisions;missing amount does not determine zero liability"]
    else
      [s!"5112 grade C purchase {i+1}: Washington STATE vehicle supplements are conditional on stipulated ordinary passenger-car dealer retail,noncommercial GVWR<=10000lb,no trade-in/exemption/rental/lease and WA purchaser. Optional vehicleKind=car,gvwrPounds and waVehiclePassengerCar,waVehicleNoncommercial,waVehicleDealerRetail,waVehicleNoTradeIn,waVehicleNoExemption confirm scope;contrary/malformed facts withhold these components. RCW82.08.020(3) add-on {if g.year == 2026 then "0.5" else "0.3"}%;luxury applies from2026-01-01 with 8% excess over dated deduction{waMotorLuxuryDeduction (TaxKernel.K.«date».str p)}. General retail sales tax and local components remain separately unresolved for this vehicle input;these supplements do not replace them. Fractional-cent aggregate settlement law not newly determined;wholeUSD interface display convention"]

-- usb3 30 Nov: WA RCW 82.87, FL ch. 220/443; usb3b 30 Nov: TN; usbaws1 30 Nov: local (NYC, Yonkers)
/-- Va. Code § 58.1-802 A-B (official text read 3 Dec 2026): on each deed conveying realty sold, "when the consideration or
value of the interest, whichever is greater, exceeds $100", a tax of "50 cents for each $500 or fraction thereof" (net of
liens assumed), paid by the grantor; the clerk returns one-half to the state and one-half to the locality. Charged on the
household's sale (disposals[] of Virginia realty: kind realEstate, home or land, region VA), on the greater of the
proceeds and the stated assessmentValue. The buyer's recordation tax (§ 58.1-801) is the purchase-side charge. -/
def vaGrantorF : Family :=
  { name := "4400 Virginia grantor tax (Va. Code 58.1-802)", covers := [.transactions],
    run := fun _ g _ =>
      if g.year != 2026 then [] else
      (arr (g.raw.getObjValD TaxKernel.K.«disposals».name)).zipIdx.flatMap fun (j, i) =>
        let k := TaxKernel.K.«kind».str j
        if TaxKernel.K.«region».str j != "VA" || !(k == "realEstate" || k == "home" || k == "land") then [] else
        let base := max (pos (TaxKernel.K.«proceeds».int j)) (pos (TaxKernel.K.«assessmentValue».int j))
        if base ≤ 100 then [] else
        [charge .transactions "Virginia grantor tax" base id (fun x => divR .halfUp (((x + 499) / 500) * 50) 100)
          (event := s!"disposal {i+1}") (onDisposal := true) (level := .state)
          (statute := "Va. Code § 58.1-802 A-B: 50 cents per $500 or fraction of the greater of consideration and value above $100, paid by the grantor, one-half to the state and one-half to the locality")] }

/-- Cook County Code §§ 74-102 to 74-106 and 35 ILCS 200/31-10, 31-15 (Cook County Clerk's official transfer-tax table, read
3 Dec 2026: "STATE OF ILLINOIS | SELLER | .50/500.00", "COOK COUNTY | SELLER | .25/500.00"): both are paid by the seller
per $500 of consideration or fraction. Charged on the household's sale (disposals[] of realty with region IL-COOK or
IL-CHICAGO, a Cook County location the state-code engine does not price); a purchase bears neither. Exemptions
(35 ILCS 200/31-45; Code § 74-106) and the Chicago seller CTA portion are not modelled. -/
def cookSellerF : Family :=
  { name := "4400 Illinois and Cook County seller transfer taxes", covers := [.transactions],
    run := fun _ g _ =>
      if g.year != 2026 then [] else
      (arr (g.raw.getObjValD TaxKernel.K.«disposals».name)).zipIdx.flatMap fun (j, i) =>
        let k := TaxKernel.K.«kind».str j
        let r := TaxKernel.K.«region».str j
        if !(r == "IL-COOK" || r == "IL-CHICAGO") || !(k == "realEstate" || k == "home" || k == "land") then [] else
        let base := pos (TaxKernel.K.«proceeds».int j)
        if base == 0 then [] else
        let units := (base + 499) / 500
        [charge .transactions "Illinois real estate transfer tax" base id (fun _ => divR .halfUp (units * 50) 100)
          (event := s!"disposal {i+1}") (onDisposal := true) (level := .state)
          (statute := "35 ILCS 200/31-10, 31-15: 50 cents per $500 or fraction, paid by the seller"),
         charge .transactions "Cook County real estate transfer tax" base id (fun _ => divR .halfUp (units * 25) 100)
          (event := s!"disposal {i+1}") (onDisposal := true) (level := .local)
          (statute := "Cook County Code §§ 74-102, 74-103 (Cook County Clerk table): 25 cents per $500 or fraction, paid by the seller")] }

/-- Cook County property tax on a Chicago home, bills payable in 2026 (tax year 2025), from official county sources read
3 Dec 2026: Cook County Assessor ("residential properties are assessed at 10% of their market value"); Illinois Department
of Revenue final equalization factor for Cook County, tax year 2025: 3.0300; Cook County Clerk, 2025 Tax Rate Report (23 Sep
2026): City of Chicago composite rate 6.853 %; general homestead exemption 10,000 of equalized assessed value
(35 ILCS 200/15-175) when the asset states homestead true. Assets: kind home, region IL-CHICAGO; the assessed value is
`assessed` when given, else 10 % of `value`. Other exemptions (senior, freeze) and other Cook taxing districts are not
modelled. -/
def chicagoPropertyF : Family :=
  { name := "4100 Cook County property tax (City of Chicago, payable 2026)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      if g.year != 2026 then [] else
      (arr (g.raw.getObjValD TaxKernel.K.«assets».name)).zipIdx.flatMap fun (j, i) =>
        if TaxKernel.K.«kind».str j != "home" || TaxKernel.K.«region».str j != "IL-CHICAGO" then [] else
        let av := if TaxKernel.K.«assessed».int j > 0 then TaxKernel.K.«assessed».int j else divR .halfUp (pos (TaxKernel.K.«value».int j)) 10
        if av ≤ 0 then [] else
        let eav := divR .halfUp (av * 30300) 10000
        let taxable := pos (eav - (if TaxKernel.K.«homestead».bool j then 10000 else 0))
        [charge .propertyRecurrent "Cook County property tax (City of Chicago composite)" taxable id
          (fun x => divR .halfUp (x * 6853) 100000)
          (event := s!"asset {i+1}") (level := .local)
          (statute := "Cook County Assessor (10 % assessment level, class 2), IDOR final 2025 equalizer 3.0300, Cook County Clerk 2025 Tax Rate Report: City of Chicago composite 6.853 %; 35 ILCS 200/15-175 general homestead 10,000 EAV")] }

/-- SDCL § 61-5-25.7 (SL 2025, ch. 199, § 2, eff. Jan 1, 2026): 2026 employer contribution rate
schedules A, B and C by reserve ratio in basis points (e.g. -700 = -7.00%, 0 = 0.00%, 225 = 2.25%).
U.S. DOL ETA Significant Provisions of State UI Laws (Effective January 2026) confirms 2026 SD
range 0.00%-8.52% (Schedule C active under SDCL § 61-5-25). -/
def sdUiScheduleBp (sched : String) (rrBp : Int) : Int :=
  let (a, b, c) : Int × Int × Int :=
    if rrBp < -700 then (939, 924, 852)
    else if rrBp < -650 then (889, 874, 802)
    else if rrBp < -600 then (839, 824, 752)
    else if rrBp < -550 then (789, 774, 702)
    else if rrBp < -500 then (739, 724, 652)
    else if rrBp < -450 then (689, 674, 602)
    else if rrBp < -400 then (639, 624, 552)
    else if rrBp < -350 then (589, 574, 502)
    else if rrBp < -300 then (539, 524, 452)
    else if rrBp < -250 then (489, 474, 402)
    else if rrBp < -200 then (439, 424, 352)
    else if rrBp < -150 then (389, 374, 302)
    else if rrBp < -100 then (339, 324, 252)
    else if rrBp < -75 then (289, 274, 202)
    else if rrBp < -50 then (239, 224, 152)
    else if rrBp < -25 then (189, 174, 102)
    else if rrBp < 0 then (139, 124, 52)
    else if rrBp < 50 then (89, 74, 2)
    else if rrBp < 75 then (64, 49, 0)
    else if rrBp < 100 then (49, 34, 0)
    else if rrBp < 125 then (29, 14, 0)
    else if rrBp < 150 then (19, 4, 0)
    else if rrBp < 175 then (9, 0, 0)
    else (0, 0, 0)
  if sched == "A" then a else if sched == "B" then b else c

/-- SDCL § 61-5-29: Investment in South Dakota's Future fee (0.55% for new employers;
experience-rated scale 0.53% down to 0.00% by reserve ratio). -/
def sdUiInvestmentBp (expRated : Bool) (rrBp : Int) : Int :=
  if !expRated then 55
  else if rrBp < 100 then 53
  else if rrBp < 120 then 50
  else if rrBp < 130 then 40
  else if rrBp < 140 then 30
  else if rrBp < 150 then 20
  else if rrBp < 160 then 10
  else 0

/-- SDCL §§ 61-1-46 ($15,000 wage base), 61-5-24 (new employer 1.20%/1.00% non-construction,
6.00%/3.00% construction), 61-5-25, 61-5-25.7 (2026 experience-rated Schedules A-C, Schedule C
active per USDOL Jan 2026), 61-5-28.1 (SL 2025, ch. 199, § 3: 0.08% administrative fee for
experience-rated employers with reserve ratio < 2.25%), 61-5-29 (investment fee). -/
def sdEmployerUiCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := hr g
  let src := if TaxKernel.K.«sdEmployerUi».has h || TaxKernel.K.«employerWages».has h || TaxKernel.K.«usState».str h == "SD" then h else g.raw
  let triggered := (TaxKernel.K.«usState».str src == "SD" && TaxKernel.K.«employerWages».has src) || TaxKernel.K.«sdEmployerUi».has src
  if !triggered then [] else
  let o := if TaxKernel.K.«sdEmployerUi».has src then src.getObjValD TaxKernel.K.«sdEmployerUi».name else src
  let wageBase : Int := 15000
  let taxable : Int :=
    if TaxKernel.K.«wages».has o then
      (arr (o.getObjValD TaxKernel.K.«wages».name)).foldl (fun s w =>
        let v := match w with | .num n => numToInt n | _ => 0
        s + min (pos v) wageBase) 0
    else
      let emps := max 1 (TaxKernel.K.«employees».int o 1)
      min (pos (TaxKernel.K.«employerWages».int o)) (emps * wageBase)
  let expRated := TaxKernel.K.«experienceRating».bool o false
  let rrBp := TaxKernel.K.«reserveRatioBp».int o 0
  let schedRaw := (TaxKernel.K.«uiSchedule».str o).toUpper
  let sched := if schedRaw == "A" || schedRaw == "B" || schedRaw == "C" then schedRaw else "C"
  let yr := max 1 (TaxKernel.K.«employerYear».int o 1)
  let posBal := TaxKernel.K.«positiveBalance».bool o true
  let cons := TaxKernel.K.«construction».bool o false
  let raBp :=
    if expRated then
      if TaxKernel.K.«experienceRateBp».has o then pos (TaxKernel.K.«experienceRateBp».int o)
      else sdUiScheduleBp sched rrBp
    else if cons then
      (if yr >= 2 && posBal then 300 else 600)
    else
      (if yr >= 2 && posBal then 100 else 120)
  let invBp := sdUiInvestmentBp expRated rrBp
  let admBp := if expRated && rrBp < 225 then 8 else 0
  let totalBp := raBp + invBp + admBp
  let due := divR .halfUp (taxable * totalBp) BP
  [flatCharge .sscEmployer "South Dakota reemployment assistance tax and fees" due
    (level := .state) (base := taxable) (bearer := .employer)
    (statute := s!"SDCL §§ 61-1-46 ($15,000 wage base), 61-5-24, 61-5-25, 61-5-25.7 (Schedule {sched}), 61-5-28.1 (admin fee {admBp} bp), 61-5-29 (investment fee {invBp} bp); 2026 total rate {totalBp} bp (RA {raBp} bp + investment {invBp} bp + admin {admBp} bp)")]

def sdUiF : Family :=
  { name := "2106 South Dakota reemployment assistance tax and fees (2026)",
    covers := [.sscEmployer], run := fun _ g _ => sdEmployerUiCharges g }

/-- Tex. Lab. Code § 204.121(a): "an employment and training investment assessment is imposed on or
  after January 1, 2006, on each employer paying contributions under this subtitle as a separate
  assessment of one-tenth of one percent of wages paid by the employer" on taxable wages up to
  $9,000 per employee (§ 201.082(1); USDOL Significant Provisions Jan/Jul 2026). § 204.123 governs
  holding-fund transfers and does not suspend the 0.1 % assessment. Guarded to 2026 and explicit
  `etia: true` so unstated TX payroll rows are unchanged. -/
def txEtiaCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := hr g
  let src := if TaxKernel.K.«etia».bool h || TaxKernel.K.«usState».str h == "TX" then h else g.raw
  if TaxKernel.K.«usState».str src != "TX" || !TaxKernel.K.«etia».bool src then [] else
  let wageBase : Int := 9000
  let taxable : Int :=
    if TaxKernel.K.«employerWagesPerEmployee».has src then
      let emps := max 1 (TaxKernel.K.«employees».int src 1)
      min (pos (TaxKernel.K.«employerWagesPerEmployee».int src)) wageBase * emps
    else
      g.household.adults.foldl (fun acc a => acc + min (pos a.wages) wageBase) 0
  let due := divR .halfUp taxable 1000
  [flatCharge .payroll "Texas Employment and Training Investment Assessment (ETIA)" due
    (level := .state) (base := taxable) (bearer := .employer)
    (statute := "Tex. Lab. Code § 204.121(a) (0.1 % assessment on taxable wages up to $9,000 per employee under § 201.082(1); § 204.123 governs holding-fund allocation)")]

def txEtiaF : Family :=
  { name := "3000 Texas Employment and Training Investment Assessment (2026)",
    covers := [.payroll], run := fun _ g _ => txEtiaCharges g }


/-- Parse a decimal percentage (or dollars-per-$100) JSON number into parts per 10^8.
E.g., 1.12 -> 1_120_000 (1.12% = $1.12 per $100), 49 -> 49_000_000 (49%). -/
def vaPctE8? (j : Json) (k : String) : Option Int :=
  match j.getObjVal? k with
  | .ok (.num n) =>
    let d : Int := (10 : Int) ^ n.exponent
    some ((2 * n.mantissa * 1000000 + d) / (2 * d))
  | _ => none

/-- Fairfax County business tangible personal property depreciation percentage of original cost
by year of ownership (Fairfax County Dept. of Tax Administration, Understanding Tangible Property &
Vehicles, https://www.fairfaxcounty.gov/taxes/business/understanding-tangible-property-vehicles):
- Furniture & Fixtures (and general BPP): Yr1 80%, Yr2 70%, Yr3 60%, Yr4 50%, Yr5 40%, Yr6 30%, Yr7+ 20%.
- Computer / Data Center Equipment (Va. Code Ann. § 58.1-3503(A)(17)): Yr1 50%, Yr2 35%, Yr3 20%, Yr4 10%, Yr5+ 2%.
- Machinery & Tools: Yr1 50%, Yr2 40%, Yr3 30%, Yr4 20%, Yr5+ 10%. -/
def vaFairfaxBppDeprPct (kind : String) (yr : Int) : Int :=
  if kind == "computerEquipment" || kind == "dataCenterEquipment" then
    if yr <= 1 then 50 else if yr == 2 then 35 else if yr == 3 then 20 else if yr == 4 then 10 else 2
  else if kind == "machineryAndTools" then
    if yr <= 1 then 50 else if yr == 2 then 40 else if yr == 3 then 30 else if yr == 4 then 20 else 10
  else
    if yr <= 1 then 80 else if yr == 2 then 70 else if yr == 3 then 60 else if yr == 4 then 50
    else if yr == 5 then 40 else if yr == 6 then 30 else 20

/-- Virginia 2026 local property taxes (real estate & leaseholds on exempt land, business tangible
personal property, and PPTRA qualifying/non-qualifying vehicles):
- Va. Code Ann. § 58.1-3200 (real estate segregated to local taxation; includes leasehold interests
  where land/improvements are exempt to owner) & § 58.1-3201 (100% FMV); Fairfax County TY2026
  (FY2027 Adopted Budget) base real estate rate $1.12 per $100 (https://www.fairfaxcounty.gov/taxes/real-estate/tax-rates).
- Va. Code Ann. §§ 58.1-3500, 58.1-3503(A)(17)-(18) (tangible personal property segregated to local
  taxation; data-center computer equipment and business TPP valued by percentage of original cost);
  Fairfax County TY2026 Business Personal Property (except M&T) and Computer Equipment rate $4.57 per $100
  (https://www.fairfaxcounty.gov/taxes/business/understanding-tangible-property-vehicles).
- Va. Code Ann. §§ 58.1-3523, 58.1-3524(C)(1)-(3) (Personal Property Tax Relief Act: reduced rate
  applies solely to first $20,000 of value of qualifying non-business vehicles; 100% relief on first
  $20,000 for qualifying active-duty military leased vehicles; full rate above $20,000 and for business
  vehicles); Fairfax County TY2026 (FY2027) vehicle rate $4.57 per $100, PPTRA relief 49.0%
  (https://www.fairfaxcounty.gov/taxes/vehicles/tax-rate).
Conditions: year 2026 only; non-Fairfax localities require explicit localRatePer100/localRatePct
(and reliefPct for vehicles). Skips top-level assets already handled by PropertyEngine26 (VA realty
with localRatePct) and fairfaxVehicleCandidate (preserves ownus Fairfax vehicle boundary). -/
def vaProperty26Charges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let ownerJson := if g.entity == .company then co g else hr g
  let st := TaxKernel.K.«usState».str ownerJson
  let rootCounty := TaxKernel.K.«county».str ownerJson
  let rootAssets := (arr (g.raw.getObjValD TaxKernel.K.«assets».name)).zipIdx.map (fun (j, i) => (j, i, true))
  let subAssets := (arr (ownerJson.getObjValD TaxKernel.K.«assets».name)).zipIdx.map (fun (j, i) => (j, i, false))
  (rootAssets ++ subAssets).flatMap fun (j, i, fromRoot) =>
    let r := TaxKernel.K.«region».str j
    let ps := TaxKernel.K.«propertyState».str j
    let inVA := ps == "VA" || r == "VA" || r.startsWith "VA-" || (ps == "" && r == "" && st == "VA")
    if !inVA then [] else
    let k := TaxKernel.K.«kind».str j
    let cty := let c := TaxKernel.K.«county».str j; if c != "" then c else rootCounty
    let isFairfax := r == "VA-Fairfax-County" || cty == "Fairfax" || cty == "Fairfax County"
    let rateE8? :=
      match vaPctE8? j "localRatePer100" with
      | some x => some x
      | none => vaPctE8? j "localRatePct"
    -- 1. Real estate and leaseholds on exempt land (Va. Code Ann. § 58.1-3200)
    if k == "realEstate" || k == "home" || k == "land" || k == "leasehold" then
      let handledByPropEngine :=
        fromRoot && (k == "realEstate" || k == "home" || k == "land")
          && (r == "VA" || (r == "" && st == "VA"))
          && !TaxKernel.K.«propertyState».has j && TaxKernel.K.«localRatePct».has j
      let exemptLeaseholdOk := k != "leasehold" || !TaxKernel.K.«exemptOwner».has j || TaxKernel.K.«exemptOwner».bool j
      if handledByPropEngine || !exemptLeaseholdOk then [] else
      let av := if TaxKernel.K.«assessed».int j > 0 then TaxKernel.K.«assessed».int j else pos (TaxKernel.K.«value».int j)
      let rateOpt := match rateE8? with | some x => some x | none => if isFairfax then some 1120000 else none
      match rateOpt with
      | none => []
      | some rateE8 =>
        if av <= 0 || rateE8 <= 0 then [] else
        let lbl := if k == "leasehold" then "Virginia local leasehold real property tax"
                   else "Virginia local real property tax"
        [charge .propertyRecurrent lbl av id
          (fun b => divR .halfUp (b * rateE8) 100000000)
          (event := s!"asset {i+1}") (level := .local)
          (statute := "Va. Code Ann. § 58.1-3200 (real estate and leaseholds on exempt land segregated to local taxation); § 58.1-3201 (100% FMV); Fairfax County TY2026 base rate $1.12/$100 when county=Fairfax")]
    -- 2. Business & data-center tangible personal property (Va. Code Ann. §§ 58.1-3500, 58.1-3503)
    else if k == "businessPersonalProperty" || k == "tangiblePersonalProperty"
         || k == "computerEquipment" || k == "dataCenterEquipment"
         || k == "furnitureAndFixtures" || k == "machineryAndTools" then
      let av :=
        if TaxKernel.K.«assessed».int j > 0 then TaxKernel.K.«assessed».int j
        else if TaxKernel.K.«originalCost».int j > 0 then
          let yr := if TaxKernel.K.«yearOfOwnership».has j then TaxKernel.K.«yearOfOwnership».int j else 1
          divR .halfUp (TaxKernel.K.«originalCost».int j * vaFairfaxBppDeprPct k yr) 100
        else pos (TaxKernel.K.«value».int j)
      let rateOpt :=
        match rateE8? with
        | some x => some x
        | none => if isFairfax && k != "machineryAndTools" then some 4570000 else none
      match rateOpt with
      | none => []
      | some rateE8 =>
        if av <= 0 || rateE8 <= 0 then [] else
        [charge .propertyRecurrent "Virginia local business tangible personal property tax" av id
          (fun b => divR .halfUp (b * rateE8) 100000000)
          (event := s!"asset {i+1}") (level := .local)
          (statute := "Va. Code Ann. §§ 58.1-3500, 58.1-3503(A)(17)-(18) (local tangible personal property; data-center computer equipment and business TPP depreciation); Fairfax County TY2026 rate $4.57/$100 when county=Fairfax")]
    -- 3. Local vehicle personal property tax with PPTRA relief (Va. Code Ann. §§ 58.1-3523, 58.1-3524(C)(1)-(3))
    else if k == "vehicle" then
      if fromRoot && fairfaxVehicleCandidate j then [] else
      let av := if TaxKernel.K.«assessed».int j > 0 then TaxKernel.K.«assessed».int j else pos (TaxKernel.K.«value».int j)
      let rateOpt := match rateE8? with | some x => some x | none => if isFairfax then some 4570000 else none
      match rateOpt with
      | none => []
      | some rateE8 =>
        if av <= 0 || rateE8 <= 0 then [] else
        let business := TaxKernel.K.«businessUse».bool j
        let milLeased := TaxKernel.K.«militaryLeased».bool j
        let reliefE8 : Int :=
          if business then 0
          else if milLeased then 100000000
          else match vaPctE8? j "reliefPct" with
               | some rp => min 100000000 (pos rp)
               | none => if isFairfax then 49000000 else 0
        let qual := min 20000 av
        [charge .propertyRecurrent "Virginia local vehicle personal property tax (PPTRA)" av id
          (fun b =>
            let q := min 20000 (pos b)
            divR .halfUp (rateE8 * (pos b * 100000000 - q * reliefE8)) (100000000 * 100000000))
          (event := s!"asset {i+1}") (level := .local)
          (statute := s!"Va. Code Ann. §§ 58.1-3523, 58.1-3524(C)(1)-(3) (PPTRA relief solely on first $20,000 of qualifying non-business vehicle; 100% on first $20,000 for active-duty military leased); qual={qual}, reliefE8={reliefE8}")]
    else []

def vaProperty26F : Family :=
  { name := "4100 Virginia local property taxes (real estate, business TPP, PPTRA vehicles, 2026)",
    covers := [.propertyRecurrent],
    run := fun _ g _ => vaProperty26Charges g }

/-
MA municipal property tax (M.G.L. c. 59 & c. 44B; Boston & Worcester FY 2026):
- Local-option residential exemption (M.G.L. c. 59, § 5C): up to 35% of average residential value, 10% taxable floor;
  Boston FY 2026 verified saving $4,353.74 (https://www.boston.gov/departments/assessing/community-preservation-act
  and .../residential-exemption: "Less FY 2026 residential exemption ($4,353.74)").
- Personal exemptions (M.G.L. c. 59, § 5, cls. 17D, 18, 22, 37A, 41C; verified Boston Assessing pages):
  * Clause 41C (elderly age 65+, owner-occupied domicile, gross income <= $26,687 single / $40,031 married,
    non-home whole estate <= $41,080 single / $56,485 married): $1,000 base relief.
  * Clause 37A (blind, owner-occupied domicile): $500 base relief.
  * Clause 22 (veterans, owner-occupied domicile): $423 Boston FY 2027 COLA ($400 statutory base elsewhere).
  * Clause 17D (surviving spouse, minor child of deceased parent, or elderly 70+, whole estate <= $41,080):
    $431 Boston FY 2027 COLA ($175 statutory base elsewhere).
  * Clause 18 (hardship): discretionary full or partial abatement via `hardshipExempt` / `hardshipAbatement`.
  Multiple personal exemptions: highest single qualifying exemption applies; stacks with residential exemption.
- Business tangible personal property & unregistered vehicles (M.G.L. c. 59, §§ 2, 18; verified Worcester Assessing):
  taxed at the municipality's CIP rate ($29.06/$1,000 Worcester FY 2026; $26.96/$1,000 Boston FY 2026).
- Community Preservation Act surcharge (M.G.L. c. 44B, § 3): up to 3% of revised net real estate tax;
  Boston 1% after $100,000 value deduction and residential/personal exemptions; Worcester 1.5%.
Guarded strictly to tax year 2026 and explicit `usState == "MA"` inputs supplying `propertyValue`,
`businessPersonalProperty`, or `unregisteredVehicleValue`; unstated inputs are untouched. -/
def maMunicipalityParams (muni : String) : Int × Int × Bool × Int × Int :=
  match muni.toLower with
  | "boston" => (1240, 2696, true, 435374, 100)
  | "worcester" => (1328, 2906, false, 0, 150)
  | _ => (0, 0, false, 0, 0)

def maOwnerAge (src : Json) : Int :=
  if TaxKernel.K.«age».has src then TaxKernel.K.«age».int src
  else if TaxKernel.K.«ownerAge».has src then TaxKernel.K.«ownerAge».int src
  else match arr (src.getObjValD TaxKernel.K.«adults».name) with
    | a :: _ => TaxKernel.K.«age».int a
    | [] => 0

def maHouseholdGrossIncome (src : Json) : Int :=
  if TaxKernel.K.«grossIncome».has src then pos (TaxKernel.K.«grossIncome».int src)
  else
    let adInc := (arr (src.getObjValD TaxKernel.K.«adults».name)).foldl (fun acc a =>
      acc + pos (TaxKernel.K.«wages».int a) + pos (TaxKernel.K.«selfEmployment».int a)
          + pos (TaxKernel.K.«pension».int a) + pos (TaxKernel.K.«socialSecurity».int a)) 0
    adInc + pos (TaxKernel.K.«interest».int src) + pos (TaxKernel.K.«dividends».int src)
      + pos (TaxKernel.K.«capitalGains».int src) + pos (TaxKernel.K.«rentalIncome».int src)

def maRealEstateCalc (muni : String) (propVal : Int) (isCip ownerOcc married blind vet survSpouse minorChild hardshipEx : Bool)
    (age grossInc estate hardshipAbat resExVal avgResVal resExPctBp resRateOv cipRateOv : Int)
    (cpaAdopted cpaExempt : Bool) (cpaRateBpOv cpaDeductOv : Int) : Int × Int :=
  let (dRes, dCip, dHasResEx, dResExCents, dCpaBp) := maMunicipalityParams muni
  let resRate := if resRateOv > 0 then resRateOv else dRes
  let cipRate := if cipRateOv > 0 then cipRateOv else dCip
  let rateCents := if isCip then cipRate else resRate
  if propVal <= 0 || rateCents <= 0 then (0, 0) else
  let grossCents := divR .halfUp (propVal * rateCents) 1000
  let floor10Cents := divR .halfUp (propVal * rateCents) 10000
  let resExCents :=
    if isCip || !ownerOcc then 0
    else if resExVal > 0 then divR .halfUp (resExVal * rateCents) 1000
    else if avgResVal > 0 && resExPctBp > 0 then
      let exVal := divR .halfUp (avgResVal * min 3500 resExPctBp) 10000
      divR .halfUp (exVal * rateCents) 1000
    else if dHasResEx then dResExCents
    else 0
  let afterResCents :=
    if resExCents > 0 then max (min grossCents floor10Cents) (grossCents - resExCents)
    else grossCents
  let isBoston := muni.toLower == "boston"
  let ex41c :=
    if !isCip && ownerOcc && age >= 65
       && grossInc <= (if married then 40031 else 26687)
       && estate <= (if married then 56485 else 41080)
    then 100000 else 0
  let ex37a := if !isCip && ownerOcc && blind then 50000 else 0
  let ex22 := if !isCip && ownerOcc && vet then (if isBoston then 42300 else 40000) else 0
  let ex17d :=
    if !isCip && ownerOcc && (survSpouse || minorChild || age >= 70) && estate <= 41080
    then (if isBoston then 43100 else 17500) else 0
  let bestPers := max (max ex41c ex37a) (max ex22 ex17d)
  let persCents :=
    if hardshipEx then afterResCents
    else if hardshipAbat > 0 then max bestPers (hardshipAbat * 100)
    else bestPers
  let netRealCents := pos (afterResCents - persCents)
  let realUsd := divR .halfUp netRealCents 100
  let cpaBp := if cpaRateBpOv > 0 then min 300 cpaRateBpOv else dCpaBp
  let cpaUsd :=
    if !cpaAdopted || cpaExempt || cpaBp <= 0 then 0
    else
      let deductVal :=
        if cpaDeductOv >= 0 then cpaDeductOv
        else if isBoston || !isCip then 100000 else 0
      let cpaVal := pos (propVal - deductVal)
      let cpaGross := divR .halfUp (cpaVal * rateCents) 1000
      let cpaAfterRes := if resExCents > 0 then pos (cpaGross - resExCents) else cpaGross
      let cpaRevisedNet := pos (cpaAfterRes - persCents)
      let cpaCents := divR .halfUp (cpaRevisedNet * cpaBp) 10000
      divR .halfUp cpaCents 100
  (realUsd, cpaUsd)

def maPropertyCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let src := if g.entity == .company then co g else hr g
  if TaxKernel.K.«usState».str src != "MA" then [] else
  let propVal := pos (TaxKernel.K.«propertyValue».int src)
  let ppVal := pos (TaxKernel.K.«businessPersonalProperty».int src) + pos (TaxKernel.K.«unregisteredVehicleValue».int src)
  if propVal == 0 && ppVal == 0 then [] else
  let muni := TaxKernel.K.«municipality».str src
  let muniLabel := if muni.isEmpty then "Massachusetts" else muni
  let pc := (TaxKernel.K.«propertyClass».str src).toLower
  let isCip := pc == "commercial" || pc == "industrial" || pc == "cip" || pc == "personal" || pc == "personal_property"
  let resRateOv := pos (TaxKernel.K.«resRateCentsPer1000».int src (TaxKernel.K.«taxRateCentsPer1000».int src 0))
  let cipRateOv := pos (TaxKernel.K.«cipRateCentsPer1000».int src (TaxKernel.K.«taxRateCentsPer1000».int src 0))
  let cpaDeductOv := if TaxKernel.K.«cpaDeductValue».has src then pos (TaxKernel.K.«cpaDeductValue».int src) else -1
  let (realUsd, cpaUsd) :=
    if propVal > 0 then
      maRealEstateCalc muni propVal isCip (TaxKernel.K.«ownerOccupied».bool src) (TaxKernel.K.«married».bool src)
        (TaxKernel.K.«blind».bool src) (TaxKernel.K.«veteran».bool src) (TaxKernel.K.«survivingSpouse».bool src)
        (TaxKernel.K.«minorChildDeceasedParent».bool src) (TaxKernel.K.«hardshipExempt».bool src)
        (maOwnerAge src) (maHouseholdGrossIncome src)
        (pos (TaxKernel.K.«wholeEstate».int src (TaxKernel.K.«nonHomeEstate».int src 0)))
        (pos (TaxKernel.K.«hardshipAbatement».int src))
        (pos (TaxKernel.K.«resExemptionValue».int src)) (pos (TaxKernel.K.«avgResValue».int src))
        (pos (TaxKernel.K.«resExemptionPctBp».int src)) resRateOv cipRateOv
        (TaxKernel.K.«cpaAdopted».bool src) (TaxKernel.K.«cpaExempt».bool src)
        (pos (TaxKernel.K.«cpaRateBp».int src)) cpaDeductOv
    else (0, 0)
  let realCh :=
    if propVal > 0 && realUsd > 0 then
      [charge .propertyRecurrent s!"Massachusetts local property tax ({muniLabel})" propVal id (fun _ => realUsd)
        (event := "property") (level := .local)
        (statute := "M.G.L. c. 40, § 56; c. 59, §§ 2A, 5 (cls. 17D, 18, 22, 37A, 41C), 5C (FY 2026 municipal split rates, residential exemption, personal exemptions)")]
    else []
  let cpaCh :=
    if propVal > 0 && TaxKernel.K.«cpaAdopted».bool src && cpaUsd > 0 then
      [charge .propertyRecurrent s!"Massachusetts Community Preservation Act surcharge ({muniLabel})" propVal id (fun _ => cpaUsd)
        (event := "property") (level := .local)
        (statute := "M.G.L. c. 44B, § 3: local-option Community Preservation Act surcharge up to 3% of revised net real estate tax (Boston 1% after $100,000 deduction; Worcester 1.5%)")]
    else []
  let (_, dCip, _, _, _) := maMunicipalityParams muni
  let ppRate := if cipRateOv > 0 then cipRateOv else dCip
  let ppCh :=
    if ppVal > 0 && ppRate > 0 then
      let ppUsd := divR .halfUp (divR .halfUp (ppVal * ppRate) 1000) 100
      [charge .propertyRecurrent s!"Massachusetts local personal property tax ({muniLabel})" ppVal id (fun _ => ppUsd)
        (event := "personal property") (level := .local)
        (statute := "M.G.L. c. 59, §§ 2, 18: local tax on non-exempt business tangible personal property and unregistered motor vehicles at municipal CIP rate (Worcester FY 2026 $29.06/$1,000; Boston FY 2026 $26.96/$1,000)")]
    else []
  realCh ++ cpaCh ++ ppCh

def maPropertyF : Family :=
  { name := "4100 Massachusetts municipal property tax, personal property tax and CPA surcharge (2026)",
    covers := [.propertyRecurrent],
    run := fun _ g _ => maPropertyCharges g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (maRealEstateCalc "Boston" 1000000 true false false false false false false false 45 0 0 0 0 0 0 0 0 false false 0 (-1)).1 == 26960
#guard (maRealEstateCalc "Boston" 700000 false true false false false false false false 45 0 0 0 0 0 0 0 0 false false 0 (-1)).1 == 4326
#guard (maRealEstateCalc "Boston" 300000 false true false false false false false false 45 0 0 0 0 0 0 0 0 false false 0 (-1)).1 == 372
#guard (maRealEstateCalc "Boston" 600000 false true false false false false false false 72 0 0 0 0 0 0 0 0 false false 0 (-1)).1 == 2086
#guard (maRealEstateCalc "Boston" 800000 false false false false false false false false 45 0 0 0 0 0 0 0 0 true false 0 (-1)) == (9920, 87)
#guard (maRealEstateCalc "Boston" 600000 false true false false false false false false 72 0 0 0 0 0 0 0 0 true false 0 (-1)) == (2086, 8)
#guard (maRealEstateCalc "Boston" 600000 true false false false false false false false 45 0 0 0 0 0 0 0 0 true false 0 (-1)) == (16176, 135)


/-
VT homestead education property tax & Property Tax Credit (32 V.S.A. § 5402; 32 V.S.A. Ch. 154, §§ 6061, 6066, 6067):
Verified from official Vermont Department of Taxes publications (fetched 2026-12-04):
- FS-1038.pdf (Rev. Nov. 2025, https://tax.vermont.gov/sites/tax/files/documents/FS-1038.pdf):
  "The maximum credit is $5,600 for the education property tax portion and $2,400 for the municipal property tax portion."
  "Your Household Income did not exceed $115,400 in 2025." (2026 Property Tax Credit claim on Form HS-122 / HI-144).
- HS-122 2026 PTC Calculator.xls (https://tax.vermont.gov/sites/tax/files/documents/HS-122%202026%20PTC%20Calculator.xls,
  Last Saved 2026-05-29): exact worksheet formulas for Lines 1-13 and 262-town School Codes table
  (Burlington HIP 2.44% / Tax400k $4,992 / Tax225k $2,808 / HEV $187; Montpelier 2.27% / $4,661 / $2,622 / $175;
   Rutland City 2.00% / $4,107 / $2,310 / $154; Brattleboro 2.60% / $5,337 / $3,002 / $200; Stowe 2.36% / $4,835 / $2,720 / $181).
- FY27 Education Property Tax Rates FAQs (https://tax.vermont.gov/property/education-property-tax-rates/faqs):
  "The statewide nonhomestead tax rate is $1.643 per $100 of property value."
  "The homestead property yield is $9,401 which applies to a base rate of $1.00 per $100 of property value."
  "The income yield is $12,960 which goes with a base income rate of 2%."
Conditions modelled: homestead status, HS-122 filing (default true), full-year domicile (default true),
not claimed as dependent (default false), leased <= 182 days (default 0), household income <= $115,400,
housesite value cap ($400,000 if HI < $90,000; $225,000 if $90,000 <= HI <= $115,400), ownership interest,
$15,000 housesite exclusion & additional education credit tiers (0.5% / 1.5% / 2.0%) and municipal credit
(1.5% / 3.0%, max $2,400) for HI <= $47,000, education credit cap $5,600.
Guarded strictly to tax year 2026 and explicit `usState == "VT"` inputs supplying `propertyValue`, `educationTax`,
or `municipalTax` (and without `vtHomesteadEduTax2026`). -/
def vtTownPtcParams (town : String) : Int × Int × Int × Int × Int :=
  match town.toLower with
  | "burlington" => (1248, 244, 187, 2808, 4992)
  | "montpelier" => (1165, 227, 175, 2622, 4661)
  | "rutland city" => (1027, 200, 154, 2310, 4107)
  | "brattleboro" => (1334, 260, 200, 3002, 5337)
  | "stowe" => (1209, 236, 181, 2720, 4835)
  | _ => (1000, 200, 0, 0, 0)

def vtProperty26Calc (town : String) (propVal : Int) (homestead eligible : Bool) (hi : Int)
    (edTaxOv muniTaxOv edRatePer100kOv hipBpOv muniRateBpOv nonHomesteadRatePer100kOv : Int)
    (ownBp lotRent contigEd contigMuni : Int) : Int × Int × Int × Int :=
  let (tEdPer100k, tHipBp, tHev, tTax225k, tTax400k) := vtTownPtcParams town
  let edRatePer100k := if edRatePer100kOv > 0 then edRatePer100kOv else tEdPer100k
  let hipBp := if hipBpOv > 0 then hipBpOv else tHipBp
  let nonHomeRate := if nonHomesteadRatePer100kOv > 0 then nonHomesteadRatePer100kOv else 1643
  let grossEd :=
    if edTaxOv > 0 then edTaxOv
    else if propVal <= 0 then 0
    else if homestead then divR .halfUp (propVal * edRatePer100k) 100000
    else divR .halfUp (propVal * nonHomeRate) 100000
  let grossMuni :=
    if muniTaxOv > 0 then muniTaxOv
    else if propVal > 0 && muniRateBpOv > 0 then divR .halfUp (propVal * muniRateBpOv) 10000
    else 0
  if !homestead || !eligible || hi > 115400 then
    (grossEd, 0, grossMuni, 0)
  else
    let own := if ownBp > 0 then min 10000 ownBp else 10000
    let rawEd := grossEd + pos contigEd
    let capVal := if hi < 90000 then 400000 else 225000
    let useTownTable := tTax400k > 0 && edRatePer100kOv == 0 && edTaxOv == 0
    let capTax :=
      if useTownTable then (if hi < 90000 then tTax400k else tTax225k)
      else if propVal > capVal then divR .halfUp (rawEd * capVal) propVal
      else rawEd
    let g31 := min capTax rawEd
    let g32Cents := divR .halfUp (g31 * own) 10000 * 100
    let g33Cents := if hi <= 0 then 0 else divR .halfUp (hi * hipBp) 100
    let g34Cents := if g33Cents > g32Cents then 0 else min (g32Cents - g33Cents) 560000
    let edCreditCents :=
      if hi > 47000 then g34Cents
      else
        let hevCents :=
          if useTownTable then tHev * 100
          else if propVal > 0 then divR .halfUp (min 15000 propVal * rawEd * 100) propVal
          else divR .halfUp (15000 * edRatePer100k) 1000
        let g37Cents := divR .halfUp (hevCents * own) 10000
        let g38Cents := pos (g32Cents - g37Cents)
        let g39Cents := min (g32Cents - min g33Cents g38Cents) 560000
        let g40Cents := g32Cents - g39Cents
        let g41Cents :=
          if hi <= 0 then 0
          else if hi >= 25000 then hi * 2
          else if hi >= 10000 then divR .halfUp (hi * 15) 10
          else divR .halfUp (hi * 5) 10
        let g42Cents := min (560000 - g39Cents) (pos (g40Cents - g41Cents))
        min 560000 (max g34Cents g39Cents + g42Cents)
    let muniCreditCents :=
      if hi > 47000 then 0
      else
        let rawMuni := grossMuni + pos contigMuni
        let g43Cents := divR .halfUp (rawMuni * 100 * own) 10000 + pos lotRent * 100
        let g44Cents :=
          if hi <= 0 then 0
          else if hi >= 10000 then hi * 3
          else divR .halfUp (hi * 15) 10
        min 240000 (pos (g43Cents - g44Cents))
    let edCredit := divR .halfUp edCreditCents 100
    let muniCredit := divR .halfUp muniCreditCents 100
    (pos (grossEd - edCredit), edCredit, pos (grossMuni - muniCredit), muniCredit)

def vtProperty26Charges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  if TaxKernel.K.«vtHomesteadEduTax2026».has g.raw then [] else
  let src := if g.entity == .company then co g else hr g
  if TaxKernel.K.«usState».str src != "VT" then [] else
  let propVal := pos (TaxKernel.K.«propertyValue».int src (TaxKernel.K.«housesiteValue».int src 0))
  let edTaxOv := pos (TaxKernel.K.«educationTax».int src)
  let muniTaxOv := pos (TaxKernel.K.«municipalTax».int src)
  if propVal == 0 && edTaxOv == 0 && muniTaxOv == 0 then [] else
  let homestead := TaxKernel.K.«homestead».bool src
  let town :=
    let t := TaxKernel.K.«town».str src
    if t.isEmpty then TaxKernel.K.«municipality».str src else t
  let hs122Filed := if TaxKernel.K.«hs122Filed».has src then TaxKernel.K.«hs122Filed».bool src else true
  let domiciled := if TaxKernel.K.«domiciledFullYear».has src then TaxKernel.K.«domiciledFullYear».bool src else true
  let dependent := TaxKernel.K.«claimedAsDependent».bool src
  let leasedDays := pos (TaxKernel.K.«leasedDays».int src)
  let eligible := homestead && hs122Filed && domiciled && !dependent && leasedDays <= 182
  let hi :=
    if TaxKernel.K.«householdIncome».has src then TaxKernel.K.«householdIncome».int src
    else maHouseholdGrossIncome src
  let edRateOv :=
    if TaxKernel.K.«educationRatePer100k».has src then pos (TaxKernel.K.«educationRatePer100k».int src)
    else if TaxKernel.K.«educationRateBp».has src then pos (TaxKernel.K.«educationRateBp».int src) * 10
    else 0
  let hipBpOv := pos (TaxKernel.K.«hipBp».int src)
  let muniRateBpOv := pos (TaxKernel.K.«municipalRateBp».int src)
  let nonHomeRateOv := pos (TaxKernel.K.«nonhomesteadRatePer100k».int src)
  let ownBp := if TaxKernel.K.«ownershipPctBp».has src then pos (TaxKernel.K.«ownershipPctBp».int src) else 10000
  let lotRent := pos (TaxKernel.K.«lotRent».int src)
  let contigEd := pos (TaxKernel.K.«contiguousEdTax».int src)
  let contigMuni := pos (TaxKernel.K.«contiguousMuniTax».int src)
  let (netEd, edCred, netMuni, muniCred) :=
    vtProperty26Calc town propVal homestead eligible hi edTaxOv muniTaxOv edRateOv hipBpOv muniRateBpOv nonHomeRateOv ownBp lotRent contigEd contigMuni
  let edLabel :=
    if homestead then "Vermont homestead education property tax (net of Property Tax Credit)"
    else "Vermont nonhomestead education property tax"
  let edCh :=
    if propVal > 0 || edTaxOv > 0 then
      [charge .propertyRecurrent edLabel propVal id (fun _ => netEd)
        (event := "property") (level := .state)
        (statute := s!"32 V.S.A. § 5402; 32 V.S.A. Ch. 154 (§§ 6061, 6066, 6067) (2026 HS-122/HI-144 Property Tax Credit up to $5,600 education for HI <= $115,400); edCredit={edCred}")]
    else []
  let muniCh :=
    if muniTaxOv > 0 || muniRateBpOv > 0 then
      [charge .propertyRecurrent "Vermont municipal property tax (net of Property Tax Credit)" propVal id (fun _ => netMuni)
        (event := "property") (level := .local)
        (statute := s!"32 V.S.A. Ch. 154 (§§ 6061, 6066, 6067) (2026 HS-122/HI-144 municipal Property Tax Credit up to $2,400 for HI <= $47,000); muniCredit={muniCred}")]
    else []
  edCh ++ muniCh

def vtProperty26F : Family :=
  { name := "4100 Vermont homestead education property tax and Property Tax Credit (2026)",
    covers := [.propertyRecurrent],
    run := fun _ g _ => vtProperty26Charges g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (vtProperty26Calc "" 350000 true true 65000 0 0 0 0 0 0 10000 0 0 0) == (1300, 2200, 0, 0)
#guard (vtProperty26Calc "" 350000 true true 35000 4500 3200 0 0 0 0 10000 0 0 0) == (700, 3800, 1050, 2150)
#guard (vtProperty26Calc "" 300000 true true 18000 4500 3500 0 0 0 0 10000 0 0 0) == (270, 4230, 1100, 2400)
#guard (vtProperty26Calc "Burlington" 400000 true true 100000 0 0 0 0 0 0 10000 0 0 0) == (4624, 368, 0, 0)
#guard (vtProperty26Calc "" 350000 true true 120000 0 0 0 0 0 0 10000 0 0 0) == (3500, 0, 0, 0)
#guard (vtProperty26Calc "" 400000 true true 20000 7000 0 0 0 0 0 10000 0 0 0) == (1400, 5600, 0, 0)
#guard (vtProperty26Calc "" 350000 false false 65000 0 0 0 0 0 0 10000 0 0 0) == (5751, 0, 0, 0)

/-- Puerto Rico CRIM certified property tax rates for FY 2026-2027 (effective rate in basis points
after Ley Núm. 16 de 31 de mayo de 1960 0.20% state exoneration; Art. 7.026 1.03% state redemption
fund + municipal basic 4.00% mueble / 6.00% inmueble + municipal CAE).
Source: CRIM "Tipos Contributivos sobre la Propiedad Mueble e Inmueble, Año Fiscal 2026-2027",
signed 4 de marzo de 2026 (https://portal.crim360.com/crimpr/CMS/DOCUMENTOS/download/365.pdf).
Returns (displayName, muebleRateBp, inmuebleRateBp). Default is San Juan (833 bp / 1033 bp). -/
def prMuniRates26 (muni : String) : String × Int × Int :=
  let m := muni.toLower
  if m == "bayamon" || m == "bayamón" then ("Bayamón", 758, 958)
  else if m == "carolina" then ("Carolina", 933, 1133)
  else if m == "ponce" then ("Ponce", 833, 1233)
  else if m == "caguas" then ("Caguas", 833, 1033)
  else if m == "guaynabo" then ("Guaynabo", 808, 1008)
  else if m == "mayaguez" || m == "mayagüez" then ("Mayagüez", 858, 1058)
  else if m == "arecibo" then ("Arecibo", 833, 1163)
  else if m == "san juan" || m.isEmpty then ("San Juan", 833, 1033)
  else (muni, 833, 1033)

/-- Puerto Rico real property tax (contribución sobre la propiedad inmueble), tax year 2026 / FY 2026-2027.
Statutory basis: Código Municipal de Puerto Rico (Ley Núm. 107-2020, Rev. 11 de marzo de 2026):
- Art. 7.035 (21 L.P.R.A. § 7992): residential owner-occupied exoneration up to $15,000 of 1957
  replacement-cost assessed value, applied after deducting any veteran exemption ("después de deducir
  del valor de tasación de la propiedad la exención concedida a los veteranos por legislación vigente").
- Art. 7.061 (21 L.P.R.A. § 8018): early-payment discount of 10% within 30 days or 5% within 31-60 days.
- Age 65+: per CRIM official FAQ, regular age 65+ benefit covers interest/surcharge/penalty forgiveness
  only (no principal real property tax exemption).
- Veteran exemption (Ley 203-2007): accepted as explicit dollar input `veteranExemption` (statutory
  dollar figure not hard-coded because official OGP/SharePoint source was unavailable). -/
def prRealPropertyCalc26 (baseVal : Int) (isResidentialHomestead : Bool) (veteranEx : Int)
    (rateBp : Int) (earlyPaymentDays : Int) : Int :=
  if baseVal <= 0 || rateBp <= 0 then 0 else
  let afterVet := pos (baseVal - pos veteranEx)
  let afterHomestead := if isResidentialHomestead then pos (afterVet - 15000) else afterVet
  let gross := divR .halfUp (afterHomestead * rateBp) 10000
  let discBp :=
    if earlyPaymentDays > 0 && earlyPaymentDays <= 30 then 1000
    else if earlyPaymentDays > 30 && earlyPaymentDays <= 60 then 500
    else 0
  pos (gross - divR .halfUp (gross * discBp) 10000)

/-- Puerto Rico personal property tax (contribución sobre la propiedad mueble / Planilla Mueble),
tax year 2026 / FY 2026-2027.
Statutory basis: Código Municipal de Puerto Rico (Ley Núm. 107-2020, Rev. 11 de marzo de 2026):
- Art. 7.136 (21 L.P.R.A. § 8093): assessed on book value as of January 1 (residual 10%-20% of
  original cost when book value is minimal).
- Art. 7.124-7.125 (21 L.P.R.A. §§ 8081-8082): small retailer exoneration up to $50,000 of assessed
  personal property value when directly engaged in retail sales to consumers, prior-year annual net
  sales <= $150,000, no prior-year delinquent personal property tax debt (or approved plan), and
  timely filed by May 15.
- Art. 7.137(a) (21 L.P.R.A. § 8094): 5% discount on self-assessed tax when estimated current-year
  tax payment obligation is met timely. -/
def prPersonalPropertyCalc26 (ppVal : Int) (isSmallRetailerQual : Bool) (rateBp : Int)
    (timelyEstimatedPaid : Bool) : Int :=
  if ppVal <= 0 || rateBp <= 0 then 0 else
  let taxable := if isSmallRetailerQual then pos (ppVal - 50000) else ppVal
  let gross := divR .halfUp (taxable * rateBp) 10000
  if timelyEstimatedPaid then pos (gross - divR .halfUp (gross * 500) 10000) else gross

def prProperty26Charges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let src := if g.entity == .company then co g else hr g
  if TaxKernel.K.«usState».str src != "PR" then [] else
  let realBase :=
    if TaxKernel.K.«assessedValue».has src then pos (TaxKernel.K.«assessedValue».int src)
    else if TaxKernel.K.«homeValue».has src then pos (TaxKernel.K.«homeValue».int src)
    else pos (TaxKernel.K.«propertyValue».int src)
  let ppVal := pos (TaxKernel.K.«businessPersonalProperty».int src) + pos (TaxKernel.K.«personalPropertyValue».int src)
  if realBase == 0 && ppVal == 0 then [] else
  let muniIn :=
    let m := TaxKernel.K.«municipality».str src
    if m.isEmpty then TaxKernel.K.«city».str src else m
  let (muniLabel, defMuebleBp, defInmuebleBp) := prMuniRates26 muniIn
  let realCh :=
    if realBase > 0 then
      let nonRes := TaxKernel.K.«nonResidential».bool src || TaxKernel.K.«isRental».bool src || TaxKernel.K.«commercial».bool src
      let isHomestead :=
        if TaxKernel.K.«homestead».has src then TaxKernel.K.«homestead».bool src
        else if TaxKernel.K.«ownerOccupied».has src then TaxKernel.K.«ownerOccupied».bool src
        else (TaxKernel.K.«homeValue».has src && pos (TaxKernel.K.«homeValue».int src) > 0 && !nonRes)
      let vetEx := pos (TaxKernel.K.«veteranExemption».int src)
      let rateOv := pos (TaxKernel.K.«inmuebleRateBp».int src (TaxKernel.K.«taxRateBp».int src 0))
      let rateBp := if rateOv > 0 then rateOv else defInmuebleBp
      let earlyDays := pos (TaxKernel.K.«earlyPaymentDays».int src)
      let taxUsd := prRealPropertyCalc26 realBase isHomestead vetEx rateBp earlyDays
      [charge .propertyRecurrent s!"Puerto Rico real property tax ({muniLabel})" realBase id (fun _ => taxUsd)
        (event := "property") (level := .local)
        (statute := s!"Código Municipal de Puerto Rico (Ley 107-2020), Arts. 7.026, 7.035 ($15,000 residential exoneration on 1957 assessed value; age 65+ has no principal exemption), 7.061 (10%/5% early-payment discount); CRIM FY 2026-2027 certified inmueble rate {rateBp} bp")]
    else []
  let ppCh :=
    if ppVal > 0 then
      let isRet := TaxKernel.K.«isRetailer».bool src || TaxKernel.K.«retailer».bool src
      let salesQual := TaxKernel.K.«netSales».has src && TaxKernel.K.«netSales».int src <= 150000
      let noDebt := !(TaxKernel.K.«hasPriorDebt».bool src)
      let timely := !(TaxKernel.K.«lateFiling».bool src)
      let smallRetQual := isRet && salesQual && noDebt && timely
      let ppRateOv :=
        if TaxKernel.K.«ppTaxRateBp».has src then pos (TaxKernel.K.«ppTaxRateBp».int src)
        else if TaxKernel.K.«muebleRateBp».has src then pos (TaxKernel.K.«muebleRateBp».int src)
        else if realBase == 0 then pos (TaxKernel.K.«taxRateBp».int src)
        else 0
      let rateBp := if ppRateOv > 0 then ppRateOv else defMuebleBp
      let timelyEst := TaxKernel.K.«timelyEstimatedPaid».bool src
      let taxUsd := prPersonalPropertyCalc26 ppVal smallRetQual rateBp timelyEst
      [charge .propertyRecurrent s!"Puerto Rico personal property tax ({muniLabel})" ppVal id (fun _ => taxUsd)
        (event := "personal property") (level := .local)
        (statute := s!"Código Municipal de Puerto Rico (Ley 107-2020), Arts. 7.124-7.125 ($50,000 small retailer exoneration if prior-year net sales <= $150,000), 7.136, 7.137(a) (5% timely estimated discount); CRIM FY 2026-2027 certified mueble rate {rateBp} bp")]
    else []
  realCh ++ ppCh

def prProperty26F : Family :=
  { name := "4100 Puerto Rico CRIM real and personal property tax (2026)",
    covers := [.propertyRecurrent],
    run := fun _ g _ => prProperty26Charges g }

/-- Puerto Rico SINOT (Seguro por Incapacidad No Ocupacional Temporal), tax year 2026.
Statutory basis: Ley Núm. 139 de 26 de junio de 1968, según enmendada (11 L.P.R.A. § 208;
Reglamento SINOT Núm. 1); PR DTRH official pages:
- https://www.trabajo.pr.gov/sinot.asp (fetched 2026-12-04, sha256 c186e5cac7eb9fb343434d6230ecf34804e33c6793b3c6538f2485aa813deea7)
- https://www.trabajo.pr.gov/servicio_contributivo.asp (fetched 2026-12-04, sha256 64fcf2a7ac8ee653be62bd90d17c5b2ae380fad19db4462ad4f54bc7daf6731f)
Quote: "La aportación será de .60% del salario que recibe el trabajador, hasta un máximo de
$9,000.00 dólares por año natural. La aportación del trabajador no podrá ser mayor del .30%."
Exemptions: "Están exentas del pago de contribuciones las instituciones sin fines de lucro, los
patronos domésticos privados, el gobierno municipal, estatal y federal, los choferes y los
empleados de la fase agrícola."
Conditions:
- 2026 wage cap $9,000, 0.30% employee + 0.30% employer (modelled)
- Exempt categories via boolean flags: commercialDriver, isGovernment, isNonProfit, isDomestic,
  isAgricultural, privateSinotPlan (input flags)
- Employer opting to absorb employee share (not modelled). -/
def prSinotCalc26 (wages : Int) : Int × Int × Int :=
  let subj := min (pos wages) 9000
  let empDue := divR .halfUp (subj * 30) 10000
  let erDue := divR .halfUp (subj * 30) 10000
  (subj, empDue, erDue)

/-- Puerto Rico Seguro Choferil (PSSCH), tax year 2026.
Statutory basis: Ley Núm. 428 de 15 de mayo de 1950, según enmendada (29 L.P.R.A. § 681 et seq.);
PR DTRH official page:
- https://www.trabajo.pr.gov/seguro_choferil.asp (fetched 2026-12-04, sha256 16e427fe215986ac3a5a773f6042845518cca4dc70d9be916ca216ba4dd81b56)
Quote: "Todo patrono tiene la obligación de pagar la suma de .30¢ por cada semana o fracción de
semanas trabajadas por cada empleado cubierto por Ley y descontarle .50¢ a cada uno de sus
empleados"; "El chofer que es su propio patrono tiene que pagar una cotización de .80¢ semanales
por cada semana o fracción de esta trabajada."
Conditions:
- Applies when commercialDriver = true (input flag on adult or household)
- Weeks worked defaults to 52 unless weeksWorked is given (input flag)
- Employee ($0.50/wk) + employer ($0.30/wk) when wages > 0; self-employed ($0.80/wk) when
  wages = 0 and selfEmployment > 0 (modelled)
- Commercial drivers are exempt from SINOT under Ley 139-1968 (modelled). -/
def prChoferilEmpCalc26 (weeks : Int) : Int × Int :=
  let w := pos weeks
  (divR .halfUp (w * 50) 100, divR .halfUp (w * 30) 100)

def prChoferilSeCalc26 (weeks : Int) : Int :=
  divR .halfUp (pos weeks * 80) 100

def prPayroll26Charges (g : CanonGlobal) : List Charge :=
  if g.entity == .company || g.year != 2026 then [] else
  let h := hr g
  let adJs := arr (h.getObjValD TaxKernel.K.«adults».name)
  let rows : List (Int × Int × Json × Nat) :=
    if !g.household.adults.isEmpty then
      g.household.adults.zipIdx.map fun (ad, i) =>
        (ad.wages, ad.selfEmployment, adJs[i]?.getD .null, i)
    else
      let w := pos (TaxKernel.K.«wages».int h)
      let se := pos (TaxKernel.K.«selfEmployment».int h (TaxKernel.K.«selfEmploymentIncome».int h))
      if w > 0 || se > 0 then [(w, se, h, 0)] else []
  rows.flatMap fun (wages, se, j, i) =>
    let ws := TaxKernel.K.«wageState».str j
    let fs := TaxKernel.K.«futaWageState».str h
    let hs := let u := TaxKernel.K.«usState».str h; if u != "" then u else TaxKernel.K.«state».str h
    let st := if ws != "" then ws else if fs != "" then fs else hs
    if st != "PR" then [] else
    let isDriver := TaxKernel.K.«commercialDriver».bool j || TaxKernel.K.«commercialDriver».bool h
    let isSinotExempt := isDriver ||
      TaxKernel.K.«isGovernment».bool j || TaxKernel.K.«isGovernment».bool h ||
      TaxKernel.K.«isNonProfit».bool j || TaxKernel.K.«isNonProfit».bool h ||
      TaxKernel.K.«isDomestic».bool j || TaxKernel.K.«isDomestic».bool h ||
      TaxKernel.K.«isAgricultural».bool j || TaxKernel.K.«isAgricultural».bool h ||
      TaxKernel.K.«privateSinotPlan».bool j || TaxKernel.K.«privateSinotPlan».bool h
    let sinotCh :=
      if wages > 0 && !isSinotExempt then
        let (subj, empDue, erDue) := prSinotCalc26 wages
        [ charge .sscEmployee "Puerto Rico SINOT disability insurance (employee)" wages (fun _ => subj) (fun _ => empDue)
            (event := s!"adult {i + 1}") (level := .state) (bearer := .entity)
            (statute := "Ley Núm. 139 de 26 de junio de 1968 (11 L.P.R.A. § 208; PR DTRH sinot.asp): 0.30% employee share on wages up to $9,000/yr (2026)"),
          charge .sscEmployer "Puerto Rico SINOT disability insurance (employer)" wages (fun _ => subj) (fun _ => erDue)
            (event := s!"adult {i + 1}") (level := .state) (bearer := .employer)
            (statute := "Ley Núm. 139 de 26 de junio de 1968 (11 L.P.R.A. § 208; PR DTRH sinot.asp): 0.30% employer share on wages up to $9,000/yr (2026)") ]
      else []
    let chofCh :=
      if isDriver && (wages > 0 || se > 0) then
        let weeks :=
          if TaxKernel.K.«weeksWorked».has j then pos (TaxKernel.K.«weeksWorked».int j)
          else if TaxKernel.K.«weeksWorked».has h then pos (TaxKernel.K.«weeksWorked».int h)
          else 52
        if weeks <= 0 then []
        else if wages > 0 then
          let (empDue, erDue) := prChoferilEmpCalc26 weeks
          [ charge .sscEmployee "Puerto Rico Seguro Choferil (employee)" wages id (fun _ => empDue)
              (event := s!"adult {i + 1}") (level := .state) (bearer := .entity)
              (statute := s!"Ley Núm. 428 de 15 de mayo de 1950 (29 L.P.R.A. § 681 et seq.; PR DTRH seguro_choferil.asp): $0.50/week employee share × {weeks} weeks (2026)"),
            charge .sscEmployer "Puerto Rico Seguro Choferil (employer)" wages id (fun _ => erDue)
              (event := s!"adult {i + 1}") (level := .state) (bearer := .employer)
              (statute := s!"Ley Núm. 428 de 15 de mayo de 1950 (29 L.P.R.A. § 681 et seq.; PR DTRH seguro_choferil.asp): $0.30/week employer share × {weeks} weeks (2026)") ]
        else
          let seDue := prChoferilSeCalc26 weeks
          [ charge .sscSelf "Puerto Rico Seguro Choferil (self-employed)" se id (fun _ => seDue)
              (event := s!"adult {i + 1}") (level := .state) (bearer := .entity)
              (statute := s!"Ley Núm. 428 de 15 de mayo de 1950 (29 L.P.R.A. § 681 et seq.; PR DTRH seguro_choferil.asp): $0.80/week self-employed chauffeur × {weeks} weeks (2026)") ]
      else []
    sinotCh ++ chofCh

def prPayroll26F : Family :=
  { name := "2107 Puerto Rico SINOT and Seguro Choferil payroll contributions (2026)",
    covers := [.sscEmployee, .sscEmployer, .sscSelf],
    run := fun _ g _ => prPayroll26Charges g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard prSinotCalc26 60000 == (9000, 27, 27)
#guard prSinotCalc26 5000 == (5000, 15, 15)
#guard prChoferilEmpCalc26 52 == (26, 16)
#guard prChoferilEmpCalc26 20 == (10, 6)
#guard prChoferilSeCalc26 52 == 42

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard prRealPropertyCalc26 200000 true 0 1033 0 == 19111
#guard prRealPropertyCalc26 200000 false 0 1033 0 == 20660
#guard prRealPropertyCalc26 100000 true 0 1133 0 == 9631
#guard prRealPropertyCalc26 200000 true 5000 1033 30 == 16735
#guard prPersonalPropertyCalc26 50000 false 833 false == 4165
#guard prPersonalPropertyCalc26 50000 true 833 false == 0
#guard prPersonalPropertyCalc26 80000 true 833 true == 2374


/-! ## U.S. Virgin Islands 2026 taxes (33 V.I.C. §§ 42, 43, 94, 581; 13 V.I.C. §§ 531, 1211; 26 V.I.C. § 223) -/

/-- 33 V.I.C. § 43 (Gross Receipts Tax), verified against VIBIR Form 720 V.I. (REV. 08/2026, sha256 9b9e7ff468d2),
Form 720-B (REV. 10/2026, sha256 c48271d46c01), and VIBIR Tax Structure Booklet (sha256 8ee716e30712):
"The Gross Receipts tax rate is 5%."
"Businesses with yearly Gross Receipts of less than $225,000 pay a tax of 5% on receipts in excess of $9,000 each month."
"The $9,000-per-month exemption is lost if not used in one month."
Exemptions: EDC beneficiary, farming/fishing. -/
def viGrossReceiptsTax26 (totalReceipts : Int) (monthly : List Int) (months : Int) (exempt : Bool) : Int :=
  if exempt then 0
  else
    let taxable :=
      if totalReceipts < 225000 then
        if !monthly.isEmpty then
          monthly.foldl (fun acc m => acc + pos (m - 9000)) 0
        else
          pos (totalReceipts - 9000 * max 1 (min 12 months))
      else
        pos totalReceipts
    divR .halfUp (taxable * 500) 10000

def viGrossReceipts26Charges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let obj :=
    if TaxKernel.K.«viGrossReceipts».has (co g) then (co g).getObjValD TaxKernel.K.«viGrossReceipts».name
    else if TaxKernel.K.«viGrossReceipts».has (hr g) then (hr g).getObjValD TaxKernel.K.«viGrossReceipts».name
    else Json.null
  if obj.isNull then [] else
  let exempt := TaxKernel.K.«exempt».bool obj || TaxKernel.K.«edcBeneficiary».bool obj || TaxKernel.K.«farmingOrFishing».bool obj
  let monthly : List Int :=
    (arr (obj.getObjValD TaxKernel.K.«monthlyReceipts».name)).map fun j =>
      match j.getInt? with | .ok n => pos n | .error _ => 0
  let annualIn := pos (TaxKernel.K.«annualReceipts».int obj (TaxKernel.K.«grossReceipts».int obj 0))
  let totalReceipts := if !monthly.isEmpty then monthly.foldl (· + ·) 0 else annualIn
  let months := if !monthly.isEmpty then Int.ofNat monthly.length else TaxKernel.K.«months».int obj 12
  let taxUsd := viGrossReceiptsTax26 totalReceipts monthly months exempt
  [charge .salesTax "USVI gross receipts tax (33 V.I.C. § 43)" totalReceipts id (fun _ => taxUsd)
    (event := "gross receipts") (level := .state)
    (statute := "33 V.I.C. § 43; VIBIR Form 720 V.I. (REV. 08/2026) & Form 720-B (REV. 10/2026): 5% gross receipts tax; $9,000/month non-cumulative exemption if annual gross receipts < $225,000")]

def viGrossReceipts26F : Family :=
  { name := "5110 U.S. Virgin Islands gross receipts tax (2026)",
    covers := [.salesTax],
    run := fun _ g _ => viGrossReceipts26Charges g }

/-- 33 V.I.C. § 42 (Excise Tax), § 42(a) (local manufacturer cost base + 5% mark-up; export / raw-materials deferral),
33 V.I.C. § 94 (Fuel Tax, $0.14/gal), and Container Tax ($50 <=39 ft, $100 >=40 ft; transhipment/in-bond exempt),
verified against VIBIR Tax Structure Booklet (sha256 8ee716e30712), Form 721-F (sha256 d96f3ab7b0b5),
Form 721VI MWK (sha256 d07d7e66acba) & Manufacturer Presentation (sha256 aeb00361272f). -/
def viExciseRateBp26 (category : String) : Int :=
  match category.toLower with
  | "drugs" | "medicine" | "clothing" => 200
  | "carbonated" => 300
  | "tires" => 500
  | "vehicles" | "firearms" | "ammunition" | "bicycles" => 1000
  | _ => 400

def viAdValoremExcise26 (rawVal : Int) (category : String) (exempt : Bool) : Int :=
  if exempt || rawVal <= 0 then 0
  else
    let markedUp := divR .halfUp (pos rawVal * 105) 100
    divR .halfUp (markedUp * viExciseRateBp26 category) 10000

def viExcise26Charges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let obj :=
    if TaxKernel.K.«viExcise».has (co g) then (co g).getObjValD TaxKernel.K.«viExcise».name
    else if TaxKernel.K.«viExcise».has (hr g) then (hr g).getObjValD TaxKernel.K.«viExcise».name
    else Json.null
  if obj.isNull then [] else
  let baseExempt := TaxKernel.K.«exempt».bool obj || TaxKernel.K.«edcBeneficiary».bool obj
  let goodsExempt := baseExempt || TaxKernel.K.«exported».bool obj || TaxKernel.K.«rawMaterialsDeferral».bool obj
  let invVal := pos (TaxKernel.K.«invoiceValue».int obj)
  let mfgVal := pos (TaxKernel.K.«directMaterials».int obj) + pos (TaxKernel.K.«directLabor».int obj) + pos (TaxKernel.K.«manufacturingOverhead».int obj)
  let rawVal := invVal + mfgVal
  let cat := TaxKernel.K.«category».str obj
  let adValTax := viAdValoremExcise26 rawVal cat goodsExempt
  let specificTax :=
    if goodsExempt then 0 else
      pos (TaxKernel.K.«usBeerCases».int obj) * 5 +
      divR .halfUp (pos (TaxKernel.K.«foreignBeerCases».int obj) * 608) 100 +
      pos (TaxKernel.K.«liquorCases».int obj) * 6 +
      pos (TaxKernel.K.«cigaretteCartons».int obj) * 11 +
      divR .halfUp (pos (TaxKernel.K.«carbonatedCases».int obj) * 144) 100
  let containerExempt := baseExempt || TaxKernel.K.«transhipment».bool obj || TaxKernel.K.«inBond».bool obj
  let containerTax :=
    if containerExempt then 0 else
      pos (TaxKernel.K.«containersSmall».int obj) * 50 + pos (TaxKernel.K.«containersLarge».int obj) * 100
  let exciseTotal := adValTax + specificTax + containerTax
  let hasExciseInput :=
    rawVal > 0 || pos (TaxKernel.K.«usBeerCases».int obj) > 0 || pos (TaxKernel.K.«foreignBeerCases».int obj) > 0 ||
    pos (TaxKernel.K.«liquorCases».int obj) > 0 || pos (TaxKernel.K.«cigaretteCartons».int obj) > 0 ||
    pos (TaxKernel.K.«carbonatedCases».int obj) > 0 || pos (TaxKernel.K.«containersSmall».int obj) > 0 ||
    pos (TaxKernel.K.«containersLarge».int obj) > 0
  let exciseCh :=
    if hasExciseInput then
      [charge .excise "USVI excise tax (33 V.I.C. § 42)" rawVal id (fun _ => exciseTotal)
        (event := "excise") (level := .state)
        (statute := "33 V.I.C. § 42 & § 42(a); VIBIR Tax Structure Booklet & Form 721VI MWK: 5% statutory mark-up on invoice/manufacturing cost, category rates 2%/3%/4%/5%/10%, specific per-unit rates, container tax $50/$100")]
    else []
  let fuelGal := pos (TaxKernel.K.«fuelGallons».int obj)
  let fuelExempt := baseExempt || TaxKernel.K.«viGovernment».bool obj || TaxKernel.K.«aircraftOrMarine».bool obj || TaxKernel.K.«fuelExempt».bool obj
  let fuelTax := if fuelExempt then 0 else divR .halfUp (fuelGal * 14) 100
  let fuelCh :=
    if fuelGal > 0 then
      [charge .excise "USVI fuel excise tax (33 V.I.C. § 94)" fuelGal id (fun _ => fuelTax)
        (event := "fuel excise") (level := .state)
        (statute := "33 V.I.C. § 94; VIBIR Form 721-F & Tax Structure Booklet: $0.14 per gallon on imported gasoline and diesel fuel")]
    else []
  exciseCh ++ fuelCh

def viExcise26F : Family :=
  { name := "5121 U.S. Virgin Islands excise and fuel tax (2026)",
    covers := [.excise],
    run := fun _ g _ => viExcise26Charges g }

/-- 13 V.I.C. § 531 (Act No. 8027), 13 V.I.C. § 1211, 26 V.I.C. § 223, and 33 V.I.C. § 581,
verified against Act No. 8027 (LTG official PDF), LTG Official Fee Listing (sha256 9147e1f38f00),
LTG Press Release 034-20 (sha256 a73fda38a5ff), and VIBIR Tax Structure Booklet (sha256 8ee716e30712):
- 13 V.I.C. § 531(c): minimum franchise tax $300 for capital stock <= $250,000.
- 13 V.I.C. § 531(d): maximum franchise tax $150,000 for capital stock > $250,000.
- 13 V.I.C. § 531(e): VIFSC franchise tax $500.
- 13 V.I.C. § 1211: LLC annual filing fee $300.
- 26 V.I.C. § 223: LP/LLP/LLLP annual report fee $150.
- 33 V.I.C. § 581: 10% surcharge on total Virgin Islands corporate income tax liability. -/
def viFranchiseFee26 (entityType : String) (capStock : Int) (ratePerThousandCents : Int) : Int :=
  match entityType.toLower with
  | "vifsc" => 500
  | "llc" => 300
  | "lp" | "llp" | "lllp" => 150
  | "nonprofit" => 25
  | "exemptcompany" => 1000
  | "corp" =>
    if capStock <= 250000 then 300
    else if ratePerThousandCents > 0 then
      max 300 (min 150000 (divR .halfUp (pos capStock * pos ratePerThousandCents) 100000))
    else 300
  | _ => 0

def viFranchiseCorp26Charges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let obj :=
    if TaxKernel.K.«viFranchiseCorp».has (co g) then (co g).getObjValD TaxKernel.K.«viFranchiseCorp».name
    else if TaxKernel.K.«viFranchiseCorp».has (hr g) then (hr g).getObjValD TaxKernel.K.«viFranchiseCorp».name
    else Json.null
  if obj.isNull then [] else
  let et := TaxKernel.K.«entityType».str obj
  let capStock := pos (TaxKernel.K.«capitalStock».int obj)
  let rateCents := pos (TaxKernel.K.«ratePerThousandCents».int obj)
  let feeCh :=
    if !et.isEmpty then
      let feeUsd := viFranchiseFee26 et capStock rateCents
      [charge .other "USVI franchise and entity registry fee (13 V.I.C. §§ 531, 1211; 26 V.I.C. § 223)" capStock id (fun _ => feeUsd)
        (event := "franchise and registry") (level := .state)
        (statute := "13 V.I.C. § 531 (Act No. 8027: $300 min <= $250k, $150k max, $500 VIFSC); 13 V.I.C. § 1211 ($300 LLC); 26 V.I.C. § 223 ($150 LP/LLP/LLLP)")]
    else []
  let viCit := pos (TaxKernel.K.«viCorporateIncomeTax».int obj)
  let surCh :=
    if viCit > 0 then
      let surUsd := divR .halfUp (viCit * 1000) 10000
      [charge .cit "USVI corporate income tax surcharge (33 V.I.C. § 581)" viCit id (fun _ => surUsd)
        (event := "corporate income surcharge") (level := .state)
        (statute := "33 V.I.C. § 581; VIBIR Tax Structure Booklet: 10% surcharge on total Virgin Islands corporate income tax liability")]
    else []
  feeCh ++ surCh

def viFranchiseCorp26F : Family :=
  { name := "1200 U.S. Virgin Islands franchise, registry and corporate surcharge (2026)",
    covers := [.other, .cit],
    run := fun _ g _ => viFranchiseCorp26Charges g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard viGrossReceiptsTax26 500000 [] 12 false == 25000
#guard viGrossReceiptsTax26 180000 [] 12 false == 3600
#guard viGrossReceiptsTax26 20000 [15000, 5000] 2 false == 300
#guard viGrossReceiptsTax26 500000 [] 12 true == 0
#guard viAdValoremExcise26 100000 "other" false == 4200
#guard viAdValoremExcise26 50000 "clothing" false == 1050
#guard viAdValoremExcise26 80000 "other" false == 3360
#guard viAdValoremExcise26 80000 "other" true == 0
#guard viFranchiseFee26 "corp" 200000 0 == 300
#guard viFranchiseFee26 "vifsc" 0 0 == 500
#guard viFranchiseFee26 "llc" 0 0 == 300
#guard viFranchiseFee26 "lp" 0 0 == 150

def families : List Family := [stateF, waMotorSaleF, sdUiF, txEtiaF, hartfordRealF, hartfordVehicleF, ctDeedF, paDeedF, chicagoCityF, flDeedF, dcTitleF, vaGrantorF, cookSellerF, chicagoPropertyF, vaProperty26F, maPropertyF, vtProperty26F, prProperty26F, prPayroll26F, viGrossReceipts26F, viExcise26F, viFranchiseCorp26F] ++ DelawareTransfer.families ++ WashingtonTaxes.families ++ FloridaTaxes.families ++ TennesseeTaxes.families ++ LocalTaxes.families ++ Usb1gTaxes.families ++ Usb2gTaxes.families ++ Usb3gTaxes.families ++ Usb4gTaxes.families ++ Usb5gTaxes.families ++ Usb6gTaxes.families ++ Usb7gTaxes.families ++ MdCountyTaxes.families ++ IaSurtaxes.families ++ StateCredits.families ++ OhSchoolDistrict.families ++ Usb8gTaxes.families ++ Usb9gTaxes.families ++ Usb10gTaxes.families ++ NonIncome26.families ++ KentuckyTaxes.families ++ GeorgiaTaxes.families ++ IdProperty.families ++ ConnecticutTaxes.families ++ MassachusettsPit.families ++ MassachusettsCircuitBreaker.families ++ NewHampshireTaxes.families ++ MinnesotaStdDeduction.families ++ MinnesotaDependentExemption.families ++ AlaskaVehicleRegistration.families ++ IndianaRegistrationFees.families ++ TennesseeUiExperience.families ++ UtahTaxes.families ++ ColoradoFamli.families ++ OhioUiConstruction.families ++ SouthDakotaTransfer.families ++ NorthCarolinaEvFee.families ++ IndianaCorporate.families ++ AlabamaOccupational.families ++ KentuckyLouisville.families ++ IllinoisPropertyNonCook.families ++ ColoradoPtet.families ++ ColoradoRetailDelivery.families ++ ColoradoLiquorExcise.families ++ ArkansasFranchise.families ++ NorthCarolinaInsurancePremiums.families ++ NewYorkCiderNycAlcohol.families ++ IndianaSalesDisclosure.families ++ PittsburghPayrollExpense.families ++ MinnesotaStateGeneralTax.families ++ OhioUiSurcharge.families ++ ColoradoAmt.families ++ MinnesotaMinimumFee.families -- nix 30 Nov: US non-income parameter engines (UsGlobal/NonIncome26.lean)

/-- Names of `families` (the 2026 plan keeps them as they are). -/
def names : List String := families.map (·.name)

/-- California property families read the assessed value of art. XIII A; assets of other states are left to `stateF`. -/
def wrapProperty (fs : List Family) : List Family :=
  fs.map fun f => { f with run := fun a g p => if keyed g then f.run a (forCaProperty g) p else f.run a g p }

/-- The California / Los Angeles consumption families leave out the hotel lines `stateF` taxes. -/
def wrapConsumption (fs : List Family) : List Family :=
  fs.map fun f => { f with
    run := fun a g p =>
      let js := arr (g.raw.getObjValD TaxKernel.K.«consumption».name)
      if !(js.any (has · "hotelCity")) || js.length != g.consumption.length then f.run a g p else
      f.run a { g with consumption := ((g.consumption.zip js).filter fun (_, j) => !TaxKernel.K.«hotelCity».has j).map (·.1) } p }

/-- N.Y. RPTL 1802(1)-(2), revision 2014-09-22, official copy read for both
2025/2026: "shall be classified as follows", classes one through four; the
assessor enters each parcel's class designation. No class or amount inferred. -/
def unresolvedNycClass (region : String) : Bool :=
  match region.splitOn ":" with
  | ["NYC"] => true
  | "NYC" :: cls :: _ => !(["1", "2", "3", "4"].contains cls)
  | _ => false

def nycClassNotes (g : CanonGlobal) : List String :=
  when ((g.year == 2025 || g.year == 2026) &&
      g.assets.any (fun a => a.kind.isRealEstate && unresolvedNycClass a.region))
    "4100 grade C: New York City property classification is unresolved. The NYC region tag needs statutory class 1, 2, 3 or 4 (N.Y. RPTL 1802(1)-(2)); a missing or invalid class does not establish zero property-tax liability. An amount from a separate property input does not resolve this classification."

def flHomesteadNotes (g : CanonGlobal) : List String :=
  ((arr (g.raw.getObjValD TaxKernel.K.«assets».name)).zipIdx).filterMap fun (j, i) =>
    if TaxKernel.K.«propertyState».str j != "FL" || nycRegion j then none else
    if FloridaHomestead.requested j then
      if flSchoolApproved26 g.year j then none else FloridaHomestead.note g.year j s!"asset {i + 1}"
    else
    let v := pos (TaxKernel.K.«value».int j)
    let cap := min 300 (TaxKernel.K.«cpiBp».int j 290)
    let b0 := pos (TaxKernel.K.«baseYearValue».int j v)
    let soh := if TaxKernel.K.«homestead».bool j then min v (Nat.repeat (fun x => x + bp x cap) (TaxKernel.K.«yearsSinceBase».nat j 0) b0) else v
    let assessed := pos (soh - min 500000 (pos (TaxKernel.K.«portedDifferential».int j)))
    if !flHomesteadUnresolved j assessed then none else
    some s!"4100 grade C asset {i + 1}: Florida property amount is unresolved under Fla. Stat. 196.031(1)(a)-(b). Supply a boolean schoolDistrictLevy for each levy above $50,000 assessed value; combined school/non-school rates require separate levy lines. The published annual caps require separately established assessment, entitlement and settlement facts. Above $75,000, the derived-assessment route remains unresolved; an explicitly approved homestead may use flHomesteadApproved, flAssessedValue and flNoOtherExemptions with the required ordinary-levy facts. specialBenefitAssessment=true identifies a separate special-benefit assessment excluded from this ad valorem exemption calculation; its liability requires a separate rule. Missing charge does not establish zero liability."

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  UsGlobal.StateParams26.notes26 g ++ UsGlobal.NonIncome26.notes g ++ UsGlobal.StatePitB.ilNotes g ++ UsGlobal.StatePitB2.ohNotes g ++ UsGlobal.StatePitB2.ncNotes g ++ UsGlobal.WvPit.wvNotes g ++ UsGlobal.StatePitB3.gaNotes g ++ UsGlobal.StatePitB3.miNotes g ++ UsGlobal.StatePitB3.azNotes g ++ UsGlobal.StatePitB3.inNotes g ++ gaPitNotes g ++ waCapitalNotes g ++ UsGlobal.StatePitB3.vaNotes g ++ fairfaxVehicleNotes g ++ waSalesNotes g ++ waMotorSaleNotes g ++ waEstateNotes g ++ mdInheritanceNotes g ++ mdEstateNotes g ++ msPitNotes g ++ mnEstateNotes g ++ ctEstateNotes g ++ ctGiftNotes g ++ ctDeedNotes g ++ paDeedNotes g ++ chicagoCityNotes g ++ hartfordRealNotes g ++ hartfordVehicleNotes g ++ flHomesteadNotes g ++ nycClassNotes g ++ tnMetroNotes g ++ tnLocalNotes g ++ UsGlobal.StatePitA2.mdNotes g ++ mtNotes g ++ deNotes g ++ hiNotes g ++ scNotes g ++ iaNotes g ++ okNotes g ++ laNotes g ++ ksNotes g ++ iaSalesNotes g ++ okSalesNotes g ++ laSalesNotes g ++ ksSalesNotes g ++ alSalesNotes g ++ msSalesNotes g ++ sdSalesNotes g ++ wySalesNotes g ++ dcTitleNotes g ++ scHorryVehicleNotes g ++ flDeedNotes g ++
  (if !keyed g then [] else
    (if TaxKernel.K.«caHiringCredit».has (co g) then ["1200 grade C: California hiring-credit eligibility, dated carryovers, zone limitation and alternative-minimum-tax limits require further facts; current use is capped at California tax above the minimum"] else []) ++
    ["state and local optional inputs: state income taxes on household gross income (no state itemised deductions or credits beyond those listed); California 2026 brackets/standard deduction/exemption credits per FTB Oct 2026 Tax News while 2025 Form 540/3514 § 17054.1 and §§ 17052-17052.1 thresholds are carried to 2026 pending FTB year-end tables (B); Georgia, Illinois, New York and Texas parameters as cited"] ++
    when ((arr (g.raw.getObjValD TaxKernel.K.«assets».name)).any nycRegion && g.year != 2025 && g.year != 2026) "NYC class rates are modelled only for fiscal years 2025-26 (2025 key) and 2026-27 (2026 key)" ++
    when ((arr (g.raw.getObjValD TaxKernel.K.«assets».name)).any nycRegion && (g.year == 2025 || g.year == 2026)) "NYC charge uses the supplied billable assessed value; assessment calculations, exemptions, abatements and local adjustments are outside this rate calculation" )

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard caTax false 100000 > 5700 && caTax false 100000 < 5800
#guard nyEstateTax 2025 7000000 == 0 && nyEstateTax 2025 8000000 == nyRates.tax {} 8000000
#guard pow102 2 100000 == 104040

end UsGlobal.States

-- B6 statute tests: begin (dollars, 2026 household purchases read by parseGlobal; expected values by arithmetic from the anchored rates (UsGlobal/Anchors.lean) and the quoted statutes; not the model's output)
section B6Deeds
private def b6g (s : String) : TaxKernel.Global.CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
/- Fla. Stat. § 201.02 (1) (a): 70 cents for each $100 or fractional part of the consideration (60 cents in Miami-Dade).
   $250,000: 2,500 x 0.70 = 1,750; $250,001: 2,501 x 0.70 = 1,750.70 -> 1,751; Miami-Dade $250,000: 2,500 x 0.60 = 1,500. -/
-- provenance: statute (Fla. Stat. § 201.02 (1) (a), via anchor anchor_UsGlobal_States_flDeedCents)
#guard (UsGlobal.States.flDeedF.run [] (b6g "{\"id\":\"u\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40}]},\"purchases\":[{\"kind\":\"realEstate\",\"region\":\"FL\",\"price\":250000}]}") []).map (·.due) == [1750]
#guard (UsGlobal.States.flDeedF.run [] (b6g "{\"id\":\"u\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40}]},\"purchases\":[{\"kind\":\"realEstate\",\"region\":\"FL\",\"price\":250001}]}") []).map (·.due) == [1751]
#guard (UsGlobal.States.flDeedF.run [] (b6g "{\"id\":\"u\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40}]},\"purchases\":[{\"kind\":\"realEstate\",\"region\":\"FL-Miami-Dade\",\"price\":250000,\"usFlDeedOrdinary\":true}]}") []).map (·.due) == [1500]
/- C.G.S. § 12-494 (a), (b): residential conveyance by the grantor, none below $2,000; 0.75 % to $800,000, 1.25 % to
   $2,500,000, 2.25 % above. $2,000: 15; $1,000,000: 6,000 + 2,500 = 8,500; $3,000,000: 6,000 + 21,250 + 11,250 = 38,500;
   $1,999: no charge. -/
-- provenance: statute (C.G.S. § 12-494 (a), (b) (1) (A), (C), via anchor anchor_UsGlobal_States_ctDeedCents)
#guard (UsGlobal.States.ctDeedF.run [] (b6g "{\"id\":\"u\",\"year\":2026,\"household\":{\"usState\":\"CT\",\"adults\":[{\"age\":40}]},\"purchases\":[{\"kind\":\"realEstate\",\"region\":\"CT\",\"price\":2000,\"date\":\"2026-05-01\",\"ctDeedResidential\":true,\"ctDeedRecorded\":true,\"ctDeedSingleEstate\":true,\"ctDeedGrantor\":true,\"ctDeedExempt\":false}]}") []).map (·.due) == [15]
#guard (UsGlobal.States.ctDeedF.run [] (b6g "{\"id\":\"u\",\"year\":2026,\"household\":{\"usState\":\"CT\",\"adults\":[{\"age\":40}]},\"purchases\":[{\"kind\":\"realEstate\",\"region\":\"CT\",\"price\":1000000,\"date\":\"2026-05-01\",\"ctDeedResidential\":true,\"ctDeedRecorded\":true,\"ctDeedSingleEstate\":true,\"ctDeedGrantor\":true,\"ctDeedExempt\":false}]}") []).map (·.due) == [8500]
#guard (UsGlobal.States.ctDeedF.run [] (b6g "{\"id\":\"u\",\"year\":2026,\"household\":{\"usState\":\"CT\",\"adults\":[{\"age\":40}]},\"purchases\":[{\"kind\":\"realEstate\",\"region\":\"CT\",\"price\":3000000,\"date\":\"2026-05-01\",\"ctDeedResidential\":true,\"ctDeedRecorded\":true,\"ctDeedSingleEstate\":true,\"ctDeedGrantor\":true,\"ctDeedExempt\":false}]}") []).map (·.due) == [38500]
#guard (UsGlobal.States.ctDeedF.run [] (b6g "{\"id\":\"u\",\"year\":2026,\"household\":{\"usState\":\"CT\",\"adults\":[{\"age\":40}]},\"purchases\":[{\"kind\":\"realEstate\",\"region\":\"CT\",\"price\":1999,\"date\":\"2026-05-01\",\"ctDeedResidential\":true,\"ctDeedRecorded\":true,\"ctDeedSingleEstate\":true,\"ctDeedGrantor\":true,\"ctDeedExempt\":false}]}") []).map (·.due) == []
end B6Deeds
-- B6 statute tests: end

-- B7 statute tests: begin (dollars, 2026; expected values by arithmetic from the anchored rates and brackets (UsGlobal/Anchors.lean) and the quoted provisions; not the model's output)
section B7States
private def b7g (s : String) : TaxKernel.Global.CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
/- 68 O.S. § 2355 (D) (1) (HB 2764 § 2, tax years from 2026), single: 0 % on the first $3,750, 2.5 % on the next $1,150,
   3.5 % on the next $2,300, 4.5 % on the remainder: 3,750 -> 0; 7,350 -> 28.75 + 80.50 + 6.75 = 116;
   17,150 -> 109.25 + 4.5 % x 9,950 (447.75) = 557. (D) (2), married filing jointly, surviving spouse and head of
   household: 0 % on the first $7,500, 2.5 % on the next $2,300, 3.5 % on the next $4,600, 4.5 % on the remainder:
   7,500 -> 0; 14,500 -> 57.50 + 161 + 4.50 = 223; 24,500 -> 218.50 + 454.50 = 673. -/
-- provenance: statute (68 O.S. § 2355 (D) (1)-(2), via anchors anchor_UsGlobal_okSingleTax_ok / anchor_UsGlobal_okJointTax_ok)
#guard [3750, 7350, 17150].map (UsGlobal.States.okTax 2026 "single") == [0, 116, 557]
#guard [7500, 14500, 24500].map (UsGlobal.States.okTax 2026 "mfj") == [0, 223, 673]
#guard UsGlobal.States.okTax 2026 "hoh" 24500 == 673
/- 68 O.S. § 1354 (A) (1): 4.5 % of gross receipts from ordinary taxable retail sales; § 1362 (B) whole cents:
   $1,000 -> 45; $2,000 -> 90 (state portion, no local rate). -/
-- provenance: statute (68 O.S. §§ 1354 (A) (1), 1362 (B), via anchor anchor_UsGlobal_okSalesCents_ok)
#guard ((UsGlobal.States.salesOtherCharges (b7g "{\"id\":\"u\",\"year\":2026,\"household\":{\"usState\":\"OK\",\"adults\":[{\"age\":40}]},\"purchases\":[{\"kind\":\"other\",\"region\":\"OK\",\"salesTaxState\":\"OK\",\"price\":1000,\"exemption\":\"\",\"localRateBp\":0,\"usOrdinaryTaxableRetail\":true}]}")).filter (·.tax == "Sales and use tax (OK)")).map (·.due) == [45]
#guard ((UsGlobal.States.salesOtherCharges (b7g "{\"id\":\"u\",\"year\":2026,\"household\":{\"usState\":\"OK\",\"adults\":[{\"age\":40}]},\"purchases\":[{\"kind\":\"other\",\"region\":\"OK\",\"salesTaxState\":\"OK\",\"price\":2000,\"exemption\":\"\",\"localRateBp\":0,\"usOrdinaryTaxableRetail\":true}]}")).filter (·.tax == "Sales and use tax (OK)")).map (·.due) == [90]
/- RCW 82.08.020 (3) (2025 c 417 § 201, from 1 January 2026): an additional 0.5 % on retail sales of motor vehicles;
   RCW 82.08.817: 8 % of the price above $100,000 (fiscal year 2026, to 30 June 2026), $102,000 from 1 July 2026.
   $40,000 in March: 200 and 0; $120,000 in March: 600 and 8 % x 20,000 = 1,600; $120,000 in August: 600 and
   8 % x 18,000 = 1,440. -/
-- provenance: statute (RCW 82.08.020 (3), 82.08.817, via anchor anchor_UsGlobal_States_waMotorAddonBp)
#guard (UsGlobal.States.waMotorSaleF.run [] (b7g "{\"id\":\"u\",\"year\":2026,\"household\":{\"usState\":\"WA\",\"adults\":[{\"age\":40}]},\"purchases\":[{\"kind\":\"vehicle\",\"region\":\"WA\",\"salesTaxState\":\"WA\",\"price\":40000,\"date\":\"2026-03-01\",\"localRateBp\":0,\"exemption\":\"\"}]}") []).map (·.due) == [200, 0]
#guard (UsGlobal.States.waMotorSaleF.run [] (b7g "{\"id\":\"u\",\"year\":2026,\"household\":{\"usState\":\"WA\",\"adults\":[{\"age\":40}]},\"purchases\":[{\"kind\":\"vehicle\",\"region\":\"WA\",\"salesTaxState\":\"WA\",\"price\":120000,\"date\":\"2026-03-01\",\"localRateBp\":0,\"exemption\":\"\"}]}") []).map (·.due) == [600, 1600]
#guard (UsGlobal.States.waMotorSaleF.run [] (b7g "{\"id\":\"u\",\"year\":2026,\"household\":{\"usState\":\"WA\",\"adults\":[{\"age\":40}]},\"purchases\":[{\"kind\":\"vehicle\",\"region\":\"WA\",\"salesTaxState\":\"WA\",\"price\":120000,\"date\":\"2026-08-01\",\"localRateBp\":0,\"exemption\":\"\"}]}") []).map (·.due) == [600, 1440]
end B7States
-- B7 statute tests: end

-- S1 secondary-source tests: start
section S1Secondary
private def s1g (s : String) : TaxKernel.Global.CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
private def s1hh (st : String) (w : Nat) : String :=
  "{\"id\":\"u\",\"year\":2026,\"household\":{\"usState\":\"" ++ st ++ "\",\"adults\":[{\"age\":40,\"wages\":" ++ toString w ++ "}]}}"
/- Tax Foundation, "State Individual Income Tax Rates and Brackets, 2026" (as of 1 January 2026), table rows:
   Alabama 2.00% > $0, 4.00% > $500 (MFJ $1,000), 5.00% > $3,000 (MFJ $6,000): 500 x 2 % + 2,500 x 4 % = 110;
   MFJ 1,000 x 2 % + 5,000 x 4 % = 220.
   Kansas 5.20% > $0, 5.58% > $23,000; SD $3,605; exemption $9,160: 23,000 x 5.2 % = 1,196;
   wages 50,000 -> taxable 37,235 -> 1,196 + 14,235 x 5.58 % = 1,990.31 -> 1,990.
   Iowa 3.80% > $0, SD $16,100, $40 credit: 50,000 -> 33,900 x 3.8 % = 1,288.2 -> 1,288 - 40 = 1,248.
   Louisiana 3.00% > $0, SD $12,875: 50,000 -> 37,125 x 3 % = 1,113.75 -> 1,114.
   Delaware 2.2 % > 2,000, 3.9 % > 5,000, 4.8 % > 10,000, 5.2 % > 20,000, 5.55 % > 25,000, 6.6 % > 60,000; SD $3,250;
   $110 credit: 80,000 -> 76,750 -> 66 + 195 + 480 + 260 + 1,942.5 + 1,105.5 = 4,049, less 110 = 3,939.
   Mississippi 4.00% > $10,000, SD $2,300, exemption $6,000: 50,000 -> 41,700 -> 31,700 x 4 % = 1,268.
   Virginia 2/3/5/5.75 % at 0/3,000/5,000/17,000, SD $8,750, exemption $930: taxable 17,000 numerator
   200 x 3,000 + 300 x 2,000 + 500 x 12,000 = 7,200,000; wages 50,000 -> 40,320 -> 60 + 60 + 600 + 1,340.9 = 2,060.9 -> 2,061.
   Minnesota SD $15,300 single, $30,600 MFJ; head of household $23,000 (TF footnote / FTA MN). -/
-- provenance: independent (secondary: Tax Foundation, State Individual Income Tax Rates and Brackets, 2026)
#guard (UsGlobal.States.alBracketTax26 false 3000, UsGlobal.States.alBracketTax26 true 6000) == (110, 220)
#guard UsGlobal.States.ksSingleTax 23000 == 1196
#guard (UsGlobal.States.ksCharges (s1g (s1hh "KS" 50000))).map (·.due) == [1990]
#guard (UsGlobal.States.iaCharges (s1g (s1hh "IA" 50000))).map (·.due) == [1248]
#guard UsGlobal.States.laSingleDeduction 2026 == 12875
#guard (UsGlobal.States.laCharges (s1g (s1hh "LA" 50000))).map (·.due) == [1114]
#guard (UsGlobal.States.deCharges (s1g "{\"id\":\"u\",\"year\":2026,\"household\":{\"usState\":\"DE\",\"blind\":false,\"adults\":[{\"age\":40,\"wages\":80000}]}}")).map (fun c => (c.due, c.credit)) == [(3939, 110)]
#guard (UsGlobal.States.msPitCharges (s1g (s1hh "MS" 50000))).map (·.due) == [1268]
#guard UsGlobal.States.vaSingleNumerator 17000 == 7200000
#guard UsGlobal.States.vaTaxNumerator (s1g "{\"id\":\"u\",\"year\":2026,\"household\":{\"year\":2026,\"usState\":\"VA\",\"married\":false,\"vaFullYearResident\":true,\"adults\":[{\"age\":40,\"wages\":50000}]}}") == 20609000
#guard (UsGlobal.States.vaPitCharges (s1g "{\"id\":\"u\",\"year\":2026,\"household\":{\"year\":2026,\"usState\":\"VA\",\"married\":false,\"vaFullYearResident\":true,\"adults\":[{\"age\":40,\"wages\":50000}]}}")).map (·.due) == [2061]
#guard [UsGlobal.MinnesotaStdDeduction.baseStd .single, UsGlobal.MinnesotaStdDeduction.baseStd .mfj, UsGlobal.MinnesotaStdDeduction.baseStd .hoh] == [15300, 30600, 23000]
/- Tax Foundation, "2026 Sales Tax Rates, Midyear Update" (as of 1 July 2026), state rate column: VA 5.30 %, TX 6.25 %,
   GA 4.00 %, CA 7.25 %, IA 6.00 %, OK 4.50 %, LA 5.00 %, KS 6.50 %, AL 4.00 %, AR 6.50 %, MS 7.00 %, SD 4.20 %, WY 4.00 %,
   WA 6.50 %: WA ordinary retail 1,000 -> 65; 1,001 -> 6,506.5 -> 6,507 cents. -/
-- provenance: independent (secondary: Tax Foundation, 2026 Sales Tax Rates, Midyear Update, 2026)
#guard ["VA","TX","GA","CA","IA","OK","LA","KS","AL","AR","MS","SD","WY"].map UsGlobal.States.stateRate == [530, 625, 400, 725, 600, 450, 500, 650, 400, 650, 700, 420, 400]
#guard (UsGlobal.States.waSalesCharges (s1g "{\"id\":\"u\",\"year\":2026,\"household\":{\"usState\":\"WA\",\"adults\":[{\"age\":40}]},\"purchases\":[{\"kind\":\"other\",\"region\":\"WA\",\"salesTaxState\":\"WA\",\"price\":1000,\"date\":\"2026-03-01\",\"exemption\":\"\",\"localRateBp\":0,\"usOrdinaryTaxableRetail\":true}]}")).map (·.due) == [65]
#guard (UsGlobal.States.waSalesNotes (s1g "{\"id\":\"u\",\"year\":2026,\"household\":{\"usState\":\"WA\",\"adults\":[{\"age\":40}]},\"purchases\":[{\"kind\":\"other\",\"region\":\"WA\",\"salesTaxState\":\"WA\",\"price\":1001,\"date\":\"2026-03-01\",\"exemption\":\"\",\"localRateBp\":0,\"usOrdinaryTaxableRetail\":true}]}")).any (fun s => (s.splitOn "6507 cents").length > 1)
/- Federation of Tax Administrators, "State Excise Tax Rates on Cigarettes" (as of 1 October 2026), dollars per 20-pack:
   Colorado 2.24, Iowa 1.36, Hawaii 3.60 (= 18 cents a stick): 100 packs -> 224 and 136; 2,000 sticks -> 360. -/
-- provenance: independent (secondary: Federation of Tax Administrators, State Excise Tax Rates on Cigarettes, 2026)
#guard (UsGlobal.Usb1gTaxes.r_092ac73d (s1g "{\"id\":\"u\",\"year\":2026,\"household\":{\"usState\":\"CO\",\"adults\":[{\"age\":40}]},\"coCigaretteExcise\":{\"cigarettePacks\":100}}")).map (·.due) == [224]
#guard (UsGlobal.Usb7gTaxes.r_65f769d5 (s1g "{\"id\":\"u\",\"year\":2026,\"household\":{\"usState\":\"IA\",\"adults\":[{\"age\":40}]},\"iaCigaretteExcise\":{\"packs20\":100}}")).map (·.due) == [136]
#guard (UsGlobal.Usb6gTaxes.r_96578aed (s1g "{\"id\":\"u\",\"year\":2026,\"household\":{\"usState\":\"HI\",\"adults\":[{\"age\":40}]},\"hiCigaretteTax\":{\"sticks\":2000}}")).map (·.due) == [360]
end S1Secondary
-- S1 secondary-source tests: end

-- S1 secondary-source tests, batch 2: begin
section S1Secondary2
/- Tax Foundation, "State and Local Sales Tax Rates, Midyear 2026" (law/secondary/secondary/tf_sales_tax_rates_midyear_2026.txt),
   state rate column: Texas 6.25%, New York 4.00%, West Virginia 6.00%, California 7.25% (incl. the 1.25% mandatory local add-on, note (a)),
   Colorado 2.90%, Virginia 5.30% (incl. the 1% mandatory local add-on, note (a)), South Carolina 6.00%, Illinois 6.25%, Georgia 4.00%.
   Only the state rate is checked; the nexus thresholds in these rules are not stated by the source. -/
-- provenance: independent (secondary: Tax Foundation, State and Local Sales Tax Rates, Midyear 2026, 2026)
#guard ((UsGlobal.Usb4gTaxes.r_023eb6ff { id := "", year := 2026, household := default, raw := Lean.Json.mkObj [("txMarketplaceProviderSales", Lean.Json.mkObj [("isMarketplaceProvider", Lean.Json.bool true), ("txMarketplaceSales", Lean.toJson (600000 : Int)), ("txDirectSales", Lean.toJson (0 : Int))])] }).map (·.due)) == [600000 * 625 / 10000]
#guard ((UsGlobal.Usb4gTaxes.r_47fcfa1c { id := "", year := 2026, household := default, raw := Lean.Json.mkObj [("txRemoteSellerSafeHarbor", Lean.Json.mkObj [("txRemoteRevenue12Mo", Lean.toJson (600000 : Int)), ("sales", Lean.toJson (100000 : Int))])] }).map (·.due)) == [100000 * 625 / 10000]
#guard ((UsGlobal.Usb4gTaxes.r_4206e84f { id := "", year := 2026, household := default, raw := Lean.Json.mkObj [("nyMarketplaceProviderSales", Lean.Json.mkObj [("facilitatedSales", Lean.toJson (600000 : Int)), ("directSales", Lean.toJson (0 : Int)), ("transactions", Lean.toJson (200 : Int))])] }).map (·.due)) == [600000 * 400 / 10000]
#guard ((UsGlobal.Usb4gTaxes.r_8331c4f2 { id := "", year := 2026, household := default, raw := Lean.Json.mkObj [("nyOwnVehicleDeliverySales", Lean.Json.mkObj [("deliveries", Lean.toJson (12 : Int)), ("nyRemoteSales", Lean.toJson (100000 : Int))])] }).map (·.due)) == [100000 * 400 / 10000]
#guard ((UsGlobal.Usb4gTaxes.r_9c0dbedb { id := "", year := 2026, household := default, raw := Lean.Json.mkObj [("nyReciprocalUseTax", Lean.Json.mkObj [("reciprocalState", Lean.Json.bool false), ("purchasePrice", Lean.toJson (100000 : Int))])] }).map (·.due)) == [100000 * 400 / 10000]
#guard ((UsGlobal.Usb4gTaxes.r_526bf25c { id := "", year := 2026, household := default, raw := Lean.Json.mkObj [("wvRemoteSellerSales", Lean.Json.mkObj [("wvSales", Lean.toJson (100000 : Int)), ("priorYearWvSales", Lean.toJson (0 : Int)), ("wvTransactions", Lean.toJson (0 : Int)), ("priorYearWvTransactions", Lean.toJson (0 : Int))])] }).map (·.due)) == [100000 * 600 / 10000]
#guard ((UsGlobal.Usb3gTaxes.r_9414ac45 { id := "", year := 2026, household := default, raw := Lean.Json.mkObj [("caRemoteSellerNexus", Lean.Json.mkObj [("caRemoteSales", Lean.toJson (600000 : Int))])] }).map (·.due)) == [600000 * 725 / 10000]
#guard ((UsGlobal.Usb3gTaxes.r_9fe66c72 { id := "", year := 2026, household := default, raw := Lean.Json.mkObj [("caMarketplaceFacilitator", Lean.Json.mkObj [("isMarketplaceFacilitator", Lean.Json.bool true), ("caFacilitatedSales", Lean.toJson (600000 : Int)), ("caDirectSales", Lean.toJson (0 : Int))])] }).map (·.due)) == [600000 * 725 / 10000]
#guard ((UsGlobal.Usb3gTaxes.r_a040888c { id := "", year := 2026, household := default, raw := Lean.Json.mkObj [("caRelatedPartyNexus", Lean.Json.mkObj [("caRemoteSales", Lean.toJson (600000 : Int)), ("relatedPartyCaSales", Lean.toJson (0 : Int))])] }).map (·.due)) == [600000 * 725 / 10000]
#guard ((UsGlobal.Usb3gTaxes.r_6c7092b1 { id := "", year := 2026, household := default, raw := Lean.Json.mkObj [("coFoodEnergyExemptSalesTax", Lean.Json.mkObj [("sales", Lean.toJson (100000 : Int)), ("exemptFoodAndEnergy", Lean.toJson (0 : Int)), ("isFoodForHome", Lean.Json.bool false), ("isResidentialEnergy", Lean.Json.bool false)])] }).map (·.due)) == [100000 * 290 / 10000]
#guard ((UsGlobal.Usb2gTaxes.r_f0692e51 { id := "", year := 2026, household := default, raw := Lean.Json.mkObj [("vaRemoteSellerSalesTax", Lean.Json.mkObj [("vaGrossSales", Lean.toJson (200000 : Int)), ("transactions", Lean.toJson (0 : Int)), ("priorYearNexus", Lean.Json.bool false), ("taxableSales", Lean.toJson (0 : Int))])] }).map (·.due)) == [200000 * 530 / 10000]
#guard ((UsGlobal.Usb1gTaxes.r_69136ba2 { id := "", year := 2026, household := default, raw := Lean.Json.mkObj [("caUseTaxAcquisition", Lean.Json.mkObj [("purchasePrice", Lean.toJson (100000 : Int))])] }).map (·.due)) == [100000 * 725 / 10000]
#guard ((UsGlobal.Usb1gTaxes.r_e889d009 { id := "", year := 2026, household := default, raw := Lean.Json.mkObj [("caRemoteSellerSales", Lean.Json.mkObj [("caSales", Lean.toJson (600000 : Int))])] }).map (·.due)) == [600000 * 725 / 10000]
#guard ((UsGlobal.Usb1gTaxes.r_14b4ddb4 { id := "", year := 2026, household := default, raw := Lean.Json.mkObj [("scRemoteSellerSales", Lean.Json.mkObj [("grossRevenue", Lean.toJson (200000 : Int)), ("taxableSales", Lean.toJson (100000 : Int))])] }).map (·.due)) == [100000 * 600 / 10000]
#guard ((UsGlobal.Usb5gTaxes.r_e66bfcf9 { id := "", year := 2026, household := default, raw := Lean.Json.mkObj [("ilRemoteRetailerTax", Lean.Json.mkObj [("remoteSales", Lean.toJson (100000 : Int)), ("grossReceipts", Lean.toJson (100000 : Int)), ("transactions", Lean.toJson (0 : Int))])] }).map (·.due)) == [100000 * 625 / 10000]
#guard ((UsGlobal.Usb2gTaxes.r_873ce667 { id := "", year := 2026, household := default, raw := Lean.Json.mkObj [("gaRemoteSellerSales", Lean.Json.mkObj [("sales", Lean.toJson (100000 : Int)), ("exemptPrescriptionDrugs", Lean.toJson (0 : Int)), ("exemptManufacturingEnergy", Lean.toJson (0 : Int)), ("remoteSellerSales", Lean.toJson (200000 : Int)), ("remoteTransactions", Lean.toJson (0 : Int))])] }).map (·.due)) == [100000 * 400 / 10000]
end S1Secondary2
-- S1 secondary-source tests, batch 2: end

-- S1 secondary-source tests, batch 3: begin
section S1Secondary3
/- Tax Foundation, "State Individual Income Tax Rates and Brackets, 2026" (law/secondary/secondary/tf_state_income_tax_rates_2026.txt,
   rates as of 1 January 2026; only rows whose footnote says the amounts are 2026 amounts are used):
   Colorado 4.40% > $0; Missouri 2.0/2.5/3.0/3.5/4.0/4.5/4.7% > $1,348/2,696/4,044/5,392/6,740/8,088/9,436;
   Oregon 4.75/6.75/8.75/9.9% > $0/4,550/11,400/125,000 (MFJ 9,100/22,800/250,000);
   Rhode Island 3.75/4.75/5.99% > $0/82,050/186,450, std $11,200/$22,400, exemption $5,250;
   Maryland 2/3/4/4.75/5/5.25/5.5/5.75/6.25/6.5% (single > 1,000 ... 1,000,000; joint 150,000 ... 1,200,000), exemption $3,200;
   Michigan exemption $5,900; Illinois exemption $2,925 (AGI limit $250,000 / $500,000); Ohio exemption $2,400/$2,150/$1,900, none at MAGI $500,000;
   New York 3.9/4.4/5.15/5.4/5.9/6.85/9.65/10.3/10.9%; Iowa 3.8%, std $16,100, $40 credit. -/
-- provenance: independent (secondary: Tax Foundation, State Individual Income Tax Rates and Brackets, 2026)
#guard UsGlobal.StateParams26.pCO.brSingle == [(1000000000000, 440)]
#guard UsGlobal.StateParams26.pMO.brSingle == [(1348, 0), (2696, 200), (4044, 250), (5392, 300), (6740, 350), (8088, 400), (9436, 450), (1000000000000, 470)]
#guard UsGlobal.StateParams26.pOR.brSingle == [(4550, 475), (11400, 675), (125000, 875), (1000000000000, 990)]
#guard UsGlobal.StateParams26.pOR.brMfj == [(9100, 475), (22800, 675), (250000, 875), (1000000000000, 990)]
#guard UsGlobal.StateParams26.pRI.brSingle == [(82050, 375), (186450, 475), (1000000000000, 599)]
#guard UsGlobal.StateParams26.pRI.stdSingle == 11200 && UsGlobal.StateParams26.pRI.stdMfj == 22400 && UsGlobal.StateParams26.pRI.exTaxpayer == 5250
#guard UsGlobal.StatePitA2.rateSingle == TaxKernel.Schedule.ofList [(0, 200), (1000, 300), (2000, 400), (3000, 475), (100000, 500), (125000, 525), (150000, 550), (250000, 575), (500000, 625), (1000000, 650)]
#guard UsGlobal.StatePitA2.rateJoint == TaxKernel.Schedule.ofList [(0, 200), (1000, 300), (2000, 400), (3000, 475), (150000, 500), (175000, 525), (225000, 550), (300000, 575), (600000, 625), (1200000, 650)]
#guard UsGlobal.StatePitA2.exemptionEach false 100000 == 3200 && UsGlobal.StatePitA2.exemptionEach true 150000 == 3200
#guard UsGlobal.StatePitB3.miExemption 2026 == 5900
#guard UsGlobal.StatePitB.ilBasicAmount 2026 == 2925
#guard UsGlobal.StatePitB.ilAgiCap false == 250000 && UsGlobal.StatePitB.ilAgiCap true == 500000
#guard UsGlobal.StatePitB2.ohExemption 2026 40000 == 2400 && UsGlobal.StatePitB2.ohExemption 2026 80000 == 2150 && UsGlobal.StatePitB2.ohExemption 2026 499999 == 1900 && UsGlobal.StatePitB2.ohExemption 2026 500000 == 0
-- New York MFJ, 100,000: 17,150 x 3.9% + 6,450 x 4.4% + 4,300 x 5.15% + 72,100 x 5.4% = 668.85 + 283.80 + 221.45 + 3,893.40 = 5,067.50
#guard UsGlobal.NyPit.nyTax 2026 "MFJ" 100000 == 5067
-- New York single, 8,500 x 3.9% = 331.5
#guard UsGlobal.NyPit.nyTax 2026 "S" 8500 == 332
-- Iowa single, AGI 50,000: (50,000 - 16,100) x 3.8% = 1,288.2 -> 1,288, less the $40 credit = 1,248
#guard UsGlobal.IaSurtaxes.iaSingleTax 2026 50000 == 1248
/- Federation of Tax Administrators, "State Excise Tax Rates on Cigarettes" (law/secondary/secondary/fta_cigarette_rates_oct_2026.txt):
   Georgia $0.37, New Jersey $3.00 per pack of 20 (cigPack is in millionths of a dollar). -/
-- provenance: independent (secondary: Federation of Tax Administrators, State Excise Tax Rates on Cigarettes, 2026)
#guard UsGlobal.ExciseParams26.pGA.cigPack == 370000 && UsGlobal.ExciseParams26.pNJ.cigPack == 3000000
end S1Secondary3
-- S1 secondary-source tests, batch 3: end
section S1Secondary4
private def s4g (st : String) (w : Nat) : TaxKernel.Global.CanonGlobal :=
  match Lean.Json.parse ("{\"id\":\"u\",\"year\":2026,\"household\":{\"usState\":\"" ++ st ++ "\",\"adults\":[{\"age\":40,\"wages\":" ++ toString w ++ "}]}}") with
  | .ok j => match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
/- Tax Foundation, "State Individual Income Tax Rates and Brackets, 2026" (law/secondary/secondary/tf_state_income_tax_rates_2026.txt,
   rates as of 1 January 2026; rows whose footnotes (d)/(bb) state 2026 amounts, or rows with fixed statutory amounts):
   Oklahoma 2.5/3.5/4.5% > $3,750/4,900/7,200, std $6,350, exemption $1,000;
   Montana 4.7% > $0, 5.65% > $47,500, std $16,100; Wisconsin 3.5% > $0, std $13,960 (phase-out from $20,119), exemption $700;
   Nebraska 2.46/3.51/4.55% > $0/4,130/24,760, std $8,850, $176 credit; Louisiana 3.00% > $0, std $12,875;
   Virginia 2/3/5/5.75% > $0/3,000/5,000/17,000, std $8,750, exemption $930; Michigan 4.25%, exemption $5,900;
   Indiana 2.95%, exemption $1,000. Single filer, age 40, wages only, tax year 2026. -/
-- provenance: independent (secondary: Tax Foundation, State Individual Income Tax Rates and Brackets, 2026)
-- OK 50,000: taxable 42,650; 1,150 x 2.5% + 2,300 x 3.5% + 35,450 x 4.5% = 28.75 + 80.50 + 1,595.25 = 1,704.50 -> 1,705
#guard (UsGlobal.States.okPitFull (s4g "OK" 50000)).map (·.due) == [1705]
-- OK 100,000: taxable 92,650; 28.75 + 80.50 + 85,450 x 4.5% = 3,954.50 -> 3,955
#guard (UsGlobal.States.okPitFull (s4g "OK" 100000)).map (·.due) == [3955]
-- MT 50,000: 33,900 x 4.7% = 1,593.3 -> 1,593; MT 100,000: 47,500 x 4.7% + 36,400 x 5.65% = 2,232.5 + 2,056.6 = 4,289.1 -> 4,289
#guard (UsGlobal.States.mtCharges26 (s4g "MT" 50000)).map (·.due) == [1593]
#guard (UsGlobal.States.mtCharges26 (s4g "MT" 100000)).map (·.due) == [4289]
-- WI 20,000 (below the phase-out start): (20,000 - 13,960 - 700) x 3.5% = 186.9 -> 187
#guard (UsGlobal.States.wiCharges26 (s4g "WI" 20000)).map (·.due) == [187]
-- NE 50,000: taxable 41,150; 101.598 + 724.113 + 16,390 x 4.55% = 1,571.456 - 176 = 1,395.456 -> 1,395
#guard (UsGlobal.States.neCharges26 (s4g "NE" 50000)).map (·.due) == [1395]
-- NE 100,000: taxable 91,150; 101.598 + 724.113 + 66,390 x 4.55% = 3,846.456 - 176 = 3,670.456 -> 3,670
#guard (UsGlobal.States.neCharges26 (s4g "NE" 100000)).map (·.due) == [3670]
-- LA 50,000: 37,125 x 3% = 1,113.75 -> 1,114; LA 100,000: 87,125 x 3% = 2,613.75 -> 2,614
#guard (UsGlobal.States.laCharges26 (s4g "LA" 50000)).map (·.due) == [1114]
#guard (UsGlobal.States.laCharges26 (s4g "LA" 100000)).map (·.due) == [2614]
-- VA 50,000: taxable 50,000 - 8,750 - 930 = 40,320; 60 + 60 + 600 + 23,320 x 5.75% = 2,060.9 -> 2,061
#guard (UsGlobal.StatePitB3.vaComputeRes (s4g "VA" 50000)).map (fun r => (r.taxable, r.tax)) == some (40320, 2061)
-- MI 50,000: (50,000 - 5,900) x 4.25% = 1,874.25 -> 1,874
#guard (UsGlobal.StatePitB3.miCompute (s4g "MI" 50000)).map (fun r => (r.taxable, r.tax)) == some (44100, 1874)
-- IN 41,000: (41,000 - 1,000) x 2.95% = 1,180
#guard (UsGlobal.StatePitB3.inCompute (s4g "IN" 41000)).map (fun r => (r.inAgi, r.tax)) == some (40000, 1180)
end S1Secondary4
-- S1 secondary-source tests, batch 4: end
