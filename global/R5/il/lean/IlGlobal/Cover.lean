import IlGlobal.Y2026.Model
import TaxKernel.Global2

/-!
# Israel: optional statutory inputs (absent by default)

A line without these keys computes exactly as before: the corporate family runs on the unchanged entity and the added
family books nothing.

* **Income Tax Ordinance s. 3 (e); National Insurance Law s. 344 (a)**: an employer's study-fund contribution above the
  applicable limits is employment income when paid and enters the insurable employment base for supported employee
  categories; the salary-dependent income-tax calculation retains its separately documented limitations.
-/

namespace IlGlobal.Cover
open TaxKernel TaxKernel.Global Lean

def jArr (j : Json) (k : String) : List Json := (arrField j k).toList
def has (j : Json) (k : String) : Bool := match j.getObjVal? k with | .ok _ => true | _ => false
def coRaw (g : CanonGlobal) : Json := match g.raw.getObjVal? "company" with | .ok j => j | _ => Json.null
def ci (g : CanonGlobal) (k : String) (d : Int := 0) : Int := intField (coRaw g) k d
def cb (g : CanonGlobal) (k : String) : Bool := boolField (coRaw g) k
def flag (g : CanonGlobal) (k : String) : Bool := g.company.flags.contains k
def incomesOf (g : CanonGlobal) (k : String) : List Json := (jArr g.raw "incomes").filter (strField · "kind" == k)
def sumI (l : List Json) (f : Json → Int) : Int := l.foldl (fun a x => a + f x) 0
def mulBp (x bp : Int) : Int := (x * bp + 5000) / 10000
def setProfit (g : CanonGlobal) (p : Int) : CanonGlobal := { g with company := { g.company with profit := p } }
def withWages (c : Canon) (i : Nat) (d : Int) : Canon :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := arrField c.raw "adults"
                  if i < as.size then c.raw.setObjVal! "adults" (Json.arr (as.modify i fun a => a.setObjVal! "wages" (toJson (intField a "wages" + d)))) else c.raw }
def withZeroedSE (c : Canon) (i : Nat) : Canon :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with selfEmployment := 0 } else a),
           raw := let as := arrField c.raw "adults"
                  if i < as.size then c.raw.setObjVal! "adults" (Json.arr (as.modify i fun a => a.setObjVal! "selfEmployment" (toJson (0 : Int)))) else c.raw }
def wageCharge (pit : List String → Canon → Json) (args : List String) (g : CanonGlobal) (adds : List (Nat × Int)) (name statute : String) : List Charge :=
  if g.companyOnly || adds.all (·.2 == 0) then [] else
  let c' := adds.foldl (fun c (i, d) => withWages c i d) g.household
  [flatCharge .pit name (jsonIncomeTax (pit args c') - jsonIncomeTax (pit args g.household)) (statute := statute)]
def adultsJ (g : CanonGlobal) : List Json := (arrField g.household.raw "adults").toList
def isCit (f : Family) : Bool := f.covers.any (· == .cit)

def keyed (_ : CanonGlobal) : Bool := false
def adjust (g : CanonGlobal) : CanonGlobal := g
def excess (a : Json) : Int :=
  pos (intField a "studyFundEmployer" - mulBp (min (intField a "wages") 188544) 750)
/-- ITO s. 3(e), NI Law ss. 337, 342, 344(a): the 2026 ordinary
worker category includes ages 60–61 and men younger than 67. For the
latter, the existing per-adult sex field must explicitly identify a man.
Other employment benefits, termination payments and self-employment are
excluded from this extension pending coordinated calculations. -/
def studySocialAgeSupported (c : Canon) (i : Nat) (a : Json) : Bool :=
  let age := ((c.adults[i]?).map (·.age)).getD 0
  let sex := (c.str? (if i == 0 then "adult1Sex" else "adult2Sex")).getD ""
  let man := i < 2 && (sex == "M" || sex == "m")
  -- NII retirement age for women is at most 65; reject contradictory explicit sex/age.
  let beforeRetirement := boolField a "ilOrdinaryEmployeeBelowRetirement" &&
    ((sex != "F" && sex != "f") || age < 65)
  -- NI Law s. 344(a); NII 2025 reduced-band and 2026 ordinary employee tables.
  let aged := (c.year == 2026 && age >= 60 && (age < 62 || (age < 67 && (man || beforeRetirement)))) ||
    (c.year == 2025 && age >= 60 && age < 67 && beforeRetirement &&
      pos (intField a "wages") + excess a <= 12 * IlTax.reducedBandMonth)
  (age >= 18 && age < 60) ||
    (aged && intField a "employeeShareBenefit" == 0 && intField a "terminationPayment" == 0 &&
      intField a "selfEmployment" <= 0)

/-- ITO s. 3(e), NI Law s. 344(a): employer study-fund contributions above
7.5% of determining salary up to the s. 3(e) ceiling (excess a; the entire
payment when cash wages are zero) are employment income when paid to the fund
and enter the monthly s. 2(2) insurable employment base. -/
def studySocialCovered (c : Canon) (i : Nat) (a : Json) : Bool :=
  studySocialAgeSupported c i a &&
    (intField a "wages" == 0 ||
      ((c.year == 2025 || c.year == 2026) && intField a "wages" > 0 &&
        intField a "employeeShareBenefit" == 0 && intField a "terminationPayment" == 0 &&
        intField a "selfEmployment" <= 0))

/-- ITO s. 3(e), NI Law s. 344(a): a separately confirmed taxable part
of an actual fund payment is employment income. The assertion supplies the
amount; it does not establish the statutory salary ceiling. It must agree with
the existing income-tax excess. Combined benefits remain outside this path. -/
def studySocialConfirmedEligible (c : Canon) (i : Nat) (a : Json) : Bool :=
  let wage := intField a "wages"
  let gross := intField a "studyFundEmployer"
  let taxable := intField a "ilStudyFundTaxableEmployer"
  let age := ((c.adults[i]?).map (·.age)).getD 0
  -- NI Law s. 344(a): confirmed employment income is insurable above the reduced band.
  let dated := c.year == 2026 || (c.year == 2025 && (wage + taxable <= 12 * IlTax.reducedBandMonth || age < 60))
  boolField a "ilOrdinaryEmployeeBelowRetirement" && boolField a "ilStudyFundTaxableConfirmed" &&
    studySocialAgeSupported c i a && dated && wage > 0 && gross > 0 && taxable > 0 &&
    taxable <= gross && taxable == excess a && intField a "employeeShareBenefit" == 0 &&
    intField a "terminationPayment" == 0 && intField a "selfEmployment" == 0

/-- ITO s. 3(e), NI Law s. 344(a): add the taxable employer study-fund
excess to insurable wages (with zero cash wage, the full payment is taxable).
Annual inputs represent twelve equal monthly payments. -/
def studySocialAdds (c : Canon) : List (Nat × Int) :=
  ((arrField c.raw "adults").toList.zipIdx).map fun (a, i) =>
    (i, if studySocialCovered c i a then
      (if intField a "wages" == 0 then pos (intField a "studyFundEmployer") else excess a)
    else 0)

/-- ITO s. 102(c), NI Law s. 344(a): assessed nontrustee shares are
insured employment income. NII 2026: ordinary employees under 62 and
explicitly identified men under 67 are below retirement age. The 2025
path covers ages 18–59 in both contribution bands. Fund, termination and
positive self-employment combinations remain outside. A loss does not change
the employment base; separate insurance remains incomplete. -/
def assessedShareSocialEligible (c : Canon) (i : Nat) (a : Json) : Bool :=
  let age := ((c.adults[i]?).map (·.age)).getD 0
  let sex := (c.str? (if i == 0 then "adult1Sex" else "adult2Sex")).getD ""
  let man := i < 2 && (sex == "M" || sex == "m")
  let shares := pos (intField a "employeeShareBenefit")
  let wage := pos (intField a "wages")
  -- NII retirement age for women is at most 65; reject contradictory explicit sex/age.
  let beforeRetirement := boolField a "ilOrdinaryEmployeeBelowRetirement" &&
    ((sex != "F" && sex != "f") || age < 65)
  -- NI Law s. 344(a); NII 2025 and 2026 ordinary employee tables.
  let dated := (c.year == 2026 && age >= 18 && (age < 62 || (age < 67 && (man || beforeRetirement)))) ||
    (c.year == 2025 && age >= 18 && (age < 60 ||
      (age < 67 && beforeRetirement && wage + shares <= 12 * IlTax.reducedBandMonth)))
  -- NI Law s. 344(a): employment pay is sourced separately from a business loss.
  dated && shares > 0 && intField a "terminationPayment" == 0 &&
    intField a "selfEmployment" <= 0 && !boolField a "employeeShareScheme"

def assessedShareSocialAdds (c : Canon) : List (Nat × Int) :=
  ((arrField c.raw "adults").toList.zipIdx).map fun (a, i) =>
    (i, if assessedShareSocialEligible c i a then pos (intField a "employeeShareBenefit") else 0)

/-- Preserve the original income tax; replace only insurance fields using the
dated PIT calculation on wages including the covered employment benefits. -/
def studySocialPit (m : GlobalModel) (args : List String) (c : Canon) : Json :=
  let base := m.pit args c
  let adds := studySocialAdds c ++ assessedShareSocialAdds c
  if (m.year != "2025" && m.year != "2026") || adds.all (·.2 == 0) then base else
  let raised := m.pit args (adds.foldl (fun acc (i, d) => withWages acc i d) c)
  let detail := match base.getObjVal? "detail" with | .ok d => d | .error _ => Json.mkObj []
  let raisedDetail := match raised.getObjVal? "detail" with | .ok d => d | .error _ => Json.mkObj []
  let detail := detail.setObjVal! "nationalInsurance" (toJson (jInt raisedDetail "nationalInsurance"))
  let detail := detail.setObjVal! "healthInsurance" (toJson (jInt raisedDetail "healthInsurance"))
  (base.setObjVal! "employeeSocial" (toJson (jInt raised "employeeSocial"))).setObjVal! "detail" detail

/-- The employer's incremental contribution uses the same dated employer
family as ordinary wages, retaining its band, ceiling and rounding. -/
def studySocialEmployer (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  let shares := assessedShareSocialAdds g.household
  let adds := studySocialAdds g.household ++ shares
  let hasShares := shares.any (·.2 > 0)
  if g.companyOnly || (m.year != "2025" && m.year != "2026") || adds.all (·.2 == 0) then [] else
  match m.families.find? (fun f => f.name == "2200 national insurance (employer)") with
  | none => []
  | some f =>
    let raised := adds.foldl (fun acc (i, d) => withWages acc i d) g.household
    let due := fun (h : CanonGlobal) => sumInts (((f.run args h []).filter (fun t => t.oecd == .sscEmployer)).map (·.due))
    let delta := due { g with household := raised } - due g
    if delta == 0 then [] else
      [flatCharge .sscEmployer (if hasShares then "Employer national insurance on employment benefits" else "Employer national insurance on taxable study-fund payment") delta
        (event := if hasShares then "employment benefits" else "study fund") (level := .social) (bearer := .employer)
        (statute := if hasShares then "Income Tax Ordinance ss. 3(e), 102(c); National Insurance Law s. 344(a), Schedule X" else "Income Tax Ordinance s. 3(e); National Insurance Law s. 344(a), Schedule X")]

/-- The status input asserts the ordinary insured category for a worker
aged 67–69 who does not receive an old-age pension. NI Law ss. 337, 342;
NII dated employee-rate table. Other senior classifications remain unsupported. -/
def seniorNonrecipient (c : Canon) (i : Nat) : Bool :=
  match c.adults[i]? with
  | none => false
  | some a =>
    let raw := ((arrField c.raw "adults")[i]?).getD Json.null
    -- NI Law s. 351 (ב): no contributions are paid for the time for which an old-age pension is due; a worker of
    -- 67 to 69 without that pension pays the reduced senior rates. Not receiving it is taken as the case unless
    -- the input says otherwise (ilSeniorOrdinaryNoOldAgePension false).
    a.age >= 67 && a.age < 70 && boolField raw "ilSeniorOrdinaryNoOldAgePension" true

/-- NII table: 2025–26 employee NI is 0.70% (3.93% less 3.23%
health) and 4.86% (10.03% less 5.17% health), for this category.
Year-specific employee health is retained from the existing PIT. -/
def seniorEmployeeNI (year : String) (wage : Int) : Int :=
  if wage <= 0 then 0 else
  let band := if year == "2026" then IlTax26.reducedBandMonth else IlTax.reducedBandMonth
  let ceiling := if year == "2026" then IlTax26.niCeilingMonth else IlTax.niCeilingMonth
  let months : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  let m := fun (i : Nat) => min (wage * ((i : Int) + 1) / 12 - wage * (i : Int) / 12) ceiling
  let ticks := sumInts (months.map fun i => let x := m i; min x band * 7000 + pos (x - band) * 48600)
  divR .halfUp ticks (BP * 100)

/-- Replace only the national-insurance portion for explicitly classified
senior nonrecipients; other adults and health calculations stay unchanged. -/
def seniorSocialPit (m : GlobalModel) (args : List String) (c : Canon) : Json :=
  let base := studySocialPit m args c
  if m.year != "2025" && m.year != "2026" then base else
  let correction := sumInts (c.adults.zipIdx.map fun (a, i) =>
    if seniorNonrecipient c i then
      let ordinary := if m.year == "2026" then (IlTax26.employeeContrib a.wages).1
        else (IlTax.employeeContrib a.wages).1
      ordinary - seniorEmployeeNI m.year a.wages
    else 0)
  if correction <= 0 then base else
  let detail := match base.getObjVal? "detail" with | .ok d => d | .error _ => Json.mkObj []
  let ni := jInt detail "nationalInsurance"
  let total := jInt base "employeeSocial"
  if ni < correction || total < correction then base else
  let detail := detail.setObjVal! "nationalInsurance" (toJson (ni - correction))
  (base.setObjVal! "employeeSocial" (toJson (total - correction))).setObjVal! "detail" detail

/-- ITO s. 28(a): an explicitly confirmed current business loss may offset
same-person other taxable income. This narrow path requires gross gains and
an elected offset, with no other income or unused loss. -/
def currentBusinessLossOffset (c : Canon) : Canon :=
  match c.adults with
  | [a] =>
    let raw := ((arrField c.raw "adults")[0]?).getD Json.null
    let ok := (c.year == 2025 || c.year == 2026) && !c.married && c.children.isEmpty &&
      boolField raw "ilCurrentBusinessLossOffsetConfirmed" && a.selfEmployment < 0 &&
      a.wages == 0 && a.pension == 0 && c.capitalGains > 0 &&
      0 - a.selfEmployment <= c.capitalGains && c.interest == 0 && c.dividends == 0 &&
      c.rentalIncome == 0 && c.charitable == 0 && c.pensionContributions == 0 &&
      (arrField c.raw "incomes").size == 0 && !boolField c.raw "__ilAdditionalGlobalReceipts" && intField raw "studyFundEmployer" == 0 &&
      intField raw "employeeShareBenefit" == 0 && intField raw "terminationPayment" == 0
    if ok then
      let net := c.capitalGains + a.selfEmployment
      withZeroedSE { c with capitalGains := net, raw := c.raw.setObjVal! "capitalGains" (toJson net) } 0
    else c
  | _ => c

/-- ITO s. 28(a): a confirmed same-person current business loss may
offset ordinary taxable employment income. The assertion excludes an election
to preserve the loss. Other income, dependants and pension-credit inputs are
outside this narrow path. -/
def currentWageLossEligible (c : Canon) : Bool :=
  match c.adults with
  | [a] =>
    let raw := ((arrField c.raw "adults")[0]?).getD Json.null
    (c.year == 2025 || c.year == 2026) && !c.married && c.children.isEmpty &&
      boolField raw "ilCurrentBusinessLossOffsetConfirmed" && a.selfEmployment < 0 &&
      a.wages > 0 && 0 - a.selfEmployment <= a.wages &&
      -- ITO s. 28(a): this pension is already taxable in the model.
      (a.pension == 0 || (a.pension > 0 && intField raw "studyFundEmployer" == 0)) &&
      c.capitalGains == 0 && c.interest == 0 && c.dividends == 0 && c.rentalIncome == 0 &&
      c.charitable == 0 && c.pensionContributions == 0 &&
      !(c.bool? "ilFullYearCompulsoryPension").getD false &&
      (arrField c.raw "incomes").size == 0 && !boolField c.raw "__ilAdditionalGlobalReceipts" &&
      intField raw "employeeShareBenefit" == 0 && intField raw "terminationPayment" == 0
  | _ => false

/-- ITO s. 28(a): apply a confirmed loss before calculating the tax on
employment income. Determine the fund excess from the original wages. -/
def extra (pit : List String → Canon → Json) (args : List String) (g : CanonGlobal) : List Charge :=
  let adds := ((adultsJ g).zipIdx.map fun (a, i) => (i, excess a))
  let c := g.household
  let eligible := currentWageLossEligible c && g.incomes.isEmpty && g.disposals.isEmpty && g.transfers.isEmpty
  let loss := if eligible then ((c.adults[0]?).map (·.selfEmployment)).getD 0 else 0
  let g2 := { g with household := if loss < 0 then withZeroedSE (withWages c 0 loss) 0 else c }
  wageCharge pit args g2 adds "Income tax: study fund deposit above the ceiling"
    "Income Tax Ordinance ss. 3(e), 9(16a), 28(a)"

/-- ITO s. 28(a) offsets the income-tax base; NI Law s. 344(a) bases
employment insurance on the separate gross employment income. -/
def lossOffsetPit (m : GlobalModel) (args : List String) (c : Canon) : Json :=
  if !currentWageLossEligible c then seniorSocialPit m args (currentBusinessLossOffset c) else
  let loss := ((c.adults[0]?).map (·.selfEmployment)).getD 0
  let gross := seniorSocialPit m args (withZeroedSE c 0)
  let base := seniorSocialPit m args (withZeroedSE (withWages c 0 loss) 0)
  let gd := match gross.getObjVal? "detail" with | .ok d => d | .error _ => Json.mkObj []
  let detail := match base.getObjVal? "detail" with | .ok d => d | .error _ => Json.mkObj []
  let detail := detail.setObjVal! "nationalInsurance" (toJson (jInt gd "nationalInsurance"))
  let detail := detail.setObjVal! "healthInsurance" (toJson (jInt gd "healthInsurance"))
  (base.setObjVal! "employeeSocial" (toJson (jInt gross "employeeSocial"))).setObjVal! "detail" detail

/-- NI Law s. 345b and Health Law s. 14(e1): the input confirms an
ordinary employment-based early pension, below retirement age, with no other
insured income, no exemption, regular monthly payments and the statutory
minimum satisfied each month. Only the reduced band is implemented. -/
def earlyPensionLowEligible (c : Canon) : Bool :=
  match c.adults with
  | [a] =>
    let raw := ((arrField c.raw "adults")[0]?).getD Json.null
    let sex := (c.str? "adult1Sex").getD ""
    let ageOK := a.age >= 18 && a.age < 67 && ((sex != "F" && sex != "f") || a.age < 65)
    let band := if c.year == 2026 then IlTax26.reducedBandMonth else IlTax.reducedBandMonth
    (c.year == 2025 || c.year == 2026) && !c.married && c.children.isEmpty &&
      boolField raw "ilEarlyOccupationalPensionLowBandConfirmed" && ageOK &&
      a.pension > 0 && a.pension <= 12 * band && a.wages == 0 && a.selfEmployment == 0 &&
      c.interest == 0 && c.dividends == 0 && c.capitalGains == 0 && c.rentalIncome == 0 &&
      c.charitable == 0 && c.pensionContributions == 0 && (arrField c.raw "incomes").size == 0 && !boolField c.raw "__ilAdditionalGlobalReceipts" &&
      intField raw "studyFundEmployer" == 0 && intField raw "employeeShareBenefit" == 0 &&
      intField raw "terminationPayment" == 0
  | _ => false

/-- NI Law s. 345b(b) excludes Schedule X item 6; 2025–26 temporary
Amendment 252 s. 7(a) sets that reduced-band component at 0.02%.
NII employee table: 1.04% NI and 3.23% health in the reduced band. -/
def earlyPensionPit (m : GlobalModel) (args : List String) (c : Canon) : Json :=
  let base := lossOffsetPit m args c
  if !earlyPensionLowEligible c then base else
  let p := ((c.adults[0]?).map (·.pension)).getD 0
  let ni := divR .halfUp (p * 102) BP
  let health := divR .halfUp (p * 323) BP
  let detail := match base.getObjVal? "detail" with | .ok d => d | .error _ => Json.mkObj []
  let detail := detail.setObjVal! "nationalInsurance" (toJson (jInt detail "nationalInsurance" + ni))
  let detail := detail.setObjVal! "healthInsurance" (toJson (jInt detail "healthInsurance" + health))
  let detail := detail.setObjVal! "earlyPensionInsurance" (toJson (ni + health))
  let notes := (arrField base "unsupported").map fun u =>
    match u with
    | .str s => if s.startsWith "pension:" then Json.str "Pension income-tax relief under s. 9a is not modelled; low-band insurance assumes confirmed statutory eligibility and minimum." else u
    | _ => u
  let out := (base.setObjVal! "employeeSocial" (toJson (jInt base "employeeSocial" + ni + health))).setObjVal! "detail" detail
  out.setObjVal! "unsupported" (Json.arr notes)

def wrap (f : Family) : Family :=
  if isCit f then { f with run := fun a g p => if g.entity == .company && keyed g then f.run a (adjust g) p else f.run a g p } else f

def family (m : GlobalModel) : Family :=
  { name := "optional statutory inputs (IL)", covers := [], run := fun args g _ => extra m.pit args g ++ studySocialEmployer m args g }

/-- NI Law s. 345(b)(1)(a): assessment income is reduced by the amount
    deductible under ITO s. 47A. NII states "52% מסכום דמי הביטוח הלאומי"
    (excluding health) and publishes the solved base formula effective 2026.
    Annual equal-month input uses the same formula with that year's band. -/
def seAssessedBase (income band minimum : Int) : Int :=
  let s := pos income
  let scale := BP * BP
  let low := divR .halfUp (s * scale) (scale + 5200 * 447)
  let high := divR .halfUp (s * scale + band * 5200 * (1283 - 447)) (scale + 5200 * 1283)
  max minimum (if low ≤ band then low else high)

-- NII 2026 example: ILS 12,000 monthly income gives ILS 34,690 quarterly base.
#guard divR .halfUp (seAssessedBase 144000 92436 41304) 4 == 34690

/-- Rebook the existing dated PIT employee components as cited charges. The
    fallback keeps an unexpected PIT line's original aggregate unchanged. -/
def citedPitCharges (year : String) (j : Json) : List Charge :=
  let detail := match j.getObjVal? "detail" with
    | .ok d => d
    | .error _ => Json.null
  let ni := jInt detail "nationalInsurance"
  let health := jInt detail "healthInsurance"
  let aggregate := jInt j "employeeSocial"
  let pension := jInt detail "earlyPensionInsurance" > 0
  if ni < 0 || health < 0 || ni + health != aggregate then legacyCharges j else
    (legacyCharges j).filter (fun c => c.oecd != .sscEmployee) ++
    [flatCharge .sscEmployee (if pension then "דמי ביטוח לאומי – פנסיה מוקדמת" else "דמי ביטוח לאומי – חלק העובד") ni (level := .social)
      (statute := if pension then "National Insurance Law s. 345b(b), Schedule X temporary 2025-2026; NII employee rate table, tax year " ++ year else "National Insurance Law ss. 337(a)(1), 342(c)(1), Schedule 10 temporary 2025-2026; NII employee rate table, tax year " ++ year),
     flatCharge .sscEmployee (if pension then "דמי ביטוח בריאות – פנסיה מוקדמת" else "דמי ביטוח בריאות – חלק העובד") health (level := .social)
      (statute := if pension then "National Health Insurance Law s. 14(e1), National Insurance Law s. 345b; NII employee rate table, tax year " ++ year else "National Health Insurance Law s. 14; NII employee rate table, tax year " ++ year)]

/-- The narrow ITO s. 28(a) and NI s. 345b paths exclude other receipts.
Preserve the existing route and carry that scope fact from global records into
the household seen by the PIT model. A plain 1.x household is unchanged. -/
def scopedHousehold (m : GlobalModel) (g : CanonGlobal) : Canon :=
  let c := m.route g
  if g.companyOnly || (g.incomes.isEmpty && g.disposals.isEmpty && g.transfers.isEmpty) then c else
    { c with raw := c.raw.setObjVal! "__ilAdditionalGlobalReceipts" (Json.bool true) }

def withCover (m : GlobalModel) : GlobalModel :=
  { m with pit := earlyPensionPit m,
           route := scopedHousehold m,
           pitCharges := citedPitCharges m.year,
           families := m.families.map wrap ++ [family m],
           unsupported := fun args g =>
             let scopeCanon := scopedHousehold m g
             m.unsupported args g ++
             (if g.companyOnly then [] else
              if ((arrField g.household.raw "adults").toList.zipIdx).any (fun (a, i) =>
                   intField a "studyFundEmployer" > 0 &&
                   ((intField a "wages" != 0 && !studySocialCovered g.household i a) ||
                    intField a "selfEmployment" > 0 || !studySocialAgeSupported g.household i a))
              then ["Insurance on study-fund payments with cash wages, self-employment, other employment benefits or other insured age categories may be incomplete"] else []) ++
             (if (arrField g.household.raw "adults").toList.any (fun a =>
                   boolField a "ilCurrentBusinessLossOffsetConfirmed" && intField a "selfEmployment" < 0) then
                if (currentBusinessLossOffset scopeCanon).capitalGains != scopeCanon.capitalGains then
                  ["Resident credit allocation against capital income is incomplete; business-loss eligibility and gross ownership are asserted"]
                else if currentWageLossEligible scopeCanon then
                  ["Current business-loss eligibility is asserted; separate self-employment insurance is not modelled"]
                else ["Confirmed current business-loss offset is not modelled for these income or household conditions"]
              else []) ++
             (if (arrField g.household.raw "adults").toList.any (fun a =>
                   boolField a "ilEarlyOccupationalPensionLowBandConfirmed" && intField a "pension" > 0) &&
                   !earlyPensionLowEligible scopeCanon
              then ["Confirmed early-pension insurance is not modelled for these income, age or band conditions"] else []) }

def dated : DatedModel := { IlGlobal.dated with base := withCover IlGlobal.dated.base, years := IlGlobal.dated.years.map withCover }

#guard excess (Json.mkObj [("wages", (200000 : Nat)), ("studyFundEmployer", (14141 : Nat))]) == 0

end IlGlobal.Cover
