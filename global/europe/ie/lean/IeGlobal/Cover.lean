import IeGlobal.Y2026.Model
import IeGlobal.EmploymentEmoluments
import TaxKernel.Keys
import TaxKernel.KeyRead
import IeGlobal.FamilyIds

/-!
# Ireland: optional inputs read on top of the released model (2025 and 2026 keys)

Without the keys below every family and the PIT line are the released ones (`unlessF_off`); the added family returns
nothing. Statute (irishstatutebook.ie / Revenue consolidated TCA 1997, texts in force 2025 and 2026):
* **Specified intangible assets.** TCA 1997 s. 291A: capital allowances on capital expenditure on specified
  intangible assets (the amortisation charged, or 7 % a year on election), together with related interest limited
  to 80 % of the trading income from the relevant trade (s. 291A (6)-(7), 80 % restored by FA 2017 for expenditure
  from 11 October 2017; 100 % for 2015-2017); the excess is carried forward.
* **Section 110 companies.** TCA 1997 s. 110: a qualifying company is charged under Case I at 25 % (s. 21A) and
  deducts interest on profit-participating notes; from 6 September 2016 the interest is not deductible to the extent
  it relates to specified mortgages and other Irish property assets (s. 110 (5A), FA 2016 s. 24).
* **PRSA.** TCA 1997 s. 118 (5) (no benefit in kind on employer contributions to a PRSA), as amended by FA 2024:
  from 1 January 2025 only up to 100 % of the employee's emoluments from that employer; the excess is a benefit in
  kind charged to income tax, USC and PRSI.
* **Medical card.** Health Act 1970 s. 45: full eligibility for a person unable without undue hardship to arrange GP
  services; HSE income guidelines (weekly income after tax, USC and PRSI: 184 € single, 266,50 € couple under 66,
  plus 38 € a child under 16 and outgoings on rent or mortgage and childcare). The card's value is the household's
  medical costs it covers.
-/

namespace IeGlobal.Cover
open TaxKernel TaxKernel.Global Lean

def jv (j : Json) (k : String) : Json := j.getObjValD k
def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok Json.null => false | .ok _ => true | .error _ => false
def num (j : Json) (k : String) : Int := intField j k
def arr (j : Json) (k : String) : List Json := (arrField j k).toList
def setI (j : Json) (k : String) (v : Int) : Json := j.setObjVal! k (toJson v)
def addI (j : Json) (k : String) (d : Int) : Json := if d == 0 then j else setI j k (num j k + d)
def mapAdults (h : Json) (f : Nat → Json → Json) : Json :=
  h.setObjVal! TaxKernel.K.«adults».name (Json.arr (((TaxKernel.K.«adults».arr h).toList).zipIdx.map (fun (a, i) => f i a)).toArray)
def bp (x r : Int) : Int := x * r / 10000
def anyKey (j : Json) (ks : List String) : Bool := ks.any (has j)
abbrev Line := List String → Json → Json
def hh (g : CanonGlobal) : Json := g.household.raw
def coJ (g : CanonGlobal) : Json := jv g.raw TaxKernel.K.«company».name
def lineOf (m : GlobalModel) : Line := fun args j => match parseCanon j with | .ok c => m.pit args c | .error _ => Json.null
def pence (j : Json) (k : String) : Int :=
  match j.getObjVal? k with
  | .ok (.num n) => let d : Int := (10 : Int) ^ n.exponent; (2 * n.mantissa * 100 + d) / (2 * d)
  | _ => 0

structure Yr where
  y : Nat
  pit : Line

/-! ## Corporation tax: s. 291A, s. 110 -/
def ctKeys : List String := ["specifiedIntangibleAllowance", "section110Company"]
def ctOverride (g : CanonGlobal) : Bool := g.entity == .company && anyKey (coJ g) ctKeys

/-- concept `lawAsOf` (CXX): the date whose law applies, read on the line, the household or the company (absent: the law of the tax year) -/
def lawAsOf (g : CanonGlobal) : String :=
  TaxKernel.K.«lawAsOf».str g.raw (TaxKernel.K.«lawAsOf».str g.household.raw (TaxKernel.K.«lawAsOf».str (g.raw.getObjValD TaxKernel.K.«company».name) "9999-12-31"))
def lawBeforeD (g : CanonGlobal) (d : String) : Bool := decide (lawAsOf g < d)
def s291A (g : CanonGlobal) : Int :=
  let j := coJ g
  let claimed := pos (TaxKernel.K.«specifiedIntangibleAllowance».int j)
  let income := if TaxKernel.K.«relevantTradeIncome».has j then pos (TaxKernel.K.«relevantTradeIncome».int j) else pos g.company.profit
  min claimed (if TaxKernel.K.«pre2017IntangibleCap».bool j || lawBeforeD g "2017-10-11" then income else bp income 8000)

def ctG (g : CanonGlobal) : CanonGlobal :=
  { g with company := { g.company with profit := g.company.profit - s291A g } }

def s110Charge (g : CanonGlobal) : Charge :=
  let j := coJ g
  let ppn := pos (TaxKernel.K.«ppnInterest».int j)
  let spec := min 10000 (pos (TaxKernel.K.«specifiedMortgageShareBp».int j))
  let denied := if TaxKernel.K.«pre2016Section110Rule».bool j then 0 else bp ppn spec
  let taxable := pos (g.company.profit - ppn + denied)
  flatCharge .cit "Corporation tax (section 110 company, Case I at 25 %)" (bp taxable 2500) (base := g.company.profit)
    (statute := "TCA 1997 s. 110 (4), (5A) (interest on profit-participating notes not deductible so far as it relates to specified mortgages, FA 2016), s. 21A (25 %)")

/-! ## PRSA employer contributions; medical card -/
-- FA2024 s.12(a)-(c), applicable in 2025 and 2026: TCA118(5)(b), 787A(1), 787E(1A).
-- Employer limit, ordinary-year limb: "100 per cent of the employee's emoluments
-- in the year of assessment from that employer". Section118(5H) concerns vehicle charging.
def prsaCharges (Y : Yr) (args : List String) (g : CanonGlobal) : List Charge :=
  let h := hh g
  let xs := ((TaxKernel.K.«adults».arr h).toList).zipIdx.filter (fun (a, _) => TaxKernel.K.«employerPrsaContribution».has a)
  if xs.isEmpty then [] else
  -- TCA787A(1), FA2024 s.12(b): "100 per cent" of same-employer emoluments.
  -- TCA983: "anything assessable to income tax under Schedule E" includes taxable
  -- accommodation under ss.118(1),119. The adult input represents one employer;
  -- employerHousingValue is its taxable amount, not already included in wages.
  let excess (a : Json) : Int := if TaxKernel.K.«pre2025PrsaRule».bool a then 0 else
    -- TCA123(2),(4),983: taxable termination is Schedule E income; TCA787A(1)
    -- limits this cap to emoluments from the particular contributing employer.
    pos (TaxKernel.K.«employerPrsaContribution».int a - IeGlobal.EmploymentEmoluments.prsaEmoluments a)
  let h' := mapAdults h (fun i a => match xs.find? (fun (_, k) => k == i) with
    | some _ => TaxKernel.K.«wages».addInt a (excess a) | none => a)
  let before := Y.pit args h
  let after := Y.pit args h'
  -- Revenue Pensions Manual ch.24, Example6 (May2025): the excess "must be
  -- included in the final employer payroll tax return". SWCA2005 s.13(2)(b):
  -- "reckonable earnings in that week"; retain the model's weekly pay profile,
  -- but put this benefit in its final week instead of spreading it over52 weeks.
  let finalWeekCorrection : Int := match parseCanon h with
    | .error _ => 0
    | .ok c => isum ((IeTax.mkHH c args).persons.zipIdx.map (fun (p, i) =>
      let a := ((TaxKernel.K.«adults».arr h).toList)[i]?.getD Json.null
      let benefit := excess a
      if benefit <= 0 || p.age < 16 || (p.age >= 66 && !p.prsiContinuing) ||
          p.director || p.prsiClassJ then 0 else
      let cash := match (a.getObjValAs? Int "employerPrsaFinalPayrollWeekCents").toOption with
        | some v => if v >= 0 then v else pos p.wages / 52
        | none => pos p.wages / 52
      let month := TaxKernel.K.«employerPrsaFinalPayrollMonth».int a
      -- SW(MP)A2024 s.3 Table rows1/4: rates change "on and from1October".
      -- No earlier final-payroll month declared: December year-end return.
      let early := month >= 1 && month < 10
      let rate := if Y.y >= 2026 then (if early then 420 else 435)
        else (if early then 410 else 420)
      let weekly := divR .halfUp (IeTax.prsiWeekX rate (cash + 100 * benefit)) 60000 -
        divR .halfUp (IeTax.prsiWeekX rate cash) 60000
      let single := (h.setObjVal! TaxKernel.K.«adults».name (toJson [a])).setObjVal! TaxKernel.K.«ieDirector».name (toJson false)
      let singleAfter := single.setObjVal! TaxKernel.K.«adults».name (toJson [TaxKernel.K.«wages».addInt a benefit])
      let annual := num (jv (Y.pit args singleAfter) TaxKernel.K.«detail».name) "prsiClassA1Cents" -
        num (jv (Y.pit args single) TaxKernel.K.«detail».name) "prsiClassA1Cents"
      weekly - annual))
  -- TCA787E(1A) charges the excess as income; SWCA2005 ss.13,21,30F contributions
  -- remain a separate liability. A contribution reduction cannot reduce income tax or USC.
  [flatCharge .pit "Income tax and USC on employer PRSA contributions above emoluments"
     (jsonIncomeTax after - jsonIncomeTax before)
     (base := isum (xs.map (fun (a, _) => TaxKernel.K.«employerPrsaContribution».int a)))
     (statute := "TCA 1997 ss.118(1), 118(5)(b), 787A(1), 787E(1A), as amended by FA2024 s.12(a)-(c) (ordinary employer limit: 100 % of the year's emoluments from that employer)")]
  ++ (let detail := jv after TaxKernel.K.«detail».name
      let corrected := TaxKernel.K.«prsiClassA1Cents».int detail + TaxKernel.K.«prsiClassSCents».int detail + finalWeekCorrection
      let employee := divR .halfUp corrected 100 - TaxKernel.K.«employeeSocial».int before
      if employee == 0 then [] else
      [flatCharge .sscEmployee "Employee PRSI on employer PRSA contributions above emoluments" employee
        (level := .social) (base := isum (xs.map (fun (a, _) => excess a)))
        (statute := "SWCA2005 ss.13,21,30F: employee and personal contributions are separate from income tax; TCA787E(1A) taxable PRSA excess")])
  ++ (let prsi := if Y.y ≥ 2026 then IeGlobal.Y2026.Social.prsiEmployer else IeGlobal.Social.prsiEmployer
      -- SWCA2005 s.13(2)(d): "reckonable earnings in that week"; Revenue
      -- Pensions Manual ch.24 Example6 (May2025): "final employer payroll tax return".
      -- Mirrors employee Class A final-week profile: equal weekly other pay and
      -- December year-end return unless employerPrsaFinalPayrollWeekCents or
      -- employerPrsaFinalPayrollMonth declare actual final-payroll facts.
      -- SW(AERS)A2025 s.2: substitute "€552" for "€527", from 1 January 2026.
      -- https://www.irishstatutebook.ie/pdf/2025/en.act.2025.0019.pdf
      -- SW(MP)A2024 s.3(1)-(3), Table items 2/3: October 2024 "7.9 per cent"/"10.15 per cent",
      -- October 2025 "8 per cent"/"10.25 per cent", October 2026 "8.15 per cent"/"10.4 per cent".
      -- https://www.irishstatutebook.ie/eli/2024/act/24/section/3/enacted/en/html
      let er := isum (xs.map (fun (a, i) =>
        let annual := prsi (TaxKernel.K.«wages».int a + excess a) - prsi (TaxKernel.K.«wages».int a)
        match parseCanon h with
        | .error _ => annual
        | .ok c =>
          match (IeTax.mkHH c args).persons[i]? with
          | some p =>
            let benefit := excess a
            if benefit <= 0 then 0 else
            if p.age < 16 || (p.age >= 66 && !p.prsiContinuing) ||
                p.director || p.prsiClassJ then annual else
            let cash := match (a.getObjValAs? Int "employerPrsaFinalPayrollWeekCents").toOption with
              | some v => if v >= 0 then v else pos p.wages / 52
              | none => pos p.wages / 52
            let month := TaxKernel.K.«employerPrsaFinalPayrollMonth».int a
            let early := month >= 1 && month < 10
            let threshold := 100 * (if Y.y >= 2026 then
              IeGlobal.Y2026.Social.prsiThresholdYear / 52 else IeGlobal.Social.prsiThresholdYear / 52)
            let low := if Y.y >= 2026 then (if early then 800 else 815)
              else (if early then 790 else 800)
            let high := if Y.y >= 2026 then (if early then 1025 else 1040)
              else (if early then 1015 else 1025)
            let scaled := fun cents : Int => cents * (if cents <= threshold then low else high)
            -- Preserve the employer charge's whole-euro output convention. The entire
            -- week's pay changes rate when the added benefit crosses the statutory band.
            (scaled (cash + 100 * benefit) - scaled cash) / 1000000
          | none => annual))
      if er == 0 then [] else
      [flatCharge .sscEmployer "Employer PRSI on employer PRSA contributions above emoluments" er
        (bearer := .employer) (level := .social) (base := isum (xs.map (fun (a, _) => excess a)))
        (statute := "Social Welfare Consolidation Act 2005 ss.13-14; TCA 1997 ss.118(1), 118(5)(b), 787A(1), 787E(1A), FA2024 s.12(a)-(c): taxable benefits in kind enter Class A reckonable earnings")])
  -- NTFAct2000 s.4(1): "1.0 per cent" of reckonable earnings, including the
  -- taxable PRSA excess under TCA787E(1A), FA2024 s.12(c), in 2025 and 2026.
  -- Reuse the levy calculation so s.4(4) exemptions and employment status still apply.
  ++ (match parseCanon h' with
      | .error _ => []
      | .ok c =>
        match (IeGlobal.Social.ntf { g with household := c }).head? with
        | none => []
        | some levy =>
          let extra := levy.due - isum ((IeGlobal.Social.ntf g).map (·.due))
          if extra <= 0 then [] else
          [flatCharge levy.oecd "National Training Fund levy on taxable employer PRSA contributions" extra
            (bearer := levy.bearer) (level := levy.level)
            (base := isum (xs.map (fun (a, _) => excess a)))
            (statute := levy.statute ++ "; TCA1997 s.787E(1A), FA2024 s.12(c): taxable PRSA excess is employment income")])

def medicalCard (pj : Json) (h : Json) : Int :=
  if !TaxKernel.K.«medicalCareCosts».has h then 0 else
  let as := (TaxKernel.K.«adults».arr h).toList
  let gross := isum (as.map (fun a => TaxKernel.K.«wages».int a + TaxKernel.K.«selfEmployment».int a + TaxKernel.K.«pension».int a))
  let net := gross - jsonIncomeTax pj - TaxKernel.K.«employeeSocial».int pj
  let kids := (((TaxKernel.K.«children».arr h).toList).filter (fun c => TaxKernel.K.«age».int c < 16)).length
  let limitW100 : Int := (if as.length ≥ 2 then 26650 else 18400) + 3800 * kids + pos (TaxKernel.K.«medicalCardOutgoingsWeekly».int h) * 100
  if net * 100 / 52 ≤ limitW100 then pos (TaxKernel.K.«medicalCareCosts».int h) else 0

def withBenefits (pj : Json) (h : Json) : Json :=
  if !TaxKernel.K.«medicalCareCosts».has h then pj else
  let v := medicalCard pj h
  (pj.setObjVal! TaxKernel.K.«benefits».name (Json.num { mantissa := pence pj "benefits" + v * 100, exponent := 2 })).setObjVal! TaxKernel.K.«benefitsAdded».name
    (Json.mkObj [("medicalCard", toJson v), ("statute", Json.str "Health Act 1970 s. 45; HSE income guidelines")])

/-! ## Assembly -/
def unlessF (f : Family) (p : CanonGlobal → Bool) (alt : List String → CanonGlobal → List Charge → List Charge) : Family :=
  { f with run := fun args g prev => if p g then alt args g prev else f.run args g prev }
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem unlessF_off (f : Family) (p : CanonGlobal → Bool)
    (alt : List String → CanonGlobal → List Charge → List Charge) (args : List String) (g : CanonGlobal)
    (prev : List Charge) (h : p g = false) : (unlessF f p alt).run args g prev = f.run args g prev := by
  simp [unlessF, h]

def overrideF (f : Family) : Family :=
  if f.id == some IeGlobal.FamilyIds.fam1200CorporationTax then
    unlessF f ctOverride (fun args g prev =>
      if TaxKernel.K.«section110Company».bool (coJ g) then [s110Charge g]
      else (f.run args (ctG g) prev).map (fun c => { c with statute := c.statute ++ "; TCA 1997 s. 291A (80 % cap)" }))
  else f

def extraFamily (Y : Yr) : Family :=
  { name := "optional inputs (PRSA)", covers := [],
    run := fun args g _ => if g.entity == .company then [] else prsaCharges Y args g }

def wrap (Y : Yr) (m : GlobalModel) : GlobalModel :=
  { m with pit := fun args c => withBenefits (m.pit args c) c.raw,
           families := m.families.map overrideF ++ [extraFamily Y]
           unsupported := fun args g => m.unsupported args g ++
             (if ((TaxKernel.K.«adults».arr (hh g)).toList).any (fun a => TaxKernel.K.«employerPrsaContribution».int a > 0) then
               ["Taxable employer PRSA excess: employee Class A uses the final weekly payroll (Revenue Pensions Manual ch.24 Example6; SWCA13). The annual interface supplies equal weekly other pay and a December final return unless employerPrsaFinalPayrollWeekCents and employerPrsaFinalPayrollMonth declare actual facts. Employer Class A PRSI uses the same final weekly payroll profile (equal weekly other pay and December final return unless employerPrsaFinalPayrollWeekCents or employerPrsaFinalPayrollMonth declare actual facts). Monthly/other pay periods and earlier cessation need their actual period calculation. Director/Class J/age eligibility retains the original rules. The prior-year emoluments exception requires facts outside the ordinary-year cap. terminationPaymentOtherEmployer=true identifies severance paid by another employer; it remains taxable but does not increase this contributor's limit. employerPrsaSameEmployerEmoluments can state actual taxable emoluments from the contributing employer when there are several payers; it excludes the PRSA excess itself."] else []) }

def y25 : Yr := { y := 2025, pit := lineOf IeGlobal.model }
def y26 : Yr := { y := 2026, pit := lineOf IeGlobal.Y2026.model }
def model25 : GlobalModel := wrap y25 IeGlobal.model
def model26 : GlobalModel := wrap y26 IeGlobal.Y2026.model
def dated : DatedModel := { base := model25, years := [model26] }

end IeGlobal.Cover


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : IeGlobal.Cover.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : IeGlobal.Cover.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : IeGlobal.Cover.bp 10000 1 = 1 := by decide
-- B1 helper tests: end
