import IlGlobal.Y2026.Model
import TaxKernel.Global2

/-!
# Israel: optional statutory inputs (absent by default)

A line without these keys computes exactly as before: the corporate family runs on the unchanged entity and the added
family books nothing.

* **Income Tax Ordinance s. 3 (e3) and s. 9 (16a)**: an employer's deposit to a study fund (`studyFundEmployer` on an
  adult) is not income up to 7.5 % of the salary, the salary counted up to 188,544 a year (15,712 a month); the excess
  is salary. Gains in the fund on deposits within the ceiling are exempt after six years.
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
def extra (pit : List String → Canon → Json) (args : List String) (g : CanonGlobal) : List Charge :=
  wageCharge pit args g ((adultsJ g).zipIdx.map fun (a, i) => (i, excess a)) "Income tax: study fund deposit above the ceiling"
    "Income Tax Ordinance s. 3 (e), s. 9 (16a) (7.5 % of salary up to 15,712 a month); rates: 1.x model" 

/-- ITO s. 3(e), NI Law s. 344(a): where an ordinary working-age
employee has no cash wage, the employer's entire study-fund payment is
employment income. The salary-dependent ceiling and other insurance
categories remain outside this additional calculation. Annual inputs are
assumed to represent twelve equal monthly payments. -/
def studySocialAdds (c : Canon) : List (Nat × Int) :=
  ((arrField c.raw "adults").toList.zipIdx).map fun (a, i) =>
    let age := ((c.adults[i]?).map (·.age)).getD 0
    (i, if age >= 18 && age < 60 && intField a "wages" == 0
      then pos (intField a "studyFundEmployer") else 0)

/-- Preserve the original income tax; replace only its insurance fields with
the dated PIT calculation on wages including the covered employer payment. -/
def studySocialPit (m : GlobalModel) (args : List String) (c : Canon) : Json :=
  let base := m.pit args c
  let adds := studySocialAdds c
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
  let adds := studySocialAdds g.household
  if g.companyOnly || (m.year != "2025" && m.year != "2026") || adds.all (·.2 == 0) then [] else
  match m.families.find? (fun f => f.name == "2200 national insurance (employer)") with
  | none => []
  | some f =>
    let raised := adds.foldl (fun acc (i, d) => withWages acc i d) g.household
    let due := fun (h : CanonGlobal) => sumInts (((f.run args h []).filter (fun t => t.oecd == .sscEmployer)).map (·.due))
    let delta := due { g with household := raised } - due g
    if delta == 0 then [] else
      [flatCharge .sscEmployer "Employer national insurance on taxable study-fund payment" delta
        (event := "study fund") (level := .social) (bearer := .employer)
        (statute := "Income Tax Ordinance s. 3(e); National Insurance Law s. 344(a), Schedule X")]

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
  if ni < 0 || health < 0 || ni + health != aggregate then legacyCharges j else
    (legacyCharges j).filter (fun c => c.oecd != .sscEmployee) ++
    [flatCharge .sscEmployee "דמי ביטוח לאומי – חלק העובד" ni (level := .social)
      (statute := "National Insurance Law ss. 337(a)(1), 342(c)(1), Schedule 10 temporary 2025-2026; NII employee rate table, tax year " ++ year),
     flatCharge .sscEmployee "דמי ביטוח בריאות – חלק העובד" health (level := .social)
      (statute := "National Health Insurance Law s. 14; NII employee rate table, tax year " ++ year)]

def withCover (m : GlobalModel) : GlobalModel :=
  { m with pit := studySocialPit m,
           pitCharges := citedPitCharges m.year,
           families := m.families.map wrap ++ [family m],
           unsupported := fun args g => m.unsupported args g ++
             (if g.companyOnly then [] else
              if ((arrField g.household.raw "adults").toList.zipIdx).any (fun (a, i) =>
                   intField a "studyFundEmployer" > 0 &&
                   (intField a "wages" != 0 || ((g.household.adults[i]?).map (·.age)).getD 0 < 18 ||
                    ((g.household.adults[i]?).map (·.age)).getD 0 >= 60))
              then ["Insurance on study-fund payments with cash wages or other insured age categories is not modelled"] else []) }

def dated : DatedModel := { IlGlobal.dated with base := withCover IlGlobal.dated.base, years := IlGlobal.dated.years.map withCover }

#guard excess (Json.mkObj [("wages", (200000 : Nat)), ("studyFundEmployer", (14141 : Nat))]) == 0

end IlGlobal.Cover
