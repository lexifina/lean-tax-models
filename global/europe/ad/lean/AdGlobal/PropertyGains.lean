import AdGlobal.SavingsRecords
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! Ordinary direct AD property disposals, national2025/2026. IRPF27bis and
additional9: documented acquisition value plus eligible additions less tax-deducted
depreciation; positive gain, actual anniversary dates and dated holding coefficients.
The16April2025 transition is expressly published in the government's2025IRPF guide.
Exact gain/surcharge cents remain separate from original nominal realised resources.
Sources, original words, years and scope: owners/AD/PROPERTY_GAINS_REVIEW.md. -/
namespace AdGlobal.PropertyGains
open Lean TaxKernel TaxKernel.Global

structure CivilDate where
  year : Nat
  month : Nat
  day : Nat
  deriving Inhabited

def dateValue (d : CivilDate) : Nat := d.year * 10000 + d.month * 100 + d.day

def dateOf (s : String) : Option CivilDate :=
  match s.splitOn "-" with
  | [ys,ms,ds] =>
    if ys.length != 4 || ms.length != 2 || ds.length != 2 then none else
    match ys.toNat?, ms.toNat?, ds.toNat? with
    | some y, some m, some d =>
      if 1 <= y && 1 <= m && m <= 12 && 1 <= d && d <= daysInMonth y m
      then some { year := y, month := m, day := d } else none
    | _,_,_ => none
  | _ => none

def saleDate (g : CanonGlobal) (j : Json) : Option CivilDate :=
  dateOf (TaxKernel.K.«date».str j (TaxKernel.K.«date».str g.raw))

def datesKnown (g : CanonGlobal) (j : Json) : Bool :=
  match dateOf (TaxKernel.K.«acquired».str j), saleDate g j with
  | some a, some d =>
    d.year == g.year && dateValue a <= dateValue d && !(a.month == 2 && a.day == 29)
  | _,_ => false

def afterYears (a d : CivilDate) (n : Nat) : Bool :=
  dateValue d > (a.year + n) * 10000 + a.month * 100 + a.day

def beforeYears (a d : CivilDate) (n : Nat) : Bool :=
  dateValue d < (a.year + n) * 10000 + a.month * 100 + a.day

def newPeriod (d : CivilDate) : Bool := dateValue d >= 20250416

/-- Old27bis:80/60/40/20/10% after5/6/7/8/9years; current:80/60/40/20%
after6/7/8/9years. Strictlymorethan10years excluded; exact10years retained. -/
def coefficient (a d : CivilDate) : Int :=
  if afterYears a d 10 then 0 else
  if newPeriod d then
    if afterYears a d 9 then 20 else if afterYears a d 8 then 40 else
    if afterYears a d 7 then 60 else if afterYears a d 6 then 80 else 100
  else
    if afterYears a d 9 then 10 else if afterYears a d 8 then 20 else
    if afterYears a d 7 then 40 else if afterYears a d 6 then 60 else
    if afterYears a d 5 then 80 else 100

/-- Additional9: pre16April2025 less-than2years5%; later less-than2years10%,
atleast2butless-than5years5%. No surcharge at the upper anniversary. -/
def surchargeRate (a d : CivilDate) : Int :=
  if newPeriod d then
    if beforeYears a d 2 then 10 else if beforeYears a d 5 then 5 else 0
  else if beforeYears a d 2 then 5 else 0

def optionalWhole (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .error _ => true
  | _ => AdTax.relativeWhole j k true

def ordinaryPlace (j : Json) : Bool :=
  SavingsRecords.optionalBool j "foreign" && !TaxKernel.K.«foreign».bool j &&
  (match j.getObjVal? TaxKernel.K.«country».name with
   | .error _ => true
   | .ok (.str s) => s == "AD"
   | _ => false)

def ordinaryClass (j : Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«adPropertyGainClass».name with
  | .error _ => true
  | .ok (.str s) => s == "ordinary"
  | _ => false

/-- Existing disposal facts retain their meaning; the ordinary purchase/sale path
does not decide connected valuation or gift/inheritance/charity treatment. -/
def nativeFactsKnown (j : Json) : Bool :=
  ["buyerConnected", "donatedToCharity"].all (SavingsRecords.optionalBool j) &&
  !TaxKernel.K.«buyerConnected».bool j && !TaxKernel.K.«donatedToCharity».bool j &&
  (match j.getObjVal? TaxKernel.K.«acquiredBy».name with
   | .error _ => true
   | .ok (.str s) => s == "" || s == "purchase"
   | _ => false)

def basis (x : Disposal) (j : Json) : Int :=
  x.cost + TaxKernel.K.«adPropertyCapitalAdditions».int j - TaxKernel.K.«adPropertyTaxDepreciation».int j

def realValue (x : Disposal) (j : Json) : Int := TaxKernel.K.«adPropertyRealValue».int j x.proceeds

def known (g : CanonGlobal) (c : Canon) (x : Disposal) (j : Json) : Bool :=
  x.kind.isRealEstate && ordinaryPlace j && ordinaryClass j && nativeFactsKnown j && datesKnown g j &&
  FamilyReceipts.personKnown c j && SavingsRecords.resident c j &&
  AdTax.relativeWhole j "proceeds" true && AdTax.relativeWhole j "cost" true &&
  ["costs", "indexBp", "adPropertyCapitalAdditions", "adPropertyTaxDepreciation", "adPropertyRealValue"].all (optionalWhole j) &&
  x.costs == 0 && x.indexBp == 10000 && basis x j >= 0

def items (g : CanonGlobal) : List (Disposal × Json) :=
  g.disposals.zipIdx.map fun (x,i) => (x, (TaxKernel.K.«disposals».arr g.raw).getD i Json.null)

def amounts (g : CanonGlobal) (c : Canon) (x : Disposal) (j : Json) : Int × Int :=
  if !known g c x j then (0,0) else
  let a := (dateOf (TaxKernel.K.«acquired».str j)).getD default
  let d := (saleDate g j).getD default
  let gain := pos (realValue x j - basis x j)
  (gain * coefficient a d, gain * surchargeRate a d)

def route (m : GlobalModel) (g : CanonGlobal) : Canon :=
  let c := m.route g
  if !SavingsRecords.current g || g.entity == .company || g.disposals.isEmpty then c else
  let projected := c.adults.zipIdx.map fun (_,i) =>
    let xs := (items g).filter fun (x,_) => x.person == i
    Json.mkObj [("gainC", toJson (isum (xs.map fun (x,j) => (amounts g c x j).1))),
      ("surchargeC", toJson (isum (xs.map fun (x,j) => (amounts g c x j).2)))]
  { c with raw := c.raw.setObjVal! TaxKernel.K.«_adPropertyGainsC».name (Json.arr projected.toArray) }

def unknown (m : GlobalModel) (g : CanonGlobal) : List String :=
  if !SavingsRecords.current g || g.entity == .company then [] else
  let c := m.route g
  (items g).zipIdx.flatMap fun ((x,j),i) =>
    if !x.kind.isRealEstate then
      [s!"1100 IRPF disposal {i+1}: this asset class is not computed"]
    else if !known g c x j then
      [s!"1100 IRPF property disposal {i+1}: location/class, valuation, recipient/residence, dates or costs unresolved; not computed. Gift/reinvestment/rights/business/foreign classes and29February acquisition anniversaries need separate treatment"]
    else
      [s!"IRPF property disposal {i+1}: nominal realised resources retained; statutory gain uses declared eligible basis facts. Advance payments and differential settlement are not computed"]

def model (m : GlobalModel) : GlobalModel :=
  { m with
    route := route m
    unsupported := fun args g =>
      (if SavingsRecords.current g && g.entity != .company then
        (m.unsupported args g).filter fun s =>
          !s.startsWith "1100 Gains of individuals on shares and property (disposals): not modelled"
       else m.unsupported args g) ++ unknown m g }

def dated (d : DatedModel) : DatedModel :=
  { base := model d.base, years := d.years.map model }
end AdGlobal.PropertyGains
