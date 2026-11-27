import TrGlobal.Model
import TrGlobal.Y2026.Model
import TrGlobal.Cover
import TrGlobal.CxeConcepts
import TrGlobal.HouseholdConcepts
import TaxKernel.Global2

/-!
# TR: statutory corrections to the household and company lines (cover/MF, cover/MF2), 2025 and the 2026 key

* Self-employed contributions (MF2): a self-employed person insured under 5510 sayılı Kanun md. 4/1-b pays long-term (malullük, yaşlılık, ölüm) insurance, general health insurance and short-term insurance premiums on an earnings base he declares between the lower and the upper limit (md. 80, 81, 82); the lower limit, the monthly minimum wage, is the compulsory minimum, taken here. Rates: 20 % (21 % from 2026, 7566 sayılı Kanun md. 23) + 12.5 % + 2.25 %, less the 5 points the Treasury pays for insured persons who pay on time (md. 81 (ı)). 2025: minimum wage TRY 26,005.50, 29.75 %: TRY 7,736.64 a month; 2026: TRY 33,030.00, 30.75 %: TRY 10,156.73 a month (SGK, bağımsız çalışanların prim tutarları 2026). Charged to an adult with self-employment income and no wages (with employment the 4/1-a insurance comes first, md. 53).

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace TrGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : Canon) (i : Nat) (d : Int) : Canon :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := arrField c.raw "adults"
                  if i < as.size then c.raw.setObjVal! "adults" (Json.arr (as.modify i fun a => a.setObjVal! "wages" (toJson (intField a "wages" + d)))) else c.raw }

/-- An adult's self-employment income raised by `d` (for models whose PIT taxes it at the scale). -/
def addSE (c : Canon) (i : Nat) (d : Int) : Canon :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with selfEmployment := a.selfEmployment + d } else a),
           raw := let as := arrField c.raw "adults"
                  if i < as.size then c.raw.setObjVal! "adults" (Json.arr (as.modify i fun a => a.setObjVal! "selfEmployment" (toJson (intField a "selfEmployment" + d)))) else c.raw }

/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with
`prev` alone: the amounts taxed at the scale on top of the income already there. -/
def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (fld : String) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let add := fun (c : Canon) (p : Nat × Int) => if fld == "selfEmployment" then addSE c p.1 p.2 else addWages c p.1 p.2
  let c0 := prev.foldl add (m.route g)
  jsonIncomeTax (m.pit args (adds.foldl add c0)) - jsonIncomeTax (m.pit args c0)

/-- A household total split between the adults as the kernel splits investment income (half each for a couple). -/
def split (g : CanonGlobal) (x : Int) : List (Nat × Int) :=
  if 2 ≤ g.household.adults.length then [(0, half1 (pos x)), (1, half2 (pos x))] else [(0, pos x)]

/-- Each adult's self-employment income. -/
def seOf (g : CanonGlobal) : List (Nat × Int) := g.household.adults.zipIdx.map fun (a, i) => (i, pos a.selfEmployment)

/-- Who pays a household aggregate (`incomePayers.<k>.payer`: bank, company, government, fund, individual, other;
"" when not given). -/
def payerOf (g : CanonGlobal) (k : String) : String :=
  match g.raw.getObjVal? "incomePayers" with
  | .ok o => (match o.getObjVal? k with
      | .ok f => (match f.getObjVal? "payer" with | .ok (.str s) => s | _ => "")
      | _ => "")
  | _ => ""

/-- The aggregate is paid by someone other than a bank or the government (a company, an individual, a fund). -/
def otherPayer (g : CanonGlobal) (k : String) : Bool :=
  let p := payerOf g k
  p == "company" || p == "individual" || p == "fund" || p == "other"

/-- The year's own family of that name run on a household aggregate as one more `incomes` record of the kind: the
charges of that record (rates, bands and dates as the family applies them), booked under `event`. -/
def viaRecord (m : GlobalModel) (args : List String) (g : CanonGlobal) (name : String) (k : IncomeKind) (x : Int)
    (event : String) : List Charge :=
  if x ≤ 0 then [] else
  match m.families.find? (·.name == name) with
  | none => []
  | some f =>
    let n := g.incomes.length
    let g' : CanonGlobal := { g with incomes := g.incomes ++ [{ kind := k, amount := x }] }
    let ev := s!"income {n + 1}"
    ((f.run args g' []).filter (fun c => c.event == ev || c.event.startsWith (ev ++ " "))).map fun c => { c with event := event }

def standaloneDomesticDividendGross (g : CanonGlobal) : Int :=
  let h := g.household
  let items := incomeItems g .dividend
  match h.adults, TrGlobal.Cover.adultsJ g with
  | [adult], [facts] =>
    if boolField facts "resident" && adult.wages == 0 && adult.selfEmployment == 0 && adult.pension == 0 &&
        h.interest == 0 && h.rentalIncome == 0 && h.capitalGains == 0 && h.charitable == 0 &&
        h.pensionContributions == 0 && g.incomes.all (·.kind == .dividend) &&
        items.all (fun item => !item.foreign && strField item.facts "payer" == "company" &&
          boolField item.facts "payerResident") then
      isum (items.map (·.amount))
    else 0
  | _, _ => 0

/-- GVK 22(3): half of dividends from an explicitly resident corporate payer is taxable. -/
def domesticDividendCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  let p := (g.raw.getObjValD "incomePayers").getObjValD "dividends"
  let limit := if m.year == "2026" then 400000 else 330000
  if g.household.dividends == 0 then
    let gross := standaloneDomesticDividendGross g
    if gross ≤ 2 * limit then [] else
    let taxable := gross * TrTax.KR / 2
    let tax := if m.year == "2026" then TrGlobal.Y2026.Pit.genT26 taxable else TrTax.genT taxable
    [flatCharge .pit "Gelir vergisi: kâr payı" (TrTax.toTL tax) (base := gross)
      (statute := "GVK arts. 22(3), 75(2)(1)-(3), 85, 86(1)(c), 103; annual assessment before withholding credit")]
  else if pos g.household.dividends / 2 ≤ limit || payerOf g "dividends" != "company" || !boolField p "payerResident" false then [] else
  [flatCharge .pit "Gelir vergisi: kâr payı"
    (stackedFrom m args g "selfEmployment" [] (split g (pos g.household.dividends / 2)))
    (base := pos g.household.dividends)
    (statute := "GVK 193 md. 22(3), 75(1)-(3), 103: resident corporate dividends half taxable, assessed at the income tariff; withholding is creditable")]

def standaloneOrdinaryLoanInterestNet (g : CanonGlobal) : Option Int :=
  let h := g.household
  let items := incomeItems g .interest
  match h.adults, TrGlobal.Cover.adultsJ g with
  | [adult], [facts] =>
    if boolField facts "resident" && adult.wages == 0 && adult.selfEmployment == 0 && adult.pension == 0 &&
        intField facts "employerHousingValue" == 0 && h.interest == 0 && h.dividends == 0 &&
        h.rentalIncome == 0 && h.capitalGains == 0 && h.charitable == 0 && h.pensionContributions == 0 &&
        !items.isEmpty && g.incomes.all (fun item => item.kind == .interest && item.person == 0 &&
          item.withheld == 0 && decide (0 ≤ item.amount)) &&
        items.all (fun item => !item.foreign && strField item.facts "payer" == "company" &&
          boolField item.facts "payerResident" && strField item.facts "instrument" == "loan" &&
          boolField item.facts "outsideBusinessActivity") then
      some (pos (isum (items.map (·.amount)) -
        isum (items.map (fun item => pos (intField item.facts "article78CollectionCosts")))))
    else none
  | _, _ => none

/-- Ordinary receivable interest outside business activity (GVK 193 arts. 75(6), 78(2)-(3), 85, 86(1)(d), 103).
The annual declaration limit per resident person is 18,000 TRY in 2025 (GVGT 329 art. 3(2)(i):
"tevkifata ve istisnaya konu olmayan menkul ve gayrimenkul sermaye iratlarına ilişkin beyanname verme sınırı 18.000 TL")
and 22,000 TRY in 2026 (GVGT 332 art. 3(2)(i): same operative words, "22.000 TL").
Only an explicitly identified ordinary resident-company loan outside a business activity is selected.
The separate bond and deposit categories of GVK art. 75(5),(7) are not assigned this art. 75(6) rule. Eligible collection costs/taxes
under art. 78 are an input amount, default zero. Other non-withheld income in the art. 86(1)(d) aggregate is not
assessed here, so a person below the interest-only limit may require separate assessment. The record route is limited
to standalone personal income of one resident recipient without withholding. -/
def ordinaryLoanInterestCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  let p := (g.raw.getObjValD "incomePayers").getObjValD "interest"
  let instrument := strField p "instrument"
  let gross := pos g.household.interest
  let costs := min gross (pos (intField p "article78CollectionCosts"))
  let net := gross - costs
  let limit := if m.year == "2026" then 22000 else 18000
  let assessable := (split g net).filter (fun pair => pair.2 > limit)
  let statute := if m.year == "2026" then
    "GVK 193 arts. 75(6), 78(2)-(3), 85, 86(1)(d), 103; GVGT 332 art. 3(2)(i): 2026 declaration limit 22,000 TRY per person, general tariff"
  else
    "GVK 193 arts. 75(6), 78(2)-(3), 85, 86(1)(d), 103; GVGT 329 art. 3(2)(i): 2025 declaration limit 18,000 TRY per person, general tariff"
  match standaloneOrdinaryLoanInterestNet g with
  | some net =>
    if net ≤ limit then [] else
      let taxable := net * TrTax.KR
      let tax := if m.year == "2026" then TrGlobal.Y2026.Pit.genT26 taxable else TrTax.genT taxable
      [flatCharge .pit "Income tax on ordinary loan interest" (TrTax.toTL tax) (base := net) (statute := statute)]
  | none =>
    if gross == 0 || payerOf g "interest" != "company" || !boolField p "payerResident" false ||
        !boolField p "recipientResident" true || !boolField p "outsideBusinessActivity" true ||
        instrument != "loan" || assessable.isEmpty then [] else
      [flatCharge .pit "Income tax on ordinary loan interest"
        (stackedFrom m args g "selfEmployment" [] assessable)
        (base := isum (assessable.map (·.2))) (statute := statute)]

/-- A positive household interest amount outside the explicitly classified ordinary-loan branch is unread.
GVK art. 75(5)-(7) names bond, receivable and deposit interest separately. -/
def interestUnsupported (g : CanonGlobal) : List String :=
  let p := (g.raw.getObjValD "incomePayers").getObjValD "interest"
  if g.companyOnly then [] else
  (if g.household.interest ≤ 0 ||
      (payerOf g "interest" == "company" && boolField p "payerResident" false &&
       boolField p "recipientResident" true && boolField p "outsideBusinessActivity" true &&
       strField p "instrument" == "loan") then [] else
    ["1100 investment interest: income class or payer/recipient conditions are not established for this country rule (GVK art. 75(5)-(7), 86)"]) ++
  (if (g.incomes.any (fun item => item.kind == .interest && decide (0 < item.amount))) &&
      (standaloneOrdinaryLoanInterestNet g).isNone then
    ["1100 interest records: the ordinary loan branch needs classified domestic income of one resident recipient, without withholding or other income (GVK arts. 75(6), 86)"] else [])

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  domesticDividendCharges m args g ++ ordinaryLoanInterestCharges m args g ++
  (if true then (h.adults.zipIdx.filterMap fun (a, i) => if 0 < a.selfEmployment ∧ a.wages ≤ 0 then some (flatCharge .sscSelf "4/1-b sigortalı primi (Bağ-Kur, alt sınır)" (if m.year == "2026" then 121881 else 92840) (event := s!"adult {i + 1}") (level := .social) (statute := "5510 sayılı Kanun md. 80, 81, 82 (alt sınır asgari ücret; %20 / 2026 %21 + %12,5 + %2,25, 5 puan Hazine): aylık 7.736,64 TL (2025), 10.156,73 TL (2026)") (base := pos a.selfEmployment)) else none) else [])

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [.sscSelf],
     run := fun args g _ => charges m args g ++ coCharges m args g }

/-- MF4: `incomes[]` records of the kinds no family of this model reads (rent) are the household's
aggregates for the income tax (the composer lands such income as aggregates for this model; a line given records directly
was taxed 0 on them). -/
def foldRecords (ks : List IncomeKind) (g : CanonGlobal) (c : Canon) : Canon :=
  let s (k : IncomeKind) : Int := if ks.contains k then isum ((g.incomes.filter (·.kind == k)).map (·.amount)) else 0
  let i := s .interest
  let d := s .dividend
  let r := s .rent
  if i == 0 && d == 0 && r == 0 then c else
  { c with interest := c.interest + i, dividends := c.dividends + d, rentalIncome := c.rentalIncome + r,
           raw := ((c.raw.setObjVal! "interest" (toJson (c.interest + i))).setObjVal! "dividends"
             (toJson (c.dividends + d))).setObjVal! "rentalIncome" (toJson (c.rentalIncome + r)) }

def employerHousingValues (c : Canon) : List Int :=
  (arrField c.raw "adults").toList.map (fun adult => pos (intField adult "employerHousingValue"))

def housingPit (m : GlobalModel) (args : List String) (c : Canon) : Json :=
  let values := employerHousingValues c
  if values.all (· == 0) then m.pit args c else
  if m.year == "2026" then (TrGlobal.Y2026.Pit.out26WithHousing c values).toJson
  else (TrTax.outWithHousing c values).toJson

def withMF (m : GlobalModel) : GlobalModel :=
  let assessed := { m with pit := housingPit m }
  { assessed with
    families := m.families ++ [family assessed]
    route := fun g => foldRecords [.rent] g (m.route g)
    unsupported := fun args g =>
      m.unsupported args g ++ interestUnsupported g ++
        (if !g.companyOnly && (employerHousingValues g.household).any (· > 0) then
          ["Employer housing: supplied taxable rental value under GVK arts. 61 and 63, spread evenly; art. 23(9) eligibility is not assessed. In-kind value excluded from social premiums under Law 5510 art. 80(1)(b), unlike a cash allowance under (c)."] else []) }

def householdConcepts (d : DatedModel) : DatedModel :=
  let remaining := fun (rules : List HouseholdConcepts.Rule) =>
    rules.filter (fun rule => rule.key != "employerHousingValue")
  HouseholdConcepts.wrapDated (remaining HouseholdConcepts.rules25) (remaining HouseholdConcepts.rules26)
    HouseholdConcepts.disp25 HouseholdConcepts.disp26 d

-- base: TrGlobal.Cover.dated
def before : DatedModel := TrGlobal.Cover.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end TrGlobal.MF
