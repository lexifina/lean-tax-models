import MlGlobal.Sub
import R4Common
import TaxKernel.Global2
import TaxKernel.Keys

/-! # Mali: the two contributions of Ordonnance n° 2025-007/PT-RM du 7 février 2025 (2025 fix ML 2025-FIX-1, builder B8)

Reviewer R7 erratum 'ml pit, 1, 2, 4 (2025-model gaps)' (JO 2025-03 pp. 90-91, research/src/ml/r7/jo/mali-jo-2025-03.full.txt):

* chapter I, arts. 1-9: the **Contribution spéciale de Solidarité** (CSS), "assise sur le chiffre d'affaires hors taxe
  réalisé par les entreprises relevant de l'impôt sur les bénéfices industriels et commerciaux ou de l'impôt sur les
  sociétés" (art. 2), "Le taux ... est fixé à 0,5%" (art. 4); chargeable as VAT is (art. 5), so on the turnover from
  7.2.2025: an annual turnover is taken evenly over the year (328/365 of 2025); art. 6 makes it deductible for IBIC/IS:
  the profit input is profit before tax per the accounts, so it is taken as already net of the CSS (as for the patente);
* chapter II, arts. 10-17: the **Contribution spéciale sur la consommation des boissons alcoolisées**, "à la charge du
  consommateur" (art. 11), base "le volume en litres" (art. 16), art. 17 tariffs: local drinks above 6° up to 15°
  1 000 F CFA per litre, above 15° 3 000; imported (HS 2203, 2204, 2205, 2208) above 6° up to 15° 2 000, above 15°
  6 000 (HS 2207 only). Drinks of 6° or less pay nothing. The kernel's ExciseRule reads the litres, strength and origin of each
  basket line (`imported`, else local) and takes 328/365 of an undated 2025 line.

Neither is in the CGI; the ordinance (published in the JO of 7.2.2025) sets no other date. No 2025-26 act amends it
(reviewer R7's complete JO 2025-26 screen). Both apply in full from 2026 (`cssDays`, `validFrom`), none before 2025. -/

namespace MlGlobal
open TaxKernel TaxKernel.Global

/-- The ordinance's date: signature and JO issue of 7.2.2025. -/
-- L057 D5: the day as a typed value (table bounds); its text below for the input-date tests
def ord2025_007Day : TaxKernel.Global.CalDay := TaxKernel.Global.CalDay.ymd 2025 2 7
def ord2025_007 : String := ord2025_007Day.iso

/-- Days of `year` on which the CSS is due: 0 before 2025, 328 in 2025, the whole year from 2026. -/
def cssDays (year : Nat) : Nat := daysInYear year - startDay year ord2025_007

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cssDays 2024 == 0
#guard cssDays 2025 == 328
#guard cssDays 2026 == 365

def cssName : String := "Contribution spéciale de Solidarité (0,5 % of turnover excluding tax)"

def cssStatute : String :=
  "Ordonnance n° 2025-007/PT-RM du 7.2.2025 (JO 2025-03 pp. 90-91) arts. 1-5: 0,5 % of the turnover excluding tax of every enterprise liable to IBIC or IS, from 7.2.2025; art. 6: deductible for IBIC/IS (the profit input is taken as after it, as for the patente)"

/-- 0,5 % of the year's turnover from 7.2.2025 (an annual turnover spread evenly over the year). -/
def cssCharges (year : Nat) (co : Company) : List Charge :=
  let d := cssDays year
  let n := daysInYear year
  if d == 0 || co.turnover ≤ 0 then [] else
  [charge .salesTax cssName co.turnover (fun b => scaleDays b d n) (fun b => divR .down (b * 50) 10000)
    (statute := cssStatute ++ (if d == n then "" else s!"; {d}/{n} of the year's turnover"))]

def cssDate? (value : Lean.Json) (year : Nat) : Option String := do
  let date ← value.getStr?.toOption
  let (givenYear, _, _) ← isoYmd? date
  if givenYear == year && (date.splitOn "-").map String.length == [4, 2, 2] then some date else none

def cssAssessment (input : CanonGlobal) : Except String (List Charge) := do
  if input.entity != .company then return []
  let firm := (TaxKernel.K.«company».propVal input.raw).getD Lean.Json.null
  let year := (lineWhen none input).eventYear
  match TaxKernel.K.«turnoverPeriodStart».propVal firm, TaxKernel.K.«turnoverPeriodEnd».propVal firm with
  | none, none =>
    let annualYear := ((TaxKernel.K.«year».propVal input.raw).bind fun value => value.getNat?.toOption).getD year
    if annualYear != year && input.company.turnover > 0 then throw "annual turnover belongs to a different year"
    return cssCharges year input.company
  | some first, some last =>
    let some start := cssDate? first year | throw "invalid turnover period start or wrong event year"
    let some finish := cssDate? last year | throw "invalid turnover period end or wrong event year"
    if start > finish then throw "turnover period ends before it starts"
    let some amount := (TaxKernel.K.«turnover».propVal firm).bind (fun value => value.getNat?.toOption)
      | throw "period turnover excluding tax must be a nonnegative whole XOF amount"
    if amount == 0 then return []
    if finish < ord2025_007 then throw "turnover precedes the signed instrument; no assessment under that instrument"
    if start < ord2025_007 then throw "turnover at the statutory tax points from 7 February is not separately valued"
    return [charge .salesTax cssName amount id (fun base => divR .down (base * 50) 10000) (statute := cssStatute)]
  | _, _ => throw "both turnover period boundaries are required"

def cssNotes (input : CanonGlobal) : List String :=
  match cssAssessment input with
  | .error reason => ["Ord. 2025-007 arts. 2–5: CSS not computed: " ++ reason]
  | .ok _ => []

def css : Family :=
  { name := "5112 Contribution spéciale de Solidarité", covers := [.salesTax],
    run := fun _ input _ => (cssAssessment input).toOption.getD [] }

def cssT (y : Nat) : CanonGlobal :=
  { id := "c", year := y, entity := .company, household := { id := "c" },
    company := { turnover := 365000000, profit := 10000000 } }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (css.run [] (cssT 2025) []).map (·.due) == [1640000]
#guard (css.run [] (cssT 2026) []).map (·.due) == [1825000]
#guard (css.run [] (cssT 2024) []).map (·.due) == []
#guard (css.run [] { cssT 2025 with entity := .household } []).map (·.due) == []

def alcName : String := "Contribution spéciale sur la consommation des boissons alcoolisées"

def alcStatute (s : String) : String :=
  "Ordonnance n° 2025-007/PT-RM du 7.2.2025 (JO 2025-03 p. 91) arts. 10-17, from 7.2.2025: " ++ s

def alcRules : List ExciseRule :=
  [Good.beer, Good.wine, Good.spirits].flatMap fun gd =>
    [{ good := gd, name := alcName, perUnitNum := 1000, minAbvBp := 600, maxAbvBp := 1500, imported := some false,
       validFrom := some ord2025_007Day, statute := alcStatute "local drinks above 6° up to 15°, 1 000 F CFA per litre" },
     { good := gd, name := alcName, perUnitNum := 3000, minAbvBp := 1500, imported := some false,
       validFrom := some ord2025_007Day, statute := alcStatute "local drinks above 15°, 3 000 F CFA per litre" },
     { good := gd, name := alcName, perUnitNum := 2000, minAbvBp := 600, maxAbvBp := 1500, imported := some true,
       validFrom := some ord2025_007Day, statute := alcStatute "imported drinks (HS 2203, 2204, 2205, 2208) above 6° up to 15°, 2 000 F CFA per litre" },
     { good := gd, name := alcName, perUnitNum := 6000, minAbvBp := 1500, imported := some true,
       validFrom := some ord2025_007Day, statute := alcStatute "imported drinks above 15°, 6 000 F CFA per litre" }]

def volumeBasketFacts (year : Nat) (spend : Spend) (extra : SpendX) (customs : CustomsX) : Except String (Option SpendX) := do
  if cssDays year == 0 || ![Good.beer, Good.wine, Good.spirits].contains spend.good then return none
  if !extra.date.text.isEmpty then
    let some (eventYear, _, _) := isoYmd? extra.date.text | throw "invalid release date"
    if eventYear != year || (extra.date.text.splitOn "-").map String.length != [4, 2, 2] then throw "release date outside the rule year or invalid"
    if extra.date.text < ord2025_007 then return none
  if MlGlobal.MlSub.ofText extra.sub == MlGlobal.MlSub.«medicinalAlcohol» || MlGlobal.MlSub.ofText extra.sub == MlGlobal.MlSub.«warehousedForReexport» then return none
  let localOrigin := customs.origin == TaxKernel.Global.OriginIn.domestic || customs.origin == (TaxKernel.Global.OriginIn.code TaxKernel.Global.Iso3166.ML)
  if extra.imported && localOrigin then throw "domestic origin and import both stated; release not determined"
  let imported := extra.imported || (!(customs.origin == TaxKernel.Global.OriginIn.absent) && !localOrigin)
  if MlGlobal.MlSub.ofText extra.sub == MlGlobal.MlSub.«domesticAlcoholForExport» then
    if imported then throw "export of local manufacture inconsistent with import facts"
    return none
  if MlGlobal.MlSub.ofText extra.sub == MlGlobal.MlSub.«importedAlcoholForProduction» then
    if !imported then throw "imported production input without import facts"
    return none
  if spend.quantity ≤ 0 || spend.abvBp ≤ 0 || spend.abvBp > 10000 then throw "missing or invalid volume or alcoholic strength"
  if spend.abvBp ≤ 600 then return none
  if imported then
    let some tariff := customs.hsRaw.code? | throw "missing or invalid import tariff heading"
    if tariff.length < 4 then throw "import tariff heading too broad"
    let heading := (tariff.take 4).toString
    let listed := if spend.abvBp ≤ 1500 then ["2203", "2204", "2205", "2208"].contains heading else heading == "2207"
    if !listed then throw "no article 17 import tariff for the stated heading and strength"
  return some { extra with imported := imported }

def volumeCharges (input : CanonGlobal) : List Charge :=
  (consumptionC input).flatMap fun (spend, extra, customs) =>
    match volumeBasketFacts input.year spend extra customs with
    | .ok (some facts) => (alcRules.filter (fun rule => rule.appliesTo input.year spend facts)).map (fun rule => rule.toCharge input.year spend facts)
    | _ => []

def alcohol : Family :=
  { (exciseRuleFamily alcName alcRules) with run := fun _ input _ => volumeCharges input }

def alcNotes (input : CanonGlobal) : List String :=
  ((consumptionC input).filterMap fun (spend, extra, customs) =>
    match volumeBasketFacts input.year spend extra customs with
    | .error reason => some (alcName ++ " (Ord. 2025-007 arts. 13–17): " ++ reason ++ "; volume contribution not computed")
    | .ok _ => none).eraseDups

def alcT (y : Nat) : CanonGlobal :=
  { id := "h", year := y, household := { id := "h" },
    consumption := [{ good := .spirits, amount := 100000, quantity := 10000, abvBp := 4000 },
                    { good := .beer, amount := 50000, quantity := 50000, abvBp := 500 },
                    { good := .wine, amount := 30000, quantity := 3650, abvBp := 1200 },
                    { good := .beer, amount := 20000, quantity := 10000, abvBp := 800 }],
    raw := (Lean.Json.parse "{\"consumption\": [{\"good\": \"spirits\", \"imported\": true, \"hs\": \"2207\"}, {\"good\": \"beer\"}, {\"good\": \"wine\"}, {\"good\": \"beer\"}]}").toOption.getD Lean.Json.null }
-- 2026: imported spirits 10 l x 6 000; beer 5 % vol pays nothing; local wine 3,65 l x 1 000; local beer 8 % 10 l x 1 000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (alcohol.run [] (alcT 2026) []).map (·.due) == [60000, 3650, 10000]
-- 2025: 328/365 of each undated annual line
#guard (alcohol.run [] (alcT 2025) []).map (·.due) == [53916, 3280, 8986]
#guard (alcohol.run [] (alcT 2024) []).map (·.due) == []
#guard alcNotes (alcT 2025) == []
#guard (alcNotes { alcT 2025 with consumption := [{ good := .beer, amount := 1000 }] }).length == 1
#guard alcNotes { alcT 2024 with consumption := [{ good := .beer, amount := 1000 }] } == []

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D15 2026-12-12): every charge of an assessed CSS carries the CSS name (the 2026 plan's vacuity
theorem reads this). -/
theorem cssAssessment_tax (g : CanonGlobal) (cs : List Charge) (h : cssAssessment g = .ok cs) :
    ∀ c ∈ cs, c.tax = cssName := by
  unfold cssAssessment at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals (try simp only [Except.ok.injEq, reduceCtorEq] at h)
  all_goals (try subst h)
  all_goals (intro c hc)
  all_goals (try simp only [cssCharges] at hc)
  all_goals (repeat' split at hc)
  all_goals (try simp only [List.mem_cons, List.not_mem_nil, or_false] at hc)
  all_goals (subst hc; rfl)

end MlGlobal
