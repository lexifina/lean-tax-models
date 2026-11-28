import TaxKernel.Global2
import DKTax.Household
import DkGlobal.Wealth

/-!
# DK: cross-border and time concepts (CXX; optional inputs, absent by default)

Concept keys of the input registry (`"by": "CXX"`, `"concept": true`), read on each adult of a household line:
`yearsResident` (tax years since the adult became resident, 0 = the year of arrival), `yearsNonResidentBefore`
(consecutive tax years of non-residence before that), `inboundRegimeElected` (the adult applied for a regime that
needs an application or a ruling), `daysOutsideCountry` and `wagesForWorkAbroad` (remuneration for employment
exercised abroad, not in `wages`), `taxResident` (false: taxed as a non-resident on the employment income) and
`departureDate` (the day the adult ceases to be resident; holdings in `assets[]` with `cost` and `stakeBp`). Each
rule below is the statute's; a line without these keys books nothing here, so
every output is byte-identical (cover/CXX/compat/dk.txt). The income tax effect is the 1.x income tax with the
adjusted wages less the 1.x income tax without (stacked), plus a flat-rate tax where the statute replaces the scale.

**Denmark.** Kildeskatteloven § 48 E-F (bekg. 2024-460): a person who becomes liable to tax and was not liable in
Denmark in the 10 years before the employment may choose to be taxed at 27 % of the cash pay, after the 8 %
arbejdsmarkedsbidrag (effective 32.84 %), the pay being left out of the taxable income, for at most 84 months, when the
key employee's guaranteed monthly pay meets the indexed minimum plus employee ATP (C.F.6.1.4:
“65.400 kr. i 2026 (78.000 kr. i 2025) + bidrag til ATP”). The model tests a full calendar year of cash salary.
Ligningsloven § 33 A: tax on
qualifying employment income abroad is reduced proportionally. For a declared resident, `section33AStatus` may be `ineligible`
(no relief under this section) or `privateFull` (the qualifying stay and permissible interruptions are established,
private employment, no Danish-work pay included and no treaty assigning the taxing right to Denmark). For a
fully liable resident whose only income is this salary, the latter gives full attribution, including when
two expressly unmarried residents have only separate wages and no shared income or deductions. If the other
resident's foreign salary is expressly ineligible, ordinary Danish tax remains due on that worker. A single
adult can declare `privateHalf` instead when the same private assignment qualifies but a treaty assigns Denmark
the right to tax the pay. For sole salary, stk. 3 then halves the attributable tax before the personal allowance.
A single
resident's ordinary pension and explicitly taxable cash gifts retain their share of progressive tax on combined personal income
when there are no ATP contributions or other deductions to allocate. With Danish wages as well, the
ordinary working-age calculation is available while the wage deduction is linear and no job deduction arises.
A single resident's nonnegative ordinary share income remains on its separate schedule when the salary is the only other income.
If the person's Danish liability is confirmed but no calculation applies, retain the ordinary pay before relief;
an annual count does not establish entitlement or quantify the relief. The older estimate for unresolved residence is not a determination.
-/

namespace DkGlobal.CxxConcepts
open TaxKernel TaxKernel.Global Lean

def optInt (j : Json) (ks : List String) : Option Int :=
  ks.findSome? fun k => match j.getObjVal? k with
    | .ok (.num n) => some (numToInt n)
    | _ => none
def optBool (j : Json) (ks : List String) : Option Bool :=
  ks.findSome? fun k => match j.getObjVal? k with
    | .ok (.bool b) => some b
    | _ => none
def optStr (j : Json) (ks : List String) : Option String :=
  ks.findSome? fun k => match j.getObjVal? k with
    | .ok (.str s) => some s
    | _ => none
def adultsJ (g : CanonGlobal) : List Json := (arrField g.household.raw "adults").toList
def mulBp (x bp : Int) : Int := (x * bp + 5000) / 10000

def withWages (c : Canon) (i : Nat) (d : Int) : Canon :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := arrField c.raw "adults"
                  if i < as.size then c.raw.setObjVal! "adults" (Json.arr (as.modify i fun a => a.setObjVal! "wages" (toJson (intField a "wages" + d)))) else c.raw }

/-- how a newcomer regime relieves the employment income -/
inductive Kind where
  | exempt   -- `part` is left out of the taxable wages
  | flat     -- `part` is taxed at `flatBp` instead of the scale
  deriving Inhabited, BEq

/-- a newcomer regime: applies in tax years `firstYear ≤ yearsResident < years`, after at least `minAbsent` years of
non-residence, for an arrival in `arrivalFrom..arrivalTo` (tax year less `yearsResident`), on wages of at least
`minWages`; `election`: only when `inboundRegimeElected` (unless the wages exceed `autoAbove` ≥ 0); `foreignersOnly`:
not for a national (adult `national` true or `nationality` = the country). -/
structure Inbound where
  name : String
  statute : String
  firstYear : Int := 0
  years : Int
  minAbsent : Int := 0
  arrivalFrom : Int := 0
  arrivalTo : Int := 9999
  minWages : Int := 0
  election : Bool := false
  autoAbove : Int := -1
  foreignersOnly : Bool := false
  kind : Kind := .exempt
  flatBp : Int := 0
  /-- the amount relieved, from the wages and whether a child under 18 lives in the household -/
  part : Int → Bool → Int
  deriving Inhabited

/-- remuneration for work abroad: exempt in the share `exemptBp` (at most `cap` a year, `cap` < 0: none) when the adult
spent at least `minDays` days outside the country; the rest is taxed as wages -/
structure ForeignWork where
  name : String
  statute : String
  minDays : Int
  exemptBp : Int := 10000
  cap : Int := -1
  deriving Inhabited

/-- tax on the employment income of an adult who is not resident (`taxResident` false) -/
inductive NrKind where
  | flat (bp : Int)                       -- the wages taxed at `bp` instead of the scale
  | atLeast (bp : Int)                    -- the scale, but at least `bp` of the wages
  | bands (bs : List (Int × Int))         -- marginal bands (lower bound, bp) on the wages instead of the scale
  deriving Inhabited

structure NonResident where
  name : String
  statute : String
  kind : NrKind
  /-- a flat rate for residents of `altStates` (adult `residenceCountry`), −1: none -/
  altBp : Int := -1
  altStates : List String := []
  /-- an amount a year deducted from the wages before a flat rate -/
  deduction : Int := 0
  deriving Inhabited

/-- tax on the gain deemed realised when the adult ceases to be resident (`departureDate` in the tax year) -/
inductive ExitKind where
  | flat (bp : Int)                       -- the gain taxed at `bp`
  | ordinary (inclBp : Int)               -- this share of the gain added to the adult's income at the scale
  | bands (bs : List (Int × Int))         -- marginal bands on the gain
  deriving Inhabited

/-- holdings of `kinds` held by the departing adult (`assets[]` with `person`; gain = `value` less `cost`; `stakeBp`
per holding); conditions: `yearsResident` at least `minYears` (absent: taken as met), each holding's stake at least
`minStakeBp`, and the total value above `minTotalValue` or a holding with stake ≥ `orStakeBp` worth more than
`orValue` (no threshold: always), the total gain above `minTotalGain` -/
structure Exit where
  name : String
  statute : String
  kinds : List AssetKind
  minYears : Int := 0
  minStakeBp : Int := -1
  minTotalValue : Int := -1
  orStakeBp : Int := -1
  orValue : Int := 0
  minTotalGain : Int := -1
  kind : ExitKind
  deriving Inhabited

/-- a rule keyed to the day the asset sold was acquired (`acquisitionDate` on the disposal) -/
inductive AcqKind where
  | exempt                                -- the gain is disregarded
  | gainShareOfProceeds (bp : Int)        -- the gain is taken as this share of the proceeds
  deriving Inhabited

structure AcqRule where
  name : String
  statute : String
  kinds : List AssetKind
  /-- acquired before this date (YYYY-MM-DD) -/
  before : String
  /-- and on or after this date ("" = no lower bound) -/
  onOrAfter : String := ""
  /-- only holdings below this stake (bp; −1 = any) -/
  stakeBelowBp : Int := -1
  kind : AcqKind := .exempt
  deriving Inhabited

structure Rules where
  inbound : List Inbound := []
  foreignWork : Option ForeignWork := none
  nonResident : Option NonResident := none
  exit : Option Exit := none
  acq : List AcqRule := []
  /-- `purchaserStatus` values (citizen, permanentResident, foreignResident, nonResidentCitizen, nonResident) that the
  statute's purchase rules treat as a non-resident or foreign buyer (the model's `nonResident` purchase flag) -/
  purchaserForeign : List String := []
  purchaserStatute : String := ""
  deriving Inhabited

def bandsTax (bs : List (Int × Int)) (x : Int) : Int :=
  let his : List (Option Int) := ((bs.drop 1).map (fun b => some b.1)) ++ [none]
  (bs.zip his).foldl (fun s (b, hi) =>
    let top := match hi with
      | some h => min x h
      | none => x
    s + mulBp (max 0 (top - b.1)) b.2) 0

def isNational (cc : String) (a : Json) : Bool :=
  (optBool a ["national"]).getD false || (optStr a ["nationality"]).getD "" == cc

def inboundFor (cc : String) (rs : Rules) (year : Int) (a : Json) (w : Int) : Option Inbound :=
  match optInt a ["yearsResident"] with
  | none => none
  | some y =>
    let absent := (optInt a ["yearsNonResidentBefore"]).getD 1000
    let elected := (optBool a ["inboundRegimeElected"]).getD false
    -- KSL § 48 E, stk. 3, nr. 3; C.F.6.1.4: exclude employee ATP and PBL § 19 payroll pension, but not AM.
    let qualifyingPay := if cc == "DK" then
      w - max 0 ((optInt a ["atpOwn"]).getD (DKTax.paramsFor year.toNat).atpOwn) - max 0 (jInt a "ownPension") else w
    rs.inbound.find? fun r =>
      decide (r.firstYear ≤ y) && decide (y < r.years) && decide (absent ≥ r.minAbsent)
      && decide (r.arrivalFrom ≤ year - y) && decide (year - y ≤ r.arrivalTo) && decide (qualifyingPay ≥ r.minWages)
      && (!r.election || elected || (decide (r.autoAbove ≥ 0) && decide (w > r.autoAbove)))
      && (!r.foreignersOnly || !isNational cc a)

def inboundCharges (cc : String) (rs : Rules) (pit : List String → Canon → Json) (args : List String) (g : CanonGlobal) : List Charge :=
  let c := g.household
  let child := c.children.any (fun k => decide (k.age < 18))
  let year : Int := (optInt g.raw ["year"]).getD ((optInt c.raw ["year"]).getD 2025)
  (adultsJ g).zipIdx.filterMap fun (a, i) =>
    let w := ((c.adults[i]?).map (·.wages)).getD 0
    match inboundFor cc rs year a w with
    | none => none
    | some r =>
      let part := max 0 (min (max 0 w) (r.part (max 0 w) child))
      let base := jsonIncomeTax (pit args c)
      let ordinary := pit args (withWages c i (-part))
      let excludedCredit := if cc == "DK" && r.kind == .flat then
        jInt (ordinary.getObjValD "detail") s!"groenCheck_{i + 1}" else 0 -- LBK 1306/2022 § 1, stk. 5: KSL §§ 48 E-F.
      let d := jsonIncomeTax ordinary + excludedCredit - base + (if r.kind == .flat then mulBp part r.flatBp else 0)
      let note := if (optInt a ["yearsNonResidentBefore"]).isNone then "; yearsNonResidentBefore not given: taken as met" else ""
      some (flatCharge .pit s!"{r.name} (adult {i + 1})" d (base := part) (statute := r.statute ++ note))

def singleElectedWages (rs : Rules) (year : Int) (c : Canon) : Option Int := do
  match c.adults, (arrField c.raw "adults").toList with
  | [adult], [raw] =>
    let rule ← inboundFor "DK" rs year raw adult.wages
    let child := c.children.any (fun person => decide (person.age < 18))
    let share := rule.part adult.wages child
    if rule.kind == .flat && share == adult.wages && share > 0 then some share else none
  | _, _ => none

/-- KSL § 48 F, stk. 1: “Vederlaget medregnes ikke ved opgørelsen af den skattepligtige
indkomst.” For a single adult, show ordinary state and local tax on the other income and
book A-skat separately from AM on elected wages. -/
def singleElectedPit (rs : Rules) (year : Int) (pit : List String → Canon → Json)
    (args : List String) (c : Canon) : Json :=
  let full := pit args c
  match singleElectedWages rs year c with
  | none => full
  | some wages =>
    let adultInputs := arrField c.raw "adults"
    let ordinaryAdults := adultInputs.modify 0 fun adult =>
      ["wages", "atpOwn", "atpEmployer", "ownPension", "employerPension"].foldl
        (fun output key => output.setObjVal! key (toJson (0 : Int))) adult
    let withoutWages := withWages c 0 (-wages)
    let ordinary := pit args { withoutWages with raw := withoutWages.raw.setObjVal! "adults" (.arr ordinaryAdults) }
    match full, ordinary with
    | .obj _, .obj _ =>
      let fullAm := jInt (full.getObjValD "surtaxes") "AMbidrag"
      let ordinaryAm := jInt (ordinary.getObjValD "surtaxes") "AMbidrag"
      let fullDetail := full.getObjValD "detail"
      let payrollPension := jInt ((adultInputs[0]?).getD .null) "ownPension"
      let atp := jInt fullDetail "atpEmployee"
      let tax := mulBp (max 0 (wages - atp - payrollPension - (fullAm - ordinaryAm))) 2700 -- KSL § 48 F, stk. 1; DJV C.F.6.2.1
      let ordinaryDetail : Json := match ordinary.getObjValD "detail" with
        | .obj entries => Json.obj entries
        | _ => Json.mkObj []
      let detail := ["amBidrag", "amOnPensionContributions", "atpEmployee", "boerneUngeydelse", "boernetilskud"].foldl
        (fun output key => output.setObjVal! key (toJson (jInt fullDetail key))) ordinaryDetail
      let excludedCredit := jInt ordinaryDetail "groenCheck" -- LBK 1306/2022 § 1, stk. 5: no compensation on an effective KSL §§ 48 E-F election.
      let detail := (detail.setObjVal! "groenCheck" (toJson (0 : Int))).setObjVal! "groenCheck_1" (toJson (0 : Int))
      let result := full.setObjVal! "incomeTax" (toJson (jInt ordinary "incomeTax" + excludedCredit + tax))
      let result := result.setObjVal! "localIncomeTax" (toJson (jInt ordinary "localIncomeTax"))
      result.setObjVal! "detail" (detail.setObjVal! "ksl48fATax" (toJson tax))
    | _, _ => full

private def onlyFields (record : Json) (keys : List String) : Bool := match record with
  | .obj fields => fields.toList.all fun (key, value) => keys.contains key || value == toJson (0 : Int) || value == .arr #[]
  | _ => false

-- LL § 33 A, stk. 1; KSL § 1, stk. 1, nr. 1: Danish residence corroborates, but does not replace, declared liability.
private def confirmedDanishResident (adult : Json) : Bool :=
  optBool adult ["taxResident"] == some true &&
    (adult.getObjVal? "residenceCountry").toOption.getD (toJson "DK") == toJson "DK"

/-- Read the sole foreign salary for the requested classification without inferring eligibility from the other earner. -/
private def soleResidentForeignPay (g : CanonGlobal) (status : String) : Option Int := do
  let [adult] := adultsJ g | none
  guard (optStr adult ["section33AStatus"] == some status && confirmedDanishResident adult)
  guard (g.isLegacy && !g.household.married && g.household.children.isEmpty)
  -- LL § 33 A, stk. 1 og 3: apply the same personal-income conditions to both parseGlobal household formats.
  let wrapped := (g.raw.getObjVal? "household").isOk
  if wrapped then
    guard (onlyFields g.raw ["id", "country", "currency", "year", "schema", "entity", "household"])
  let defaultAtp := (DKTax.paramsFor g.household.year).atpOwn
  let matchesDefault (key : String) (amount : Int) : Bool :=
    (adult.getObjVal? key).toOption.getD (toJson amount) == toJson amount
  let wageFields := ["age", "taxResident", "residenceCountry", "section33AStatus", "wagesForWorkAbroad", "daysOutsideCountry"]
  -- LL § 33 A, stk. 1: spelling out the sole salary's ordinary ATP shares adds no other income.
  let ordinaryAtp := matchesDefault "atpOwn" defaultAtp && matchesDefault "atpEmployer" (2 * defaultAtp)
  -- LL § 33 A, stk. 1 og 3; BEK 1621/2023 § 3, bilag 1, ATP 2026: monthly part-time shares “33 66” and “66 132”.
  let partTimeAtp := (g.household.year == 2025 || g.household.year == 2026) &&
    ([(33, 66), (66, 132)] : List (Int × Int)).any fun (employee, employer) =>
      (adult.getObjVal? "atpOwn").toOption == some (toJson (12 * employee)) &&
      (adult.getObjVal? "atpEmployer").toOption == some (toJson (12 * employer))
  guard (onlyFields adult (if ordinaryAtp || partTimeAtp then wageFields ++ ["atpOwn", "atpEmployer"] else wageFields))
  let householdFields := ["adults", "children", "married", "year", "id", "country", "currency",
    "church", "churchRate7", "municipalRate7"]
  guard (onlyFields g.household.raw (if wrapped then householdFields else householdFields ++ ["schema", "entity"]))
  let pay ← optInt adult ["wagesForWorkAbroad"]
  guard (pay > 0)
  return pay

private def privateHalfCharge (args : List String) (g : CanonGlobal) (name : String) : Option Charge := do
  let pay ← soleResidentForeignPay g "privateHalf"
  guard (!args.contains "--oecd" && !args.contains "--euromod" && (g.household.year == 2025 || g.household.year == 2026))
  let [adult] := adultsJ g | none
  guard ((optInt adult ["age"]).getD 0 ≥ 18)
  let household := DKTax.ofCanon (withWages g.household 0 pay)
  let [salary] := household.results | none
  guard (salary.taxable ≥ 0)
  -- LL § 33 A, stk. 3: “halvdelen af det beløb, der forholdsmæssigt falder på den udenlandske indkomst”; before personfradrag.
  let half (ticks : Int) := divR .halfUp ticks 2
  let tax := salary.gross
  let retained := { tax with bund := half tax.bund, top := half tax.top, mun := half tax.mun, ch := half tax.ch }
  let remaining := (DKTax.stepPf household.P household.o { salary with final := retained }).1.final
  let halfAm := half (salary.b.am * BP)
  let credit := DKTax.kroner (tax.total - retained.total + halfAm)
  let due := DKTax.kroner (remaining.total + halfAm)
  let entry := flatCharge .pit s!"{name}: remuneration for work abroad (taxable part)" due (base := pay)
    (statute := "Ligningsloven § 33 A, stk. 3: half proportional relief on qualifying private salary where a treaty assigns Denmark the taxing right; C.F.4.3.1")
  return { entry with gross := due + credit, credit }

private def foreignPersonalCharge (args : List String) (g : CanonGlobal) (name : String) : Option Charge := do
  guard (!args.contains "--oecd" && !args.contains "--euromod")
  let household := g.household
  let [person] := household.adults | none
  let [adult] := adultsJ g | none
  let pension ← ((adult.getObjVal? "pension").toOption.getD (toJson (0 : Int))).getInt?.toOption
  let gift ← ((adult.getObjVal? "taxableCashGifts").toOption.getD (toJson (0 : Int))).getInt?.toOption
  let wages ← ((adult.getObjVal? "wages").toOption.getD (toJson (0 : Int))).getInt?.toOption
  guard (person.age ≥ 18 && pension == person.pension && wages == person.wages &&
    pension ≥ 0 && gift ≥ 0 && wages ≥ 0 && pension + gift + wages > 0)
  guard (optInt adult ["atpOwn"] == some 0 && optInt adult ["atpEmployer"] == some 0)
  let events := (arrField g.raw "transfers").toList
  guard (g.transfers.length == events.length && (g.transfers.zip events).all fun (transfer, raw) =>
    Wealth.declaredCashGift g transfer raw && onlyFields raw ["kind", "person", "relation", "taxableCashGift", "value"])
  let salaryAdult := ["pension", "taxableCashGifts", "wages"].foldl
    (fun record key => record.setObjVal! key (toJson (0 : Int))) adult
  let salary := { household with
    adults := [{ person with pension := 0, wages := 0 }]
    raw := household.raw.setObjVal! "adults" (.arr #[salaryAdult]) }
  let salaryRaw := if events.isEmpty then g.raw else g.raw.setObjVal! "transfers" (.arr #[])
  let pay ← soleResidentForeignPay { g with household := salary, transfers := [], raw := salaryRaw } "privateFull"
  let combined := DKTax.ofCanon (withWages household 0 pay)
  let stacked ← combined.results.head?
  let domestic ← (DKTax.ofCanon household).results.head?
  -- LL §§ 9 J(1), 9 K(1), 33 A(1): each salary earns its own linear deduction; do not assign a shared threshold or cap.
  guard (wages == 0 || ((!DKTax.highPensionRate household.year person.age || household.year < 2026) &&
    stacked.b.bfBase ≤ combined.P.jobStart && combined.P.bfRate * stacked.b.bfBase ≤ combined.P.bfCap * BP))
  guard (stacked.taxable ≥ domestic.taxable && stacked.b.personal > 0)
  -- LL § 33 A, stk. 1; SL § 4(1)(c); PSL § 3: allocate progression before personfradrag, retaining the non-salary share.
  let domesticTop := divR .halfUp (stacked.topPersonal * domestic.b.personal) stacked.b.personal
  let domesticGross := { domestic.gross with top := domesticTop }
  let remaining := (DKTax.stepPf combined.P combined.o { domestic with final := domesticGross }).1.final
  let payable (tax : DKTax.TaxVec) := DKTax.kroner (tax.bund + tax.top) + DKTax.kroner (tax.mun + tax.ch)
  let due := payable remaining - payable domestic.final
  let stateCredit := stacked.bundGross - domestic.bundGross + stacked.topPersonal - domesticTop
  let localCredit := stacked.gross.mun + stacked.gross.ch - domestic.gross.mun - domestic.gross.ch
  let credit := DKTax.kroner stateCredit + DKTax.kroner localCredit + (stacked.b.am - domestic.b.am)
  let entry := flatCharge .pit s!"{name}: remuneration for work abroad (taxable part)" due (base := pay)
    (statute := if wages > 0 then "Ligningsloven §§ 33 A(1), 9 J(1), 9 K(1): proportional relief only on foreign salary, retaining Danish wage tax and contributions"
      else if gift > 0 then "Ligningsloven § 33 A, stk. 1; SL § 4(1)(c), PSL § 3: proportional salary relief, retaining progression on other personal income"
      else "Ligningsloven § 33 A, stk. 1; C.F.4.3.1–2: qualifying private foreign salary, retaining progression on the pension")
  return { entry with gross := credit + due, credit }

private structure SeparateSalaries where
  qualifying : List (Canon × Int)
  ordinary : List (Canon × Int) := []

private def separateForeignSalaries (g : CanonGlobal) : Option SeparateSalaries := do
  let household := g.household
  if let some pay := soleResidentForeignPay g "privateFull" then return { qualifying := [(household, pay)] }
  let adults := adultsJ g
  if let [adult] := adults then
    -- LL § 33 A, stk. 1; PSL § 8 a, stk. 1–2: share income is not remuneration; leave its tax in the ordinary assessment.
    let amount (record : Json) (key : String) := ((record.getObjVal? key).toOption.getD (toJson (0 : Int))).getInt?.toOption
    let dividends ← amount household.raw "dividends"
    let gains ← amount household.raw "capitalGains"
    let shares ← amount adult "aktie"
    guard (dividends == household.dividends && gains == household.capitalGains &&
      dividends ≥ 0 && gains ≥ 0 && shares ≥ 0 && dividends + gains + shares > 0)
    let adult := adult.setObjVal! "aktie" (toJson (0 : Int))
    let raw := ((household.raw.setObjVal! "adults" (.arr #[adult])).setObjVal! "dividends" (toJson (0 : Int))).setObjVal! "capitalGains" (toJson (0 : Int))
    let salary := { household with dividends := 0, capitalGains := 0, raw }
    let pay ← soleResidentForeignPay { g with household := salary } "privateFull"
    return { qualifying := [(salary, pay)] }
  guard (adults.length == 2 && household.adults.length == 2 && optBool household.raw ["married"] == some false)
  guard (adults.any fun adult => optStr adult ["section33AStatus"] == some "privateFull")
  let mut salaries : List (Canon × Int) := []
  let mut ordinary : List (Canon × Int) := []
  for (person, adult) in household.adults.zip adults do
    guard (confirmedDanishResident adult)
    -- LL § 33 A, stk. 1; PSL § 10, stk. 3: another unmarried taxpayer's wages are not this person's income.
    let single := { household with adults := [person], raw := household.raw.setObjVal! "adults" (.arr #[adult]) }
    if let some pay := soleResidentForeignPay { g with household := single } "privateFull" then
      salaries := (single, pay) :: salaries
    else if let some pay := soleResidentForeignPay { g with household := single } "ineligible" then
      ordinary := (single, pay) :: ordinary
    else
      guard (onlyFields adult ["age", "taxResident", "residenceCountry", "wages", "atpOwn", "atpEmployer"])
      guard (optInt adult ["wages"] == some person.wages && decide (0 ≤ person.wages))
      guard (["atpOwn", "atpEmployer"].all fun key => match adult.getObjVal? key with
        | .error _ => true
        | .ok value => match value.getInt? with | .ok amount => decide (0 ≤ amount) | _ => false)
  guard (!salaries.isEmpty)
  return { qualifying := salaries.reverse, ordinary := ordinary.reverse }

private def ineligibleResident (adult : Json) : Bool :=
  optBool adult ["taxResident"] == some true && optStr adult ["section33AStatus"] == some "ineligible" -- LL § 33 A, stk. 1; KSL § 1

def foreignWorkCharges (rs : Rules) (pit : List String → Canon → Json) (args : List String) (g : CanonGlobal) : List Charge :=
  match rs.foreignWork with
  | none => []
  | some f =>
    let c := g.household
    if let some halfCharge := privateHalfCharge args g f.name then [halfCharge] else
    if let some personalCharge := foreignPersonalCharge args g f.name then [personalCharge] else
    if let some salaries := separateForeignSalaries g then
      let pay := (salaries.qualifying ++ salaries.ordinary).foldl (fun total salary => total + salary.2) 0
      let credit := salaries.qualifying.foldl (fun total salary =>
        let stacked := pit args (withWages salary.1 0 salary.2)
        let detail := stacked.getObjValD "detail"
        total + jInt detail "taxBeforeCredits" + jInt detail "kommuneKirkeGross" + jInt (stacked.getObjValD "surtaxes") "AMbidrag") 0
      -- LL § 33 A, stk. 1; C.F.4.3.1: value only the components attributable to the qualifying pay, before the allowance.
      -- LL § 33 A, stk. 1; PSL § 10, stk. 3: one unmarried relief cannot offset the other's ordinary liability.
      let due := salaries.ordinary.foldl (fun total salary => total + jsonIncomeTax (pit args (withWages salary.1 0 salary.2))
        - jsonIncomeTax (pit args salary.1)) 0
      let entry := flatCharge .pit s!"{f.name}: remuneration for work abroad (taxable part)" due (base := pay)
        (statute := if salaries.ordinary.isEmpty then "Ligningsloven § 33 A, stk. 1: full proportional relief on the qualifying private foreign salary; C.F.4.3.1"
          else "Ligningsloven § 33 A, stk. 1; PSL § 10, stk. 3: qualifying salary relieved; the other unmarried taxpayer's ineligible salary taxed separately")
      [{ entry with gross := credit + due, credit }]
    else
    let adds := (adultsJ g).zipIdx.filterMap fun (a, i) =>
      match optInt a ["wagesForWorkAbroad"] with
      | none => none
      | some fw => if fw == 0 then none else
        let days := (optInt a ["daysOutsideCountry"]).getD 0
        -- LL § 33 A, stk. 1–3: a resident's annual day count neither establishes a qualifying stay nor apportions the tax.
        let ex0 := if !confirmedDanishResident a && !ineligibleResident a && optStr a ["section33AStatus"] != some "privateHalf" && days ≥ f.minDays then mulBp (max 0 fw) f.exemptBp else 0
        let ex := if f.cap < 0 then ex0 else min ex0 f.cap
        some (i, max 0 fw - ex)
    if adds.isEmpty then [] else
    let c' := adds.foldl (fun acc (i, d) => withWages acc i d) c
    [flatCharge .pit s!"{f.name}: remuneration for work abroad (taxable part)"
      (jsonIncomeTax (pit args c') - jsonIncomeTax (pit args c)) (base := adds.foldl (fun s (_, d) => s + d) 0) (statute := f.statute)]

def foreignWorkScope (rs : Rules) (args : List String) (g : CanonGlobal) : List String :=
  if g.companyOnly then [] else
  match rs.foreignWork with
  | none => []
  | some rule => (adultsJ g).zipIdx.filterMap fun (adult, index) =>
    if (optInt adult ["wagesForWorkAbroad"]).getD 0 ≤ 0 then none else
    if optStr adult ["section33AStatus"] == some "privateHalf" then
      if (privateHalfCharge args g rule.name).isSome then none else
      some s!"{rule.name} (adult {index + 1}): declared treaty half relief is not quantified with these facts; ordinary wages included before relief."
    else
    if (separateForeignSalaries g).isSome || (foreignPersonalCharge args g rule.name).isSome || ineligibleResident adult then none else
    if confirmedDanishResident adult then
      let status := if optStr adult ["section33AStatus"] == some "privateFull" then
        "Full relief is declared but cannot be quantified with these income or household facts."
        else "No qualifying relief determination is established."
      some s!"{rule.name} (adult {index + 1}): {status} The ordinary wage estimate is before relief; an annual day count alone does not determine the reduction."
    else
    let basis := if (optInt adult ["daysOutsideCountry"]).isSome then
      "the annual day count is only a proxy for a qualifying stay"
      else "daysOutsideCountry not supplied as a number; the estimate includes the pay as ordinary wages"
    let scope := if optStr adult ["section33AStatus"] == some "privateFull" then
      "Declared full relief is not quantified with these income or household facts. " else ""
    some s!"{rule.name} (adult {index + 1}): {scope}{basis}. Eligibility and proportional relief are not determined: full tax liability, six months abroad, permitted interruptions, public employment and treaty taxing rights matter."

def nonResidentCharges (rs : Rules) (pit : List String → Canon → Json) (args : List String) (g : CanonGlobal) : List Charge :=
  match rs.nonResident with
  | none => []
  | some n =>
    let c := g.household
    (adultsJ g).zipIdx.filterMap fun (a, i) =>
      if (optBool a ["taxResident"]) != some false then none else
      let w := max 0 (((c.adults[i]?).map (·.wages)).getD 0)
      let scale := jsonIncomeTax (pit args c) - jsonIncomeTax (pit args (withWages c i (-w)))
      let alt := decide (n.altBp ≥ 0) && n.altStates.contains ((optStr a ["residenceCountry"]).getD "")
      let t := match n.kind with
        | .flat bp => mulBp (max 0 (w - n.deduction)) (if alt then n.altBp else bp)
        | .atLeast bp => max scale (mulBp w bp)
        | .bands bs => bandsTax bs w
      some (flatCharge .pit s!"{n.name} (adult {i + 1})" (t - scale) (base := w) (statute := n.statute))

def exitCharges (rs : Rules) (pit : List String → Canon → Json) (args : List String) (g : CanonGlobal) : List Charge :=
  match rs.exit with
  | none => []
  | some e =>
    let c := g.household
    let year : Int := (optInt g.raw ["year"]).getD ((optInt c.raw ["year"]).getD 2025)
    let ra := (arrField g.raw "assets").toList
    (adultsJ g).zipIdx.filterMap fun (a, i) =>
      match optStr a ["departureDate"] with
      | none => none
      | some d =>
        if ((d.take 4).toString.toInt?) != some year then none else
        let yrs := (optInt a ["yearsResident"]).getD 1000
        let hs := (g.assets.zipIdx.filter fun (x, k) => x.person == i && e.kinds.contains x.kind
            && (decide (e.minStakeBp < 0) || decide ((optInt (ra.getD k Json.null) ["stakeBp"]).getD 0 ≥ e.minStakeBp))).map
          fun (x, k) => (x.value, (optInt (ra.getD k Json.null) ["cost"]).getD x.value, (optInt (ra.getD k Json.null) ["stakeBp"]).getD 0)
        let total := hs.foldl (fun s (v, _, _) => s + v) 0
        let gain := hs.foldl (fun s (v, co, _) => s + max 0 (v - co)) 0
        let big := (decide (e.minTotalValue < 0) && decide (e.orStakeBp < 0)) || (decide (e.minTotalValue ≥ 0) && decide (total > e.minTotalValue))
          || (decide (e.orStakeBp ≥ 0) && hs.any (fun (v, _, s) => decide (s ≥ e.orStakeBp) && decide (v > e.orValue)))
        if !(decide (yrs ≥ e.minYears)) || !big || !(decide (gain > e.minTotalGain)) || gain == 0 then none else
        let t := match e.kind with
          | .flat bp => mulBp gain bp
          | .bands bs => bandsTax bs gain
          | .ordinary incl => jsonIncomeTax (pit args (withWages c i (mulBp gain incl))) - jsonIncomeTax (pit args c)
        some (flatCharge .pit s!"{e.name} (adult {i + 1})" t (event := s!"departure {d}") (base := gain) (statute := e.statute))

/-- whole months from date `a` to date `b` (YYYY-MM-DD), 0 when unreadable or negative -/
def monthsBetween (a b : String) : Nat :=
  let p (s : String) (i n : Nat) : Int := (((s.drop i).take n).toString.toInt?).getD 0
  let m := (p b 0 4 * 12 + p b 5 2) - (p a 0 4 * 12 + p a 5 2) - (if p b 8 2 < p a 8 2 then 1 else 0)
  if a.length < 10 || b.length < 10 then 0 else (max 0 m).toNat

/-- concept `acquisitionDate` on a disposal: the holding period (`heldMonths`, when the disposal does not give it) and the
year acquired (`acquiredYear`) are counted from it to the disposal's `date` (else the line's, else 1 July of the tax
year), and the rules keyed to the acquisition date apply. A line without the key is returned unchanged. -/
def acqAdjust (rs : Rules) (g : CanonGlobal) : CanonGlobal :=
  let ra := (arrField g.raw "disposals").toList
  if !(ra.any fun r => (optStr r ["acquisitionDate"]).isSome) then g else
  let year : Int := (optInt g.raw ["year"]).getD ((optInt g.household.raw ["year"]).getD 2025)
  let lineDate := (optStr g.raw ["date"]).getD s!"{year}-07-01"
  let one (d : Disposal) (r : Json) : Disposal × Json :=
    match optStr r ["acquisitionDate"] with
    | none => (d, r)
    | some a =>
      let sold := (optStr r ["date"]).getD lineDate
      let hm := if (optInt r ["heldMonths"]).isSome then d.heldMonths else monthsBetween a sold
      let ay := if (optInt r ["acquiredYear"]).isSome then d.acquiredYear else ((((a.take 4).toString.toNat?)).getD 0)
      let d1 := { d with heldMonths := hm, acquiredYear := ay }
      let r1 := match r with
        | .obj _ => (r.setObjVal! "heldMonths" (toJson hm)).setObjVal! "acquiredYear" (toJson ay)
        | _ => r
      let stake := (optInt r ["stakeBp"]).getD d.stakeBp
      match rs.acq.find? (fun x => x.kinds.contains d.kind && decide (a < x.before) && (x.onOrAfter == "" || decide (a ≥ x.onOrAfter))
          && (decide (x.stakeBelowBp < 0) || decide (stake < x.stakeBelowBp))) with
      | none => (d1, r1)
      | some x =>
        match x.kind with
        | .exempt => ({ d1 with proceeds := d1.cost + d1.costs }, r1)
        | .gainShareOfProceeds bp => ({ d1 with cost := d1.proceeds - mulBp d1.proceeds bp - d1.costs }, r1)
  let pairs := (g.disposals.zipIdx.map fun (d, i) => one d (ra.getD i Json.null))
  let raw' := match g.raw with
    | .obj _ => g.raw.setObjVal! "disposals" (Json.arr (pairs.map (·.2)).toArray)
    | _ => g.raw
  { g with disposals := pairs.map (·.1), raw := raw' }

/-- concept `purchaserStatus` on a purchase: the buyer is a non-resident or foreign buyer for the statute's purchase
rules when the status is one the country lists (`purchaserForeign`); a line without the key is returned unchanged -/
def buyerAdjust (rs : Rules) (g : CanonGlobal) : CanonGlobal :=
  let ra := (arrField g.raw "purchases").toList
  if rs.purchaserForeign.isEmpty || !(ra.any fun r => (optStr r ["purchaserStatus"]).isSome) then g else
  let one (p : Purchase) (r : Json) : Purchase × Json :=
    match optStr r ["purchaserStatus"] with
    | none => (p, r)
    | some s =>
      let nr := rs.purchaserForeign.contains s
      ({ p with nonResident := nr }, match r with | .obj _ => r.setObjVal! "nonResident" (toJson nr) | _ => r)
  let pairs := g.purchases.zipIdx.map fun (p, i) => one p (ra.getD i Json.null)
  let raw' := match g.raw with
    | .obj _ => g.raw.setObjVal! "purchases" (Json.arr (pairs.map (·.2)).toArray)
    | _ => g.raw
  { g with purchases := pairs.map (·.1), raw := raw' }

/-- the statutes of the acquisition-date rules that touched a line, listed as a note -/
def acqNotes (rs : Rules) (g : CanonGlobal) : List String :=
  let ra := (arrField g.raw "disposals").toList
  if !(ra.any fun r => (optStr r ["acquisitionDate"]).isSome) || rs.acq.isEmpty then [] else
  ["disposals: acquisitionDate read (holding period from it; " ++ String.intercalate "; " (rs.acq.map (·.statute)) ++ ")"]

def monthly (yr : String) : Int := if yr == "2026" then 65400 else 78000
def fw (_yr : String) : ForeignWork :=
  let dayProxy := 183
  { name := "Ligningsloven § 33 A",
      statute := s!"Ligningsloven § 33 A, stk. 1-3: ordinary wages before any unquantified resident relief; where residence is unresolved, the {dayProxy}-day estimate is not a statutory determination",
      minDays := dayProxy }
def rules (_yr : String) : Rules :=
  { inbound := [
      { name := "Forskerskatteordningen (KSL § 48 E-F)",
        statute := s!"Kildeskatteloven § 48 E, stk. 3, nr. 3 (key employee, qualifying monthly pay at least {monthly _yr} kr. plus employee ATP; full-year cash salary tested), § 48 F (27 % A-skat after AM, elected pay excluded from ordinary taxable income; at most 84 months)",
        years := 7, minAbsent := 10, minWages := 12 * monthly _yr, election := true, kind := .flat, flatBp := 3284,
        part := fun w _ => w }],
    foreignWork := some (fw _yr) }

def family (yr : String) (pit : List String → Canon → Json) (route : CanonGlobal → Canon) : Family :=
  { name := "cross-border and time concepts (CXX)", covers := [],
    run := fun args g _ => if g.companyOnly then [] else
      let rs := rules yr
      let inbound := if (singleElectedWages rs (yr.toInt?.getD 2025) g.household).isSome then []
        else inboundCharges "DK" rs pit args g
      -- SL § 4(1)(c), cf. § 5(1)(b), and PSL § 3: include declared cash gifts in the personal-income base when stacking foreign pay (2025/2026).
      let cs := inbound ++ foreignWorkCharges rs pit args { g with household := route g }
        ++ nonResidentCharges rs pit args g ++ exitCharges rs pit args g
      -- a year whose income tax is not modelled (the PIT line is null) books nothing here either
      if cs.isEmpty then [] else
      match pit args g.household with
      | .null => []
      | _ => cs }

def wrapModel (m : GlobalModel) : GlobalModel :=
  let rs := rules m.year
  { m with
    pit := singleElectedPit rs (m.year.toInt?.getD 2025) m.pit
    unsupported := fun args g => m.unsupported args g ++ foreignWorkScope rs args { g with household := m.route g }
    families := (m.families.map fun f => { f with run := fun a g p => f.run a (buyerAdjust rs (acqAdjust rs g)) p }) ++ [family m.year m.pit m.route] }
def wrap (d : DatedModel) : DatedModel := { d with base := wrapModel d.base, years := d.years.map wrapModel }

end DkGlobal.CxxConcepts
