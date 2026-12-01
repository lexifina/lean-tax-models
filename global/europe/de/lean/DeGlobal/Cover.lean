import DeGlobal.Y2026.Model

/-!
# Germany: optional inputs read on top of the released model (2025 and 2026 keys)

Without the keys below every family and the PIT line are the released ones (`unlessF_off`); the added family returns
nothing. Statute (gesetze-im-internet.de, texts in force 2025 and 2026):
* **Dienstwagen.** EStG § 8 (2) S. 2-5 with § 6 (1) Nr. 4 S. 2: 1 % of the gross list price (rounded down to 100 €)
  a month, plus 0,03 % per km of the distance home-work a month; § 6 (1) Nr. 4 S. 2 Nr. 3-5: a quarter of the list
  price for a car without CO2 emissions with a list price up to 70.000 € (100.000 € when acquired after 30 June 2025),
  half for other electric and hybrid cars (at most 50 g/km or at least 80 km electric range); less the employee's
  payments for the use (R 8.1 (9) Nr. 4 LStR). The benefit is wages for income tax and social insurance (SvEV § 1).
* **Erbschaftsteuer, business property.** ErbStG § 13b (1) (begünstigungsfähiges Vermögen), § 13b (2) (less the net
  Verwaltungsvermögen beyond the unschädliche 10 %, § 13b (7); none if it is at least 90 %), § 13b (4) Nr. 1 (let
  property is Verwaltungsvermögen, except Buchst. d: a housing company whose main purpose is letting dwellings and
  that needs a commercial operation), Nr. 5 (Finanzmittel beyond 15 % of the business value, after debts), § 13a (1)
  85 % Verschonungsabschlag, § 13a (2) Abzugsbetrag 150.000 € less half of the excess over 150.000 €, § 13a (10)
  100 % on application when Verwaltungsvermögen is at most 20 %, § 13c (above 26 Mio. € the Abschlag falls by one
  point for each full 750.000 €), § 28a (on application: the tax on the begünstigtes Vermögen is waived beyond half
  of the heir's verfügbares Vermögen). § 1 (1) Nr. 4, § 15 (2) S. 3: the Erbersatzsteuer of a family foundation every
  30 years, as if the assets passed to two children (twice the allowance, the rate for half the assets).
* **Kapitalertragsteuer credit.** EStG § 36 (2) Nr. 2 with KStG § 31 (KapESt withheld on dividends received is credited
  against KSt and refunded); § 36a (from 2016: on dividends of at least 20.000 € a year, three fifths are not
  credited unless the shares were held 45 days within 45 days before and after the dividend with at least 70 % of the
  value risk); § 44 (1) S. 3 (from 2012 the purchaser's paying agent withholds on a sale over the dividend date).
* **Wegzug.** AStG § 6 (shares of at least 1 % held within five years are taxed as sold when residence ends; payable in
  seven instalments, § 6 (4) as reformed 2022).
-/

namespace DeGlobal.Cover
open TaxKernel TaxKernel.Global Lean

def jv (j : Json) (k : String) : Json := j.getObjValD k
def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok Json.null => false | .ok _ => true | .error _ => false
def num (j : Json) (k : String) : Int := intField j k
def flag (j : Json) (k : String) : Bool := boolField j k
def str (j : Json) (k : String) : String := strField j k
def arr (j : Json) (k : String) : List Json := (arrField j k).toList
def setI (j : Json) (k : String) (v : Int) : Json := j.setObjVal! k (toJson v)
def addI (j : Json) (k : String) (d : Int) : Json := if d == 0 then j else setI j k (num j k + d)
def mapAdults (h : Json) (f : Nat → Json → Json) : Json :=
  h.setObjVal! "adults" (Json.arr ((arr h "adults").zipIdx.map (fun (a, i) => f i a)).toArray)
def bp (x r : Int) : Int := x * r / 10000
def anyKey (j : Json) (ks : List String) : Bool := ks.any (has j)
abbrev Line := List String → Json → Json
def hh (g : CanonGlobal) : Json := g.household.raw
def adults (g : CanonGlobal) : List Json := arr (hh g) "adults"
def addAdult (h : Json) (i : Nat) (k : String) (x : Int) : Json := mapAdults h (fun n a => if n == i then addI a k x else a)
def taxAll (pj : Json) : Int := jsonIncomeTax pj + num pj "employeeSocial"
def lineOf (m : GlobalModel) : Line := fun args j => match parseCanon j with | .ok c => m.pit args c | .error _ => Json.null
def coJ (g : CanonGlobal) : Json := jv g.raw "company"
def withHh (g : CanonGlobal) (h : Json) : CanonGlobal :=
  { g with household := match parseCanon h with | .ok c => c | .error _ => g.household }

structure Yr where
  y : Nat
  pit : Line

/-! ## Dienstwagen -/
def carMonthBp (a : Json) : Int :=
  let fuel := str a "carFuelType"
  let lp := num a "carListPrice"
  let cap := if has a "carAcquiredDate" && !decide (str a "carAcquiredDate" < "2025-07-01") then 100000 else 70000
  if fuel == "electric" || (has a "carCo2" && num a "carCo2" == 0) then (if lp ≤ cap then 25 else 50)
  else if fuel == "hybrid" && (num a "carCo2" ≤ 50 || num a "carElectricRangeKm" ≥ 80) then 50
  else 100

def carBenefit (a : Json) : Int :=
  let lp := num a "carListPrice" / 100 * 100
  if lp ≤ 0 then 0 else
  let base := lp * carMonthBp a * 12 / 10000
  let commute := lp * 3 * pos (num a "carCommuteKm") * 12 * carMonthBp a / 1000000
  pos (base + commute - pos (num a "carEmployeeContribution"))

/-- SGB VI §168(1)1b: "im Übrigen vom Versicherten"; §6(1b): exemption application.
The pension-status condition also applies to car-inclusive remuneration. Reuse the
same year-specific assessment and its status warning, without inferring exemption.
Held 2025 §168 archive (2025-02-19) and joint Geringfügigkeits-Richtlinien
(2026-01-05), p.72; source hashes/conditions: owndeb/X-4b1ae05c-law.json. -/
def carPensionUnsupported (Y : Yr) (args : List String) (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  let xs := (adults g).zipIdx.filter (fun (a, _) => has a "carListPrice")
  if xs.isEmpty && !(adults g).any (fun a => num a "wages" > 0 &&
      num a "wages" ≤ 12 * (if g.year == 2026 then (DeTax26.ypFor 2026).minijobMonat else (DeTax.ypFor g.year).minijobMonat)) then [] else
  let h' := xs.foldl (fun acc (a, i) => addAdult acc i "wages" (carBenefit a)) (hh g)
  (arr (Y.pit args h') "unsupported").filterMap fun j =>
    match j with
    | .str s => if s == GermanMinijob.missingNote || s == GermanMinijob.conflictNote then some s else none
    | _ => none

def carCharges (Y : Yr) (soc : List Family) (args : List String) (g : CanonGlobal) : List Charge :=
  let h := hh g
  let xs := (adults g).zipIdx.filter (fun (a, _) => has a "carListPrice")
  if xs.isEmpty then [] else
  let h' := xs.foldl (fun acc (a, i) => addAdult acc i "wages" (carBenefit a)) h
  let tot := isum (xs.map (fun (a, _) => carBenefit a))
  let er := isum ((soc.flatMap (fun f => f.run args (withHh g h') [])).map (·.due)) - isum ((soc.flatMap (fun f => f.run args g [])).map (·.due))
  let before := Y.pit args h
  let after := Y.pit args h'
  [flatCharge .pit "Lohnsteuer/ESt: Dienstwagen (geldwerter Vorteil)" (jsonIncomeTax after - jsonIncomeTax before)
     (base := tot) (statute := "EStG § 8 (2) S. 2-5, § 6 (1) Nr. 4 S. 2"),
   flatCharge .sscEmployee "Arbeitnehmerbeiträge: Dienstwagen" (num after "employeeSocial" - num before "employeeSocial")
     (base := tot) (level := .social) (statute := "SGB IV §§ 14, 20; SvEV § 1"),
   flatCharge .sscEmployer "Arbeitgeberbeiträge: Dienstwagen" er (base := tot) (level := .social) (bearer := .employer)
     (statute := "SGB IV § 14, SvEV § 1 (Arbeitgeberanteile on the benefit)")]

/-! ## Erbschaftsteuer: business property, § 28a, Erbersatzsteuer -/
def erbKeys : List String := ["deBusinessAdminAssets", "deBusinessCash", "deRentalPropertyInBusiness", "deOptionFullRelief",
  "deVerschonungsbedarf", "deErbersatzsteuer"]
def transfersX (g : CanonGlobal) : List (Transfer × Json) :=
  let rs := arr g.raw "transfers"
  g.transfers.zipIdx.map (fun (t, i) => (t, rs.getD i Json.null))
def erbOverride (g : CanonGlobal) : Bool := (transfersX g).any (fun (_, r) => anyKey r erbKeys)

/-- § 13b (2)-(4), (7): (begünstigtes Vermögen, net Verwaltungsvermögen share in bp). -/
def beguenstigt (t : Transfer) (r : Json) : Int × Int :=
  let bv := pos t.businessValue
  if bv == 0 then (0, 0) else
  let cash := pos (num r "deBusinessCash")
  let cashVv := if flag r "pre2013CashRule" then 0 else pos (cash - bp bv 1500)
  let rental := if flag r "deHousingCompany" then 0 else pos (num r "deRentalPropertyInBusiness")
  let vv := min bv (pos (num r "deBusinessAdminAssets") + cashVv + rental)
  let share := vv * 10000 / bv
  if share ≥ 9000 then (0, share) else
  let unsch := bp (bv - vv) 1000
  (bv - pos (vv - unsch), share)

def abschlagBp (t : Transfer) (r : Json) : Int :=
  let (beg, share) := beguenstigt t r
  let full := flag r "deOptionFullRelief" && share ≤ 2000
  let base := if full then 10000 else 8500
  if beg ≤ 26000000 then base else pos (base - 100 * ((beg - 26000000) / 750000))

def exemptPart (t : Transfer) (r : Json) : Int :=
  let (beg, _) := beguenstigt t r
  let ab := bp beg (abschlagBp t r)
  let rest := beg - ab
  let abzug := if abschlagBp t r == 10000 then 0 else pos (150000 - pos (rest - 150000) / 2)
  ab + min rest abzug

def erbCharge (t : Transfer) (r : Json) (i : Nat) : Charge :=
  let v := t.statutoryValue
  let (beg, _) := beguenstigt t r
  let ev := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}"
  if flag r "deErbersatzsteuer" && t.kind == .inheritance && str r "relation" != "unrelated" && str r "relation" != "" then
    let half : Transfer := { t with kind := .inheritance, relation := .child, recipientAge := 40, value := (v - exemptPart t r) / 2, assessed := -1, businessValue := 0, prior := [] }
    flatCharge .estate "Erbersatzsteuer (Familienstiftung)" (2 * DeGlobal.erbstTax half) (base := v) (event := ev)
      (statute := "ErbStG § 1 (1) Nr. 4, § 15 (2) S. 3 (two children, twice the allowance), §§ 13a-13c")
  else if flag r "deVerschonungsbedarf" && beg > 26000000 then
    let full := DeGlobal.erbstTax { t with businessValue := 0 }
    let tBeg := full * beg / max 1 v
    let avail := pos (num r "deHeirAvailableWealth")
    flatCharge .estate (DeGlobal.erbst (t.kind == .gift)).name (full - tBeg + min tBeg (avail / 2)) (base := v) (event := ev)
      (statute := "ErbStG § 28a (tax on the begünstigtes Vermögen waived beyond half of the verfügbares Vermögen), § 13b")
  else
    let t' : Transfer := { t with value := pos (v - exemptPart t r), assessed := -1 }
    flatCharge .estate (DeGlobal.erbst (t.kind == .gift)).name (DeGlobal.erbstTax t') (base := v) (event := ev)
      (statute := "ErbStG §§ 13a (1), (2), (10), 13b (1)-(4), (7), 13c, § 19")

def erbCharges (g : CanonGlobal) : List Charge :=
  ((transfersX g).filter (fun (t, _) => t.relation != .charity)).zipIdx.map (fun ((t, r), i) => erbCharge t r i)

/-- concept `lawAsOf` (CXX): the date whose law applies, read on the line, the household or the company (absent: the law of the tax year) -/
def lawAsOf (g : CanonGlobal) : String :=
  strField g.raw "lawAsOf" (strField g.household.raw "lawAsOf" (strField (g.raw.getObjValD "company") "lawAsOf" "9999-12-31"))
def lawBeforeD (g : CanonGlobal) (d : String) : Bool := decide (lawAsOf g < d)
/-! ## Kapitalertragsteuer credit for a company -/
def kapKeys : List String := ["kapEStWithheld"]
def kapCharges (g : CanonGlobal) : List Charge :=
  let j := coJ g
  if g.entity != .company || !has j "kapEStWithheld" then [] else
  let w := pos (num j "kapEStWithheld")
  let certOnly := flag j "kapEStCertificateOnly"
  let withheld := if certOnly && (flag j "pre2012CumExRule" || lawBeforeD g "2012-01-01") then 0 else w
  let fails := !(flag j "pre2016CumCumRule" || lawBeforeD g "2016-01-01") && g.company.dividendsReceived ≥ 20000
    && (intField j "dividendHoldingDays" (num j "holdingDaysAroundDividend") < 45 || num j "minValueRiskBp" < 7000)
  -- only tax levied by deduction is credited (§ 36 (2) Nr. 2, before 2012 as well: "die durch Steuerabzug erhobene
  -- Einkommensteuer"; BGH 28.7.2021, 1 StR 519/20): a certificate for which no tax was withheld gives no credit
  let cr := if fails then withheld * 2 / 5 else withheld
  [flatCharge .cit "Kapitalertragsteuer und SolZ (einbehalten)" withheld (bearer := .withheld) (event := "dividends received")
     (statute := "EStG §§ 43, 44 (1) S. 3 (from 2012 the purchaser's paying agent withholds); SolZG § 3"),
   charge .cit "Anrechnung Kapitalertragsteuer" withheld id (fun _ => 0) (credit := cr) (refundable := true) (event := "dividends received")
     (statute := "EStG § 36 (2) Nr. 2 (tax levied by deduction only, also before 2012: BGH 28.7.2021, 1 StR 519/20), § 36a (three fifths not credited without 45 days and 70 % risk); KStG § 31")]

/-! ## Wegzug (AStG § 6, EU/EEA deferral before 2022) -/
def exitDeferred (r : Json) : Bool := flag r "deemedOnEmigration" && flag r "movedToEuEea" && flag r "pre2022ExitDeferral"
/-- EStG § 17 (holding of at least 1 % within five years; it applies by law to every sale of shares from a 1 % stake,
no election: the `deSection17` flag only marks a sale of a smaller stake from such a holding), § 3 Nr. 40 c, § 3c (2): 60 % of the gain is taxed at the
tariff; § 17 (3): allowance 9.060 € times the share sold, reduced by the gain above 36.100 € times the share. A deemed
sale on emigration (AStG § 6) is taxed alike, unless deferred under the pre-2022 rule. -/
def s17Gain (d : Disposal) : Int :=
  let g := pos d.gain
  let sh := min 10000 (pos d.stakeBp)
  let fb := pos (bp 9060 sh - pos (g - bp 36100 sh))
  bp (pos (g - fb)) 6000
def s17Charges (Y : Yr) (args : List String) (g : CanonGlobal) : List Charge :=
  let rs := arr g.raw "disposals"
  let xs := (g.disposals.zipIdx.map (fun (d, i) => (d, rs.getD i Json.null))).filter
    (fun (d, r) => (d.kind.isShares || flag r "deSection17" || flag r "deemedOnEmigration") && !exitDeferred r && d.stakeBp ≥ 100)
  if xs.isEmpty then [] else
  let x := isum (xs.map (fun (d, _) => s17Gain d))
  let h := hh g
  [flatCharge .pit "ESt und SolZ auf Veräußerungsgewinne nach § 17 EStG (Teileinkünfteverfahren)" (jsonIncomeTax (Y.pit args (addI h "rentalIncome" x)) - jsonIncomeTax (Y.pit args h))
     (base := isum (xs.map (fun (d, _) => d.gain))) (event := "disposals")
     (statute := "EStG § 17 (1)-(3), § 3 Nr. 40 c, § 3c (2); AStG § 6 (1), (4) (deemed sale on emigration, seven instalments)")]


/-! ## Progressionsvorbehalt (EStG § 32b) -/
/- EStG §32b is applied inside the native assessment tariff, before the §31 comparison. No second assessment is booked here. -/

/-! ## Bürgergeld (SGB II) -/
def kidRb (age : Int) : Int := if age ≤ 5 then 357 else if age ≤ 13 then 390 else if age ≤ 17 then 471 else 451
/-- `freibetrag` in cents (SGB II § 41 (2)): 100 EUR, then 20 % up to 520, 30 % up to 1 000 and 10 % up to 1 200 EUR, or
1 500 EUR with at least one minor child (§ 11b (3) S. 3). -/
def freibetragC (grossC : Int) (minorKid : Bool) : Int :=
  let top := if minorKid then 150000 else 120000
  min grossC 10000 + bp (pos (min grossC 52000 - 10000)) 2000 + bp (pos (min grossC 100000 - 52000)) 3000 +
    bp (pos (min grossC top - 100000)) 1000
#guard freibetragC 150000 true == 10000 + 8400 + 14400 + 5000
#guard freibetragC 150000 false == 10000 + 8400 + 14400 + 2000
def freibetrag (gross : Int) (kids : Bool) : Int :=
  let top := if kids then 1500 else 1200
  min gross 100 + bp (pos (min gross 520 - 100)) 2000 + bp (pos (min gross 1000 - 520)) 3000 + bp (pos (min gross top - 1000)) 1000
/-- SGB II §§11,12; BSG 28.02.2024, B 4 AS 22/22 R:
"Anteile an einem Investmentfonds bleiben auch dann Vermögen, wenn ihr Wert steigt."
The amount identifies gains already in capitalGains from fund units owned
before the benefit claim and sold at market value. It does not exempt their
value from the asset test or change income tax. Both 2025/2026 use this
income/asset distinction; their existing benefit rates are unchanged.
Official judgment SHA256 c154b22d5df67b7f4cabfda09235bb710981861d01c5d50aa8d94a3c9bae5a70;
source and conditions: jobs/owndeb/X-5e1cbd68-law.json. -/
def preClaimFundGains (h : Json) : Int :=
  min (pos (num h "capitalGains")) (pos (num h "buergergeldPreClaimFundGains"))

/-- SGB II §§11–12; BA FW 11.60a: “Wertsteigerung von Vermögensgegenständen
(z. B. Aktien, Aktienfonds …)”. Directly held shares are separate from fund units. -/
def preClaimAssetGains (h : Json) : Int :=
  let funds := preClaimFundGains h
  let shares := ((jv h "buergergeldPreClaimShareGains").getNat?).toOption.getD 0
  if funds + (shares : Int) ≤ pos (num h "capitalGains") then funds + shares else funds

def basicSupportSoleReceiptScope (Y : Yr) (h : Json) : Bool := Id.run do
  let [adult] := arr h "adults" | return false
  return (Y.y == 2025 || Y.y == 2026) && (arr h "children").isEmpty &&
    18 ≤ num adult "age" && num adult "age" < 65 &&
    ["wages", "selfEmployment", "pension", "tariffInterest"].all (fun key => num adult key == 0) &&
    num h "capitalGains" == preClaimAssetGains h

/-- SGB II §11(2); Bürgergeld-V/GrusiGV §1(1) Nr.3 “100,00 Euro kalenderjährlich”,
§6(1) Nr.1 “30 Euro monatlich”. The 2026 reform, Art.11(14), changes the title and §1(1) Nr.9 only.
Full-year sole ordinary gross yields, no tax paid on them, costs or other deductions. -/
def monthlyYieldBenefit (Y : Yr) (h : Json) (need : Int) : Option Int := do
  guard (basicSupportSoleReceiptScope Y h && flag h "buergergeldFullYearSoleGrossYields" && num h "rentalIncome" == 0 &&
    num h "interest" ≥ 0 && num h "dividends" ≥ 0)
  let receipts ← (arr h "buergergeldGrossYieldsByMonth").mapM (fun value => value.getInt?.toOption)
  guard (receipts.length == 12 && receipts.all (fun amount => amount ≥ 0) &&
    isum receipts == num h "interest" + num h "dividends")
  let (_, benefit) := receipts.foldl (fun (state : Int × Int) amount =>
    let used := min state.1 amount
    (state.1 - used, state.2 + pos (need - pos (amount - used - 30)))) (100, 0)
  return benefit

/-- SGB II §§11,11b; Bürgergeld-V/GrusiGV §6(1) Nr.1: “30 Euro monatlich” for an adult.
Confirmed sole private rent after necessary expenses, stable need, no taxes or contributions paid
from it or competing deduction, and equal monthly receipts in cents throughout the claim year. -/
def regularRentBenefit (Y : Yr) (h : Json) (need : Int) : Option Int := do
  let rent ← (jv h "rentalIncome").getNat?.toOption
  guard (basicSupportSoleReceiptScope Y h && flag h "buergergeldFullYearSoleRegularNetRent" &&
    num h "interest" == 0 && num h "dividends" == 0 && (rent * 100) % 12 == 0)
  return pos (12 * need - pos ((rent : Int) - 12 * 30))

/-- SGB II §7a, RV-Altersgrenzenanpassungsgesetz Art. 2 Nr. 3, both keys:
“vor dem 1. Januar 1947 ... 65. Lebensjahres”; 1947–1958 one additional month per cohort
(“1958 | 12 | 66 Jahren”), thereafter two (“1959 | 14 | 66 Jahren und 2 Monaten”)
up to “ab 1964 | 24 | 67 Jahren”. -/
def basicSupportAgeLimitMonths (birthYear : Int) : Int :=
  65 * 12 + (if birthYear ≤ 1958 then pos (birthYear - 1946)
             else min 24 (12 + 2 * (birthYear - 1958)))

/-- SGB II §§7(1) Nr.1, 7(2), 7a: bounds on months up to the age limit, not a
decision about other eligibility conditions. A recorded age can be attained at
any point in the assessment year; do not assume a birthday or a pension type. -/
structure BasicSupportAgeBounds where
  leastMonths : Int
  mostMonths : Int
  inconsistent : Bool

def basicSupportAgeWindow (Y : Yr) (h : Json) : Option BasicSupportAgeBounds := do
  guard ((Y.y == 2025 || Y.y == 2026) && (arr h "children").isEmpty)
  let [adult] := arr h "adults" | none
  let year : Int := Y.y
  let birth := (jv adult "birthYear").getNat?.toOption.map Int.ofNat
  let age := (jv adult "age").getNat?.toOption.map Int.ofNat
  let invalid := (has adult "birthYear" && birth.isNone) || (has adult "age" && age.isNone)
  let disagreement := match birth, age with
    | some born, some years => born != year - years && born != year - years - 1
    | _, _ => false
  let (earliest, latest) ← match birth, age with
    | some born, some years => if disagreement then some (year - years - 1, year - years) else some (born, born)
    | some born, none => some (born, born)
    | none, some years => some (year - years - 1, year - years)
    | none, none => none
  guard (0 < earliest && latest ≤ year)
  let months := fun born offset => min 12 (pos (12 * (born - year) + offset + basicSupportAgeLimitMonths born))
  return ⟨months earliest 0, months latest 12, invalid || disagreement⟩

def buergergeld (Y : Yr) (pj : Json) (h : Json) : Int :=
  if !flag h "buergergeldClaim" then 0 else
  let months := ((basicSupportAgeWindow Y h).map (·.mostMonths)).getD 12
  if months == 0 then 0 else
  let as := arr h "adults"
  let kids := (arr h "children").map (fun c => num c "age")
  let couple := as.length ≥ 2
  let rb := (if couple then 2 * 506 else 563) + isum (kids.map kidRb)
  let young := (kids.filter (· < 7)).length
  let mehr := if !couple && kids.length > 0 then
      (if young ≥ 1 || (kids.filter (· < 16)).length ≥ 2 then bp 563 3600 else min (bp 563 6000) (bp 563 1200 * kids.length)) else 0
  let need := rb + mehr + pos (num h "buergergeldHousingCosts") / 12
  -- SGB II § 41 (2): «Berechnungen werden auf zwei Dezimalstellen durchgeführt» (cents, half up)
  let c12 := fun (x : Int) => (200 * x + 12) / 24
  let mehrC := if !couple && kids.length > 0 then
      (if young ≥ 1 || (kids.filter (· < 16)).length ≥ 2 then bp 56300 3600 else min (bp 56300 6000) (bp 56300 1200 * kids.length)) else 0
  let needC := 100 * rb + mehrC + c12 (pos (num h "buergergeldHousingCosts"))
  let grossC := c12 (isum (as.map (fun a => num a "wages" + num a "selfEmployment")))
  let allIncome := isum (as.map (fun a => num a "wages" + num a "selfEmployment" + num a "pension" +
    num a "tariffInterest" - pos (num a "tariffInterestExpenses"))) +
    pos (num h "interest") + pos (num h "dividends") + pos (num h "rentalIncome") +
    pos (num h "capitalGains" - preClaimAssetGains h) -- SGB II §§11,12: existing assets
  let netC := c12 (pos (allIncome - jsonIncomeTax pj - num pj "employeeSocial"))
  -- § 11b (3) S. 3: 1 500 EUR only «mit mindestens einem minderjährigen Kind»
  let incC := pos (netC - freibetragC grossC ((kids.filter (· < 18)).length > 0)) +
    100 * (if Y.y == 2025 then 255 else 259) * kids.length
  ((monthlyYieldBenefit Y h need).orElse (fun _ => regularRentBenefit Y h need)).getD ((pos (needC - incC) * months + 50) / 100)

/-! ## Assembly -/
def unlessF (f : Family) (p : CanonGlobal → Bool) (alt : List String → CanonGlobal → List Charge → List Charge) : Family :=
  { f with run := fun args g prev => if p g then alt args g prev else f.run args g prev }

theorem unlessF_off (f : Family) (p : CanonGlobal → Bool)
    (alt : List String → CanonGlobal → List Charge → List Charge) (args : List String) (g : CanonGlobal)
    (prev : List Charge) (h : p g = false) : (unlessF f p alt).run args g prev = f.run args g prev := by
  simp [unlessF, h]

def overrideF (f : Family) : Family :=
  if f.name == "4300 ErbSt" then unlessF f erbOverride (fun _ g _ => erbCharges g)
  else f

def extraFamily (Y : Yr) (soc : List Family) : Family :=
  { name := "optional inputs (Dienstwagen, Kapitalertragsteuer credit)", covers := [],
    run := fun args g _ => if g.entity == .company then kapCharges g else carCharges Y soc args g ++ s17Charges Y args g }

def wrap (Y : Yr) (m : GlobalModel) : GlobalModel :=
  { m with
    pit := fun args c =>
      let pj := m.pit args c
      if !has c.raw "buergergeldClaim" then pj else
      -- SGB II §11b: use deductions of the income still counted for benefits;
      -- the original PIT output below continues to include the fund gain.
      let assetGain := preClaimAssetGains c.raw
      let benefitPit := if assetGain == 0 then pj else
        Y.pit args (addI c.raw "capitalGains" (-assetGain))
      let v := buergergeld Y benefitPit c.raw
      (pj.setObjVal! "benefits" (toJson (num pj "benefits" + v))).setObjVal! "benefitsAdded"
        (Json.mkObj [("buergergeld", toJson v), ("statute", Json.str "SGB II §§ 7, 9, 11, 11b (2)-(3), 19-22; RBEG/Regelbedarfe 2025 and 2026 (563/506/471/390/357 EUR); BKGG § 6 (Kindergeld 255/259 EUR as income of the child)")]),
    families := m.families.map overrideF ++ [extraFamily Y (m.families.filter (·.name == "2200/3000 employer contributions"))],
    unsupported := fun args g =>
      let u := m.unsupported args g ++ carPensionUnsupported Y args g ++ -- SGB VI §§6(1b),168(1)1b
        (if flag g.household.raw "buergergeldClaim" then
          ["1100 incomplete: basic-support asset eligibility, dated asset allowances and local reasonable housing costs are not fully computed"] ++
          (match basicSupportAgeWindow Y g.household.raw with
           | some window => (if window.inconsistent then ["SGB II §7a: invalid or conflicting age and birth year; using the valid age if available, otherwise the valid birth year"] else []) ++
               (if window.leastMonths < window.mostMonths then
                 [s!"SGB II §7a: month of reaching the age limit is not determined; the annual estimate uses the maximum {window.mostMonths} of {window.leastMonths}–{window.mostMonths} possible months before exclusion"] else [])
           | none => []) ++
          (if has g.household.raw "buergergeldPreClaimShareGains" &&
              ((jv g.household.raw "buergergeldPreClaimShareGains").getNat?.isOk == false || preClaimAssetGains g.household.raw - preClaimFundGains g.household.raw != num g.household.raw "buergergeldPreClaimShareGains") then
            ["Basic support: direct-share appreciation must be a nonnegative amount distinct from fund gains and within total gains"] else []) ++
          (if (flag g.household.raw "buergergeldFullYearSoleGrossYields" || has g.household.raw "buergergeldGrossYieldsByMonth") && (monthlyYieldBenefit Y g.household.raw 0).isNone then
            ["Basic support: monthly gross capital yields not assessed separately; requires full-year single-adult sole-yield facts and twelve reconciled nonnegative monthly amounts"] else []) ++
          (if flag g.household.raw "buergergeldFullYearSoleRegularNetRent" && (regularRentBenefit Y g.household.raw 0).isNone then
            ["Basic support: regular net rent not assessed separately; requires confirmed sole equal monthly receipts in cents for a full-year single adult"] else []) else [])
      if erbOverride g then u.filter (fun s => s != "ErbStG § 13 (1) Nr. 4b/4c family home and §§ 13a-13c business reliefs not modelled") else u }

def y25 : Yr := { y := 2025, pit := lineOf DeGlobal.fullModel }
def y26 : Yr := { y := 2026, pit := lineOf DeGlobal.Y2026.model }
def model25 : GlobalModel := wrap y25 DeGlobal.fullModel
def model26 : GlobalModel := wrap y26 DeGlobal.Y2026.model
def dated : DatedModel := { base := model25, years := [model26] }

#guard carBenefit (Json.mkObj [("carListPrice", toJson (45050 : Int)), ("carFuelType", Json.str "petrol")]) == 5400
#guard carBenefit (Json.mkObj [("carListPrice", toJson (45000 : Int)), ("carFuelType", Json.str "electric")]) == 1350
#guard (beguenstigt { kind := .inheritance, value := 10000000, relation := .child, businessValue := 10000000 } Json.null) == (10000000, 0)

end DeGlobal.Cover
