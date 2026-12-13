import ChGlobal.Pit
import ChGlobal.Corporate
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Switzerland (Zurich): optional inputs read by the 2025 model and the 2026 key (absent by default)

| Key | Provision |
|---|---|
| company `patentBoxIncome` {amount, nexusBp}, `rdExpenses` | StHG arts. 24a-24b (patent box), 25a (R&D deduction), 25b (relief limit 70 %); StG ZH §§ 64a (90 % relief), 65a (50 % extra deduction), 65b (70 %): cantonal and municipal profit tax only |
| company `holdingStatusBefore2020` | no effect (NVG, 2026-11-25): StHG art. 28 Abs. 2-4 were repealed on 1 January 2020 (STAF) and art. 78g Abs. 1 taxes the hidden reserves of a former status company separately only "innert den nächsten fünf Jahren" (to the end of 2024), so nothing of the status reaches 2025 or 2026; the key is read and ignored |
| consumption[] `freeport` | ZG arts. 62-66 (open customs warehouses and free warehouses: goods not imported), MWSTG arts. 23 Abs. 3, 53 Abs. 1 (no import VAT while stored) |
| household `premiumSubsidy` {amount, incomeLimit} | KVG art. 65; EG KVG ZH §§ 17-18 (premium reduction paid when the determining income is at most the limit) |

A line without these keys gives the same output as before (compat evidence: cover/WA/compat/CH.txt). "As if" amounts
are the released model's own total on the line with the stated change, less its total on the line as given.
-/

namespace ChGlobal.Cover
open TaxKernel TaxKernel.Global Lean

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []
def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok .null => false | .ok _ => true | .error _ => false
def co (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def bp (x r : Int) : Int := divR .down (x * r) BP
def adultsOf (g : CanonGlobal) : List Json := arr (g.household.raw.getObjValD TaxKernel.K.«adults».name)
def flagged (g : CanonGlobal) (f : String) : Bool := (strList (co g) "flags").contains f

/-- The line with adult `i`'s `wages` / `selfEmployment` / `pension` set by `f` (the HouseholdLine, its raw line and the
household object of the global line). -/
def setAdult (g : CanonGlobal) (i : Nat) (k : String) (f : Int → Int) : CanonGlobal :=
  let upd (a : Adult) : Adult :=
    if k == "wages" then { a with wages := f a.wages } else if k == "selfEmployment" then { a with selfEmployment := f a.selfEmployment }
    else { a with pension := f a.pension }
  let rawAdults (j : Json) : Json := match j.getObjValD TaxKernel.K.«adults».name with
    | .arr xs => j.setObjVal! TaxKernel.K.«adults».name (Json.arr (xs.toList.zipIdx.map (fun (aj, n) =>
        if n == i then aj.setObjVal! k (toJson (f (intField aj k))) else aj)).toArray)
    | _ => j
  let c := g.household
  let c := { c with adults := c.adults.zipIdx.map (fun (a, n) => if n == i then upd a else a), raw := rawAdults c.raw }
  let r := match g.raw.getObjVal? TaxKernel.K.«household».name with
    | .ok h => g.raw.setObjVal! TaxKernel.K.«household».name (rawAdults h)
    | .error _ => g.raw
  { g with household := c, raw := r }

/-- The released model's total on `g'` less its total on `g`. -/
def asIf (m : GlobalModel) (args : List String) (g g' : CanonGlobal) : Int :=
  (m.computeGlobal args g').total - (m.computeGlobal args g).total

def withProfit (g : CanonGlobal) (p : Int) : CanonGlobal :=
  { g with company := { g.company with profit := p }, raw := match g.raw.getObjVal? TaxKernel.K.«company».name with
    | .ok c => g.raw.setObjVal! TaxKernel.K.«company».name (c.setObjVal! TaxKernel.K.«profit».name (toJson p)) | .error _ => g.raw }


def relief (g : CanonGlobal) : Int :=
  let c := co g
  let pb := c.getObjValD TaxKernel.K.«patentBoxIncome».name
  let box := if TaxKernel.K.«patentBoxIncome».has c then bp (bp (pos (TaxKernel.K.«amount».int pb)) (clamp 0 BP (TaxKernel.K.«nexusBp».int pb BP))) 9000 else 0
  let rd := bp (pos (TaxKernel.K.«rdExpenses».int c)) 5000
  min (box + rd) (bp (pos g.company.profit) 7000)

def keyed (g : CanonGlobal) : Bool :=
  (g.entity == .company && (TaxKernel.K.«patentBoxIncome».has (co g) || TaxKernel.K.«rdExpenses».has (co g)))
  || (arr (g.raw.getObjValD TaxKernel.K.«consumption».name)).any (fun s => TaxKernel.K.«freeport».bool s) || TaxKernel.K.«premiumSubsidy».has g.household.raw

def withoutFreeport (g : CanonGlobal) : CanonGlobal :=
  let js := arr (g.raw.getObjValD TaxKernel.K.«consumption».name)
  if js.length != g.consumption.length then g else
  { g with consumption := ((g.consumption.zip js).filter fun (_, j) => !TaxKernel.K.«freeport».bool j).map (·.1) }

def wrapFam (f : Family) : Family :=
  if f.covers.contains .cit then
    { f with run := fun a g p =>
        if !keyed g || g.entity != .company then f.run a g p else
        let cs := f.run a g p
        let cs2 := f.run a (withProfit g (g.company.profit - relief g)) p
        cs.filter (fun ch => ch.oecd != .cit || ch.level == .central) ++ cs2.filter (fun ch => ch.oecd == .cit && ch.level != .central) }
  else if f.covers.contains .vat || f.covers.contains .goodsOther then
    { f with run := fun a g p => if keyed g then f.run a (withoutFreeport g) p else f.run a g p }
  else f

def subsidy (c : HouseholdLine) : Int :=
  let s := c.raw.getObjValD TaxKernel.K.«premiumSubsidy».name
  if !TaxKernel.K.«premiumSubsidy».has c.raw || c.gross > TaxKernel.K.«incomeLimit».int s 0 then 0 else pos (TaxKernel.K.«amount».int s)


/-- Federal premium stamp duty on a domestic policyholder's policy with a foreign
insurer outside federal supervision. The input states the policy class and insurer status. -/
def insuranceLevies25 : List RecordLevy :=
  [{ list := .documents, oecd := .transactions, tax := "Versicherungsprämienabgabe",
     kinds := ["insurancePolicy"],
     conds := [.text TaxKernel.K.«role» ["holder"], .text TaxKernel.K.«counterparty» ["nonResident"],
               .flag TaxKernel.K.«foreignInsurerUnsupervised» true, .text TaxKernel.K.«class» ["general"]],
     base := .field "amount", rate := { bands := [{ rateNum := 5 }], rateDen := 100 },
     entity := some .household,
     statute := "Stempelabgabengesetz (SR 641.10) arts. 21(b), 23, 24(1), 25: 5% cash premium; art. 22 health, accident, periodic life, cargo and reinsurance exemptions" },
   { list := .documents, oecd := .transactions, tax := "Versicherungsprämienabgabe",
     kinds := ["insurancePolicy"],
     conds := [.text TaxKernel.K.«role» ["holder"], .text TaxKernel.K.«counterparty» ["nonResident"],
               .flag TaxKernel.K.«foreignInsurerUnsupervised» true, .text TaxKernel.K.«class» ["life_single_redeemable"]],
     base := .field "amount", rate := { bands := [{ rateNum := 25 }], rateDen := 1000 },
     entity := some .household,
     statute := "Stempelabgabengesetz (SR 641.10) arts. 21(b), 23, 24(1), 25: 2.5% life cash premium; art. 22 periodic and nonredeemable life exemptions" },
   { list := .documents, oecd := .transactions, tax := "Versicherungsprämienabgabe (exempt)",
     kinds := ["insurancePolicy"],
     conds := [.text TaxKernel.K.«role» ["holder"], .text TaxKernel.K.«counterparty» ["nonResident"],
               .flag TaxKernel.K.«foreignInsurerUnsupervised» true,
               .text TaxKernel.K.«class» ["health", "accident", "life_periodic", "life_nonredeemable", "reinsurance", "cargo", "hail", "unemployment", "livestock"]],
     base := .field "amount", rate := { bands := [{ rateNum := 0 }], rateDen := 100 },
     entity := some .household,
     statute := "Stempelabgabengesetz (SR 641.10) art. 22: named exempt premium categories" }]


/-- Premiums in the domestic portfolio of a Swiss supervised or public-law insurer;
`insurerTaxable` explicitly attests the Article 21(a) insurer status. -/
def insuranceIssuerLevies25 : List RecordLevy :=
  [{ list := .documents, oecd := .transactions, tax := "Versicherungsprämienabgabe",
     kinds := ["insurancePolicy"],
     conds := [.text TaxKernel.K.«role» ["issuer"], .flag TaxKernel.K.«domesticInsurancePortfolio» true,
               .flag TaxKernel.K.«insurerTaxable» true, .text TaxKernel.K.«class» ["general"]],
     base := .field "amount", rate := { bands := [{ rateNum := 5 }], rateDen := 100 },
     entity := some .company,
     statute := "Stempelabgabengesetz (SR 641.10) arts. 21(a), 23, 24(1), 25: taxable insurer, 5% cash premium; art. 22 exemptions" },
   { list := .documents, oecd := .transactions, tax := "Versicherungsprämienabgabe",
     kinds := ["insurancePolicy"],
     conds := [.text TaxKernel.K.«role» ["issuer"], .flag TaxKernel.K.«domesticInsurancePortfolio» true,
               .flag TaxKernel.K.«insurerTaxable» true, .text TaxKernel.K.«class» ["life_single_redeemable"]],
     base := .field "amount", rate := { bands := [{ rateNum := 25 }], rateDen := 1000 },
     entity := some .company,
     statute := "Stempelabgabengesetz (SR 641.10) arts. 21(a), 23, 24(1), 25: taxable insurer, 2.5% qualifying life cash premium; art. 22 exemptions" },
   { list := .documents, oecd := .transactions, tax := "Versicherungsprämienabgabe (exempt)",
     kinds := ["insurancePolicy"],
     conds := [.text TaxKernel.K.«role» ["issuer"], .flag TaxKernel.K.«domesticInsurancePortfolio» true,
               .flag TaxKernel.K.«insurerTaxable» true,
               .text TaxKernel.K.«class» ["health", "accident", "life_periodic", "life_nonredeemable", "reinsurance", "cargo", "hail", "unemployment", "livestock"]],
     base := .field "amount", rate := { bands := [{ rateNum := 0 }], rateDen := 100 },
     entity := some .company,
     statute := "Stempelabgabengesetz (SR 641.10) art. 22: named exempt premium categories" }]

def insuranceFamily25 : Family :=
  recordLevyFamily "4400 Versicherungsprämienabgabe" (insuranceLevies25 ++ insuranceIssuerLevies25)


/-- StG (SR641.10) Art13(1), official consolidation1January2024, latest
published version for2025 and2026: "sofern eine der Vertragsparteien oder
einer der Vermittler Effektenhändler nach Absatz3 ist". The four explicit
false flags attest that neither party nor any intermediary has that status;
no status is inferred from an absent or unreadable flag. This branch books
zero only for that stated profile. Dealer-present tariffs remain separate.
Official source/version/hash and conditions: owners/CH/SECURITIES_ZERO_SOURCE.md. -/
def securitiesNoDealerLevy : RecordLevy :=
  { list := .securitiesTrades, oecd := .transactions,
    tax := "Eidgenössische Umsatzabgabe",
    conds := [.flag TaxKernel.K.«dealer» false, .flag TaxKernel.K.«buyerDealer» false,
              .flag TaxKernel.K.«sellerDealer» false, .flag TaxKernel.K.«intermediaryDealer» false],
    base := .field "value", rate := { bands := [{ rateNum := 0 }], rateDen := 1 },
    statute := "StG (SR641.10) Art13(1),(3), consolidation1January2024 in force2025/2026: no party or intermediary is an Effektenhändler; explicit status flags" }

def securitiesNoDealerFamily : Family :=
  recordLevyFamily "4400 Eidgenössische Umsatzabgabe without dealer" [securitiesNoDealerLevy]

def securitiesNoDealerNotes (g : CanonGlobal) : List String :=
  if (arr (g.raw.getObjValD TaxKernel.K.«securitiesTrades».name)).any (fun r =>
      match r.getObjVal? TaxKernel.K.«dealer».name with
      | .ok (.bool false) => true
      | _ => false) then
    recordLevyNotes [securitiesNoDealerLevy] g
  else []

/-- Ordinary assessed cantonal income, tax year2026. The caller certifies a full-year
resident assessment with the final taxable income and tariff already resolved.
LU StG620 §57 and annual tariff table17September2025; §§230-232 personal tax.
BE StG661.11 art.42, version1January2026. OW StG641.4 arts.38,56,67.
Annual multipliers: LU state1.45, Luzern1.45/Horw1.40; BE state2.975,
Bern1.54; OW state3.25, Sarnen3.86 including GDB740.2 art.8 supplements.
Original quotations, source hashes, limits and year controls: Y26D/FIXES.md.
No deduction or valuation is inferred from wages. Church tax, partial-year,
cross-jurisdiction rates and special receipts are outside this profile. -/
def incomeAssessment26 (y : Nat) (args : List String) (c : HouseholdLine) : Bool :=
  let cc := TaxKernel.K.«chIncomeCanton».str c.raw
  let city := TaxKernel.K.«chIncomeMunicipality».str c.raw
  let tariff := TaxKernel.K.«chIncomeTariff».str c.raw
  y == 2026 && args.isEmpty && TaxKernel.K.«chIncomeAssessmentConfirmed».bool c.raw &&
  (c.int? "chIncomeTaxable").isSome && TaxKernel.K.«chIncomeTaxable».int c.raw >= 0 &&
  c.children.isEmpty && c.adults.all (fun a => a.age >= 18 && a.age < 64 &&
    a.selfEmployment == 0 && a.pension == 0) &&
  ((c.adults.length == 1 && !c.married && tariff == "single") ||
   (c.adults.length == 2 && c.married && tariff == "joint")) &&
  TaxKernel.K.«capitalWithdrawal».int c.raw == 0 &&
  c.interest == 0 && c.dividends == 0 && c.rentalIncome == 0 && c.capitalGains == 0 &&
  (TaxKernel.K.«church».str c.raw == "" || TaxKernel.K.«church».str c.raw == "none") &&
  ((cc == "LU" && (city == "1061" || city == "1058") &&
    TaxKernel.K.«chPersonalTaxLiableConfirmed».bool c.raw) ||
   (cc == "BE" && city == "351") ||
   (cc == "SZ" && city == "1372" && (!c.married || TaxKernel.K.«chIncomeTaxable».int c.raw % 1900 == 0)) ||
   (cc == "OW" && city == "1407" && TaxKernel.K.«chOrdinaryTaxNotReplacedConfirmed».bool c.raw))

def luIncomeTicks26 (joint : Bool) (b : Int) : Int :=
  if joint then
    if b > 1425500 then b * 560 else
      (Schedule.ofList [(0,0),(19900,50),(24000,150),(25000,250),
        (26200,300),(28300,350),(32500,450),(99200,500),
        (138100,550),(159200,580)]).ticks b
  else if b > 2096800 then b * 570 else
    (Schedule.ofList [(0,0),(9900,50),(12300,100),(15500,200),
      (16700,300),(17900,400),(20800,450),(25100,500),
      (110100,525),(163900,550),(190100,580)]).ticks b

def beIncomeTicks26 (joint : Bool) (b : Int) : Int :=
  (if joint then
    Schedule.ofList [(0,155),(3300,165),(6600,285),(16400,365),
      (32500,380),(59400,430),(86300,485),(113200,520),
      (140100,570),(181800,585),(236100,595),(290400,620),
      (344700,640),(486000,650)]
   else
    Schedule.ofList [(0,195),(3300,290),(6600,360),(16400,415),
      (32500,445),(59400,500),(86300,560),(113200,575),
      (140100,590),(167000,605),(193900,615),(231600,630),
      (318500,640),(470600,650)]).ticks b

def szIncomeTicks26 (state : Bool) (b : Int) : Int :=
  if state && b > 433500 then b * 500
  else if !state && b > 258800 then b * 365 else
    (Schedule.ofList [(0,25),(1500,50),(2800,75),(3900,100),
      (4900,125),(5900,150),(7000,175),(8300,200),(10100,225),
      (12500,250),(16100,275),(22000,300),(30200,325),(40700,350),
      (52300,365),(61600,390),(258800,700)]).ticks b

/-- StG SZ §36(2): apply the rate at income/1.9 to the full jointly assessed
income. The caller restricts the base to multiples of1900CHF so that both
the original and divided bases are exact hundreds; no division rounding is
inferred. This support boundary is not a legal income quantum. -/
def szAssessedIncomeTicks26 (state joint : Bool) (b : Int) : Int :=
  if joint then szIncomeTicks26 state (b * 10 / 19) * 19 / 10
  else szIncomeTicks26 state b

def regionalIncomeStatute26 (cc : String) : String :=
  if cc == "LU" then "LU StG620 §§57,62,230-232; official2026 tariff17September2025 and definitive state/municipal units; Luzern1061/Horw1058; final assessed taxable income and personal-tax liability confirmed"
  else if cc == "BE" then "BE StG661.11 art.42 version2026; state2.975 and CityBern351 1.54 units; final ordinary assessed taxable income"
  else if cc == "SZ" then "SZ StG172.200 §§36,36a,250j; SRSZ1February2026; ordinary single assessment, state110%/Schwyz1372 city175% official2026 annual rate table; no church"
  else "OW StG GDB641.4 arts.38,56,67; GDB740.2 art.8; official2026 units12January2026 state3.25/Sarnen1407 3.86; ordinary-tax non-replacement confirmed"

def regionalIncome26 (y : Nat) (args : List String) (c : HouseholdLine) (j : Json) : Json :=
  if !incomeAssessment26 y args c then j else
  let cc := TaxKernel.K.«chIncomeCanton».str c.raw
  let city := TaxKernel.K.«chIncomeMunicipality».str c.raw
  let b := toMultiple .down 100 (pos (TaxKernel.K.«chIncomeTaxable».int c.raw))
  let ticks := if cc == "LU" then luIncomeTicks26 c.married b
    else if cc == "BE" then beIncomeTicks26 c.married b
    else if cc == "SZ" then szAssessedIncomeTicks26 true c.married b else b * 180
  let cityTicks := if cc == "SZ" then szAssessedIncomeTicks26 false c.married b else ticks
  let state : Int := if cc == "LU" then 14500 else if cc == "BE" then 29750 else if cc == "SZ" then 11000 else 32500
  let cityUnits : Int := if cc == "LU" then (if city == "1061" then 14500 else 14000)
    else if cc == "BE" then 15400 else if cc == "SZ" then 17500 else 38600
  let regionalStatute := if cc == "SZ" && c.married then
    "SZ StG172.200 §§9,36(2)-(3),36a,53,250j; SRSZ1February2026; ordinary joint final assessment, divisor1.9; state110%/Schwyz1372 city175% official2026 annual parameters; no church" else regionalIncomeStatute26 cc
  let personal : Int := if cc == "LU" then 50 else 0
  let due := divR .halfUp (ticks * state + cityTicks * cityUnits) 100000000 + personal
  let detail := match j.getObjValD TaxKernel.K.«detail».name with
    | .obj xs => Json.mkObj (xs.toList.filter fun (k, _) =>
        !( ["zhTaxable", "zhSimpleTaxRp", "cantonTaxRp", "cityTaxRp", "churchTaxRp", "personalTax"].contains k))
    | _ => Json.mkObj []
  let detail := detail.setObjVal! TaxKernel.K.«regionalIncome26».name (toJson true)
    |>.setObjVal! TaxKernel.K.«incomeCanton».name (toJson cc)
    |>.setObjVal! TaxKernel.K.«incomeMunicipality».name (toJson city)
    |>.setObjVal! TaxKernel.K.«cantonalTaxableIncome».name (toJson b)
    |>.setObjVal! TaxKernel.K.«cantonalSimpleTaxTicks».name (toJson ticks)
    |>.setObjVal! TaxKernel.K.«cantonTaxRp».name (toJson (divR .halfUp (ticks * state) 1000000))
    |>.setObjVal! TaxKernel.K.«cityTaxRp».name (toJson (divR .halfUp (cityTicks * cityUnits) 1000000))
    |>.setObjVal! TaxKernel.K.«churchTaxRp».name (toJson (0 : Int))
    |>.setObjVal! TaxKernel.K.«personalTax».name (toJson personal)
    |>.setObjVal! TaxKernel.K.«regionalIncomeStatute».name (toJson regionalStatute)
  let detail := if cc == "SZ" then detail.setObjVal! TaxKernel.K.«citySimpleTaxTicks».name (toJson cityTicks) else detail
  let detail := if cc == "SZ" && c.married then
    detail.setObjVal! TaxKernel.K.«szJointRateBase».name (toJson (b * 10 / 19))
      |>.setObjVal! TaxKernel.K.«szJointDivisorNumerator».name (toJson (19 : Int))
      |>.setObjVal! TaxKernel.K.«szJointDivisorDenominator».name (toJson (10 : Int))
    else detail
  let notes := (arr (j.getObjValD TaxKernel.K.«unsupported».name)) ++
    (if cc == "SZ" && c.married then [toJson "SZ joint2026: declared final full-year ordinary joint assessment under StG §§9/53. Divisor1.9 under§36(2); this implementation supports final bases divisible by1900CHF so both original and divided bases are exact hundreds. This is a support limit, not a statutory income quantum. Other joint bases and intermediate rate/base rounding remain uncomputed by this profile; existing whole-CHF output is presentation, not certified collection rounding."] else []) ++
    [toJson "Regional2026 income profile: declared final full-year ordinary taxable income; single/joint tariff eligibility certified, no children or other dependants, church tax, special receipts or cross-cantonal allocation; federal assessment and social contributions retain their existing scope. CHF100 truncation; combined state/municipal income tax rounded half up to contract wholeCHF. Deductions not recomputed."]
  j.setObjVal! TaxKernel.K.«localIncomeTax».name (toJson due) |>.setObjVal! TaxKernel.K.«detail».name detail
    |>.setObjVal! TaxKernel.K.«unsupported».name (Json.arr notes.toArray)

def wrapModel (y : Nat) (m : GlobalModel) : GlobalModel :=
  { m with
    pit := fun args c =>
      let j := regionalIncome26 y args c (m.pit args c)
      if !TaxKernel.K.«premiumSubsidy».has c.raw then j else
      match j with
      | .obj _ => j.setObjVal! TaxKernel.K.«benefits».name (toJson (TaxKernel.K.«benefits».int j + subsidy c))
      | _ => j,
    pitCharges := fun j =>
      let detail := j.getObjValD TaxKernel.K.«detail».name
      (m.pitCharges j).map fun ch =>
        if TaxKernel.K.«regionalIncome26».bool detail && ch.isId legacyLocalIncomeTaxId then
          { ch with statute := TaxKernel.K.«regionalIncomeStatute».str detail }
        else ch,
    families := m.families.map wrapFam ++ [securitiesNoDealerFamily] ++ (if y == 2025 then [insuranceFamily25] else []),
    unsupported := fun a g => m.unsupported a g ++ securitiesNoDealerNotes g ++ (if y == 2025 && TaxKernel.K.«documents».has g.raw then recordLevyNotes (insuranceLevies25 ++ insuranceIssuerLevies25) g else []) ++ (if keyed g then ["optional inputs: patent box and R&D relief on the cantonal and municipal profit tax only (Zurich), within the 70 % limit; premium subsidy paid as given when the household's gross income is within the limit"] else []) }

end ChGlobal.Cover


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : ChGlobal.Cover.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : ChGlobal.Cover.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : ChGlobal.Cover.bp 10000 1 = 1 := by decide
-- B1 helper tests: end
