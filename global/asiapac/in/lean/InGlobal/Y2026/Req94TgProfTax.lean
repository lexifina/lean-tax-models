import TaxKernel.Global
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# India (Telangana, 2026): Profession Tax — First Schedule Entries 8, 20, 39 and 40

Sub-national level and place: State level (`Level.state`), State of Telangana (`IN-TG`).
Tax year in force: 2026 (fixed annual INR statutory amounts; not indexed annually).
OECD heading: `5200` (`Oecd.useOfGoods` — taxes on use of goods and permission to perform activities / business
and professional licences).

## Official primary statutory sources (Commercial Taxes Department, Government of Telangana)
1. Telangana Tax on Professions, Trades, Callings and Employments Act, 1987 — First Schedule (as amended up to date):
   - URL: `https://www.tgct.gov.in/tgportal/AllActs/APPT/APPTSchedule.aspx`
   - Fetched: 2026-12-04T16:07Z; SHA-256: `4e90b7db26dfab6aab019e8c29d88a9aba5212e29bf5b4dd396dba54e74db2e6`.
2. Section 4 (Levy and charge of Tax):
   - URL: `https://www.tgct.gov.in/tgportal/AllActs/APPT/APPTAct/04Levy.html`
   - Fetched: 2026-12-04T16:07Z; SHA-256: `9e3bbc48048eead8a0e35c06dfe1804b8ca52b9aef9f1fa3dcc0d7f3cd5005f4`.
3. Section 2 (Definitions — s. 2(j) "person"):
   - URL: `https://www.tgct.gov.in/tgportal/AllActs/APPT/APPTAct/02Definitions.html`
   - Fetched: 2026-12-04T16:07Z; SHA-256: `aab998c19d363bbc0d061c8f5852f31417b3e784750bbf8f5e008975e1b5f1a1`.
4. Section 31 (Power to Exempt):
   - URL: `https://www.tgct.gov.in/tgportal/AllActs/APPT/APPTAct/31Power.html`
   - Fetched: 2026-12-04T16:08Z; SHA-256: `919966e1fbb2fce27195593b46ec7e3576950459e0f799a42e1b2340997ec973`.
5. GOs & Notifications index (confirming no amendment replacing the APVAT Act 2005 wording up to 2026;
   latest listed order is G.O.Ms.No. 30 dated 08-03-2021):
   - URL: `https://www.tgct.gov.in/tgportal/AllActs/APPT/Gos_Notifications.aspx`
   - Fetched: 2026-12-04T16:07Z; SHA-256: `f542ed11232415ca66e15088e43daee3cabde8b60dffb29825e953c6d37c0b16`.

## Operative statutory text (verbatim)
- **s. 4**: "There shall be levied and collected a tax on professions, trades, callings and employments for the
  benefit of the State. Every person engaged in any profession, trade, calling or employment in the State and
  falling under any one or other of the classes specified in column(2) of the First Schedule, shall be liable to
  pay a tax at the rate specified in the corresponding entry in column (3) thereof."
- **First Schedule, Entry 8**:
  "APVAT registered Dealers or Dealers liable to be Registered under APVAT Act 2005 including FP shop dealers,
  Shopkeepers (Employers) of establishment as defined under AP Shops and Establishment Act 1988 whose annual
  business turnover is Rs:
  (i) Below Rs.10 Lakhs — Nil;
  (ii) From Rs.10 lakhs to Rs.50 lakhs — 1250 PA;
  (iii) Above Rs. 50 lakhs — 2500 PA."
- **First Schedule, Entry 20**:
  "All Companies registered under the Companies Act, 1956, not being a dealer under APVAT Act 2005 and engaged in
  a profession, trade or calling with turnover of Rs. 10.00 lakhs and above. — 2500 PA."
- **First Schedule, Entry 39**:
  "1.Agriculturalist, 2. Persons engaged in performing religious duties, 3. Skilled persons that is to say Gold
  Smith, Black Smith, Pot Maker, Basket Maker, Washerman, Barber, Cobbler, Tailors, Carpenters, Masons, Plumbers,
  Book Binder, Toddy Tappers and Electricians 4. Physically Handicapped persons with 40% or more disability of any
  kind, 5. Dry Cleaners. — Exempted."
- **First Schedule, Entry 40**:
  "Persons, other than those mentioned in any of the preceeding entries, who are engaged in any profession, trade
  or calling or employment with annual income of more than Rs 1,80,000 but excluding those who are exempted
  under Section 31 of the Act and Entry No. 39 above. — 2500 PA."

## Conditions checklist
- State of Telangana (`region` / `state` in `{"IN-TG", "TG", "TELANGANA"}`): **modelled** (gate; non-Telangana
  entities return no charge).
- Entry 8 statutory dealer/establishment status (APVAT Act 2005 registered or liable dealer, FP shop dealer, or
  employer under AP Shops and Establishment Act 1988): **input flag** (`apvatRegistered`, `apvatDealer`,
  `apvatLiable`, `shopsEstablishmentEmployer`, `fpShopDealer`, or matching string in `company.flags`). Registration
  solely under GST (`gstRegistered`) does NOT satisfy Entry 8 under the unamended statutory text.
- Entry 8 annual business turnover thresholds (< 10,00,000; 10,00,000 to 50,00,000; > 50,00,000): **modelled**.
- Entry 20 company non-APVAT dealer status and turnover >= 10,00,000: **modelled**.
- Entry 40 residuary class (not in preceding entries, engaged in profession/trade/calling, annual income > 1,80,000,
  not exempt under s. 31 or Entry 39): **modelled** (pure wage earners fall under Entry 1 and are excluded here).
- Entry 39 and Section 31 exemptions: **input flag** (`tgPtExempt`, `entry39Exempt`, `section31Exempt`, or matching
  string in `company.flags`).
- Other First Schedule specific entries (Entries 1–7, 9–19, 21–38), branch-as-separate-person rule (s. 2(j)
  Explanation), and multi-entry aggregation under the constitutional Rs 2,500 PA cap: **not modelled**.

## Input keys read by this module
- Region gate: `region` or `state` on `household`, `company`, or top-level JSON (`"IN-TG"`, `"TG"`, `"Telangana"`).
- Household adults: `selfEmployment` (canonical) and `self_employment` (raw adult JSON), plus `incomes[]` items of
  kind `selfEmployment` for the adult; optional `annualIncome`, `turnover` / `annualTurnover` / `businessTurnover`.
- Company: `company.turnover`, `company.profit`, `company.region`, `company.flags`.
- Optional boolean flags (on adult JSON, `household`, `company`, or top-level JSON; or string entries in
  `company.flags`):
  - Entry 8 status: `apvatRegistered`, `apvatDealer`, `apvatLiable`, `shopsEstablishmentEmployer`, `fpShopDealer`
  - Informative non-Entry-8 flag: `gstRegistered` (does not confer Entry 8 dealer bands under unamended text)
  - Exemption status: `tgPtExempt`, `entry39Exempt`, `section31Exempt`
-/

namespace InGlobal.Y2026.Req94TgProfTax
open TaxKernel TaxKernel.Global Lean

/-- Normalize a state/region string to uppercase ASCII without leading/trailing spaces. -/
private def normRegion (s : String) : String :=
  let cs := s.toList.dropWhile Char.isWhitespace |>.reverse.dropWhile Char.isWhitespace |>.reverse
  String.ofList (cs.map Char.toUpper)

/-- True iff the string identifies the State of Telangana. -/
def isTelanganaCode (s : String) : Bool :=
  let u := normRegion s
  u == "IN-TG" || u == "TG" || u == "TELANGANA"

/-- True iff the entity is located in the State of Telangana. -/
def isTelangana (g : CanonGlobal) : Bool :=
  let compJ := g.raw.getObjValD TaxKernel.K.«company».name
  let candidates :=
    [g.company.region,
     TaxKernel.K.«region».str compJ,
     TaxKernel.K.«state».str compJ,
     TaxKernel.K.«region».str g.household.raw,
     TaxKernel.K.«state».str g.household.raw,
     TaxKernel.K.«region».str g.raw,
     TaxKernel.K.«state».str g.raw]
  candidates.any isTelanganaCode

private def anyBoolKey (js : List Json) (keys : List String) : Bool :=
  js.any fun j => keys.any fun k => boolField j k false

private def anyFlag (flags : List String) (keys : List String) : Bool :=
  let ks := keys.map normRegion
  flags.any fun f => ks.contains (normRegion f)

private def firstPosInt (js : List Json) (keys : List String) : Int :=
  let vals := js.flatMap fun j => keys.map fun k => intField j k 0
  (vals.find? (· > 0)).getD 0

private def entry8Keys : List String :=
  ["apvatRegistered", "apvatDealer", "apvatLiable", "shopsEstablishmentEmployer", "fpShopDealer"]

private def exemptKeys : List String :=
  ["tgPtExempt", "entry39Exempt", "section31Exempt"]

private def turnoverKeys : List String :=
  ["turnover", "annualTurnover", "businessTurnover"]

/-- Entry 8 annual tax by business turnover (INR, 2026):
    (i) Below Rs.10 Lakhs -> Nil; (ii) From Rs.10 lakhs to Rs.50 lakhs -> 1250 PA;
    (iii) Above Rs. 50 lakhs -> 2500 PA. -/
def entry8Tax (turnover : Int) : Int :=
  if turnover < 1000000 then 0
  else if turnover ≤ 5000000 then 1250
  else 2500

private def entry8BandLabel (turnover : Int) : String :=
  if turnover < 1000000 then
    "Telangana profession tax — First Sch. Entry 8(i) (APVAT dealer / S&E employer, turnover below Rs 10 lakh: Nil)"
  else if turnover ≤ 5000000 then
    "Telangana profession tax — First Sch. Entry 8(ii) (APVAT dealer / S&E employer, turnover Rs 10–50 lakh: Rs 1,250 PA)"
  else
    "Telangana profession tax — First Sch. Entry 8(iii) (APVAT dealer / S&E employer, turnover above Rs 50 lakh: Rs 2,500 PA)"

private def entry8Statute : String :=
  "Telangana Tax on Professions, Trades, Callings and Employments Act, 1987 s. 4, First Schedule Entry 8 " ++
  "(APVAT Act 2005 registered/liable dealers, FP shop dealers, AP Shops and Establishment Act 1988 employers: " ++
  "below Rs 10 lakh Nil; Rs 10–50 lakh Rs 1,250 PA; above Rs 50 lakh Rs 2,500 PA)"

private def entry20Statute : String :=
  "Telangana Tax on Professions, Trades, Callings and Employments Act, 1987 s. 4, First Schedule Entry 20 " ++
  "(Companies not being a dealer under APVAT Act 2005, turnover Rs 10 lakh and above: Rs 2,500 PA)"

-- Verbatim Entry 40: "Persons, other than those mentioned in any of the preceeding entries, who are engaged in any profession, trade or calling or employment with annual income of more than Rs 1,80,000/- but excluding those who are exempted under Section 31 of the Act and Entry No. 39 above. — 2500 PA."
private def entry40Statute : String :=
  "Telangana Tax on Professions, Trades, Callings and Employments Act, 1987 s. 4, First Schedule Entry 40 " ++
  "(Residuary class — persons not in preceding entries, including GST-only traders outside unamended Entry 8, " ++
  "with annual income exceeding Rs 1,80,000, excluding s. 31 and Entry 39 exemptions: Rs 2,500 PA)"

private def adultCharges (g : CanonGlobal) (a : Adult) (idx : Nat) : List Charge :=
  let adultJs := TaxKernel.K.«adults».arr g.household.raw
  let aj := adultJs.getD idx Json.null
  let scopeJs :=
    if g.household.adults.length ≤ 1 || idx == 0 then [aj, g.household.raw, g.raw] else [aj]
  if anyBoolKey scopeJs exemptKeys then [] else
  let rawSelfEmp := TaxKernel.K.«self_employment».int aj 0
  let incSelfEmp := isum ((g.incomes.filter fun x => x.kind == .selfEmployment && x.person == idx).map (·.amount))
  let selfEmp := max a.selfEmployment rawSelfEmp + pos incSelfEmp
  let explicitTurnover := firstPosInt scopeJs turnoverKeys
  let apvatEntry8 := anyBoolKey scopeJs entry8Keys
  let ev := if g.household.adults.length ≤ 1 then "year" else s!"adult {idx + 1}"
  if apvatEntry8 then
    let turnover := if explicitTurnover > 0 then explicitTurnover else pos selfEmp
    [charge .useOfGoods (entry8BandLabel turnover) turnover pos entry8Tax
      (event := ev) (level := .state) (bearer := .entity) (statute := entry8Statute)]
  else
    let annualInc := if selfEmp > 0 then selfEmp else firstPosInt scopeJs ["annualIncome"]
    let engaged := selfEmp > 0 || explicitTurnover > 0 || anyBoolKey scopeJs ["gstRegistered"]
    if engaged && annualInc > 180000 then
      [charge .useOfGoods
        "Telangana profession tax — First Sch. Entry 40 (residuary trader/profession, annual income > Rs 1,80,000: Rs 2,500 PA)"
        annualInc pos (fun _ => 2500)
        (event := ev) (level := .state) (bearer := .entity) (statute := entry40Statute)]
    else
      []

private def companyCharges (g : CanonGlobal) : List Charge :=
  let compJ := g.raw.getObjValD TaxKernel.K.«company».name
  let scopeJs := [compJ, g.raw]
  if anyBoolKey scopeJs exemptKeys || anyFlag g.company.flags exemptKeys then [] else
  let apvatEntry8 := anyBoolKey scopeJs entry8Keys || anyFlag g.company.flags entry8Keys
  let turnover := pos g.company.turnover
  if apvatEntry8 then
    [charge .useOfGoods (entry8BandLabel turnover) turnover pos entry8Tax
      (event := "year") (level := .state) (bearer := .entity) (statute := entry8Statute)]
  else if turnover ≥ 1000000 then
    [charge .useOfGoods
      "Telangana profession tax — First Sch. Entry 20 (non-APVAT company, turnover >= Rs 10 lakh: Rs 2,500 PA)"
      turnover pos (fun _ => 2500)
      (event := "year") (level := .state) (bearer := .entity) (statute := entry20Statute)]
  else if g.company.profit > 180000 then
    [charge .useOfGoods
      "Telangana profession tax — First Sch. Entry 40 (residuary company, annual income > Rs 1,80,000: Rs 2,500 PA)"
      g.company.profit pos (fun _ => 2500)
      (event := "year") (level := .state) (bearer := .entity) (statute := entry40Statute)]
  else
    []

/-- Telangana Profession Tax family (First Schedule Entries 8, 20, 39, 40; State of Telangana, 2026). -/
def family : Family :=
  { name := "5200 Telangana profession tax (First Sch. entries 8, 20, 40)",
    covers := [.useOfGoods],
    run := fun _ g _ =>
      if !isTelangana g then []
      else match g.entity with
        | .household =>
          (g.household.adults.zipIdx).flatMap fun (a, idx) => adultCharges g a idx
        | .company =>
          companyCharges g }

/-! ## Statutory verification checks (`#guard`) -/

private def mkTgHousehold (adultFields : List (String × Json)) (region : String := "IN-TG") : CanonGlobal :=
  let aj := Json.mkObj adultFields
  let hhJ := Json.mkObj [("region", Json.str region), ("adults", Json.arr #[aj])]
  let adult : Adult := {
    age := TaxKernel.K.«age».nat aj 40,
    wages := TaxKernel.K.«wages».int aj 0,
    selfEmployment := TaxKernel.K.«selfEmployment».int aj 0
  }
  { id := "test", year := 2026, entity := .household,
    household := { id := "test", year := 2026, adults := [adult], raw := hhJ },
    raw := Json.mkObj [("household", hhJ)] }

private def mkTgCompany (turnover profit : Int) (flags : List String := []) (region : String := "IN-TG") : CanonGlobal :=
  { id := "co", year := 2026, entity := .company,
    household := { id := "co", year := 2026 },
    company := { turnover := turnover, profit := profit, region := region, flags := flags } }

-- 1. Exact example line (IN_tg_pt8): Telangana household trader, self_employment 3,00,000 (no APVAT status) -> Entry 40: Rs 2,500
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (family.run [] (mkTgHousehold [("age", toJson (40 : Int)), ("wages", toJson (0 : Int)), ("self_employment", toJson (300000 : Int))]) []).map (·.due) == [2500]

-- 2. GST-only trader (turnover Rs 25L, income Rs 3L) vs APVAT dealer (same figures): Rs 2,500 vs Rs 1,250 (Rs 1,250/yr gap)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (family.run [] (mkTgHousehold [("self_employment", toJson (300000 : Int)), ("turnover", toJson (2500000 : Int)), ("gstRegistered", Json.bool true)]) []).map (·.due) == [2500]
#guard (family.run [] (mkTgHousehold [("self_employment", toJson (300000 : Int)), ("turnover", toJson (2500000 : Int)), ("apvatRegistered", Json.bool true)]) []).map (·.due) == [1250]

-- 3. Entry 8 turnover band boundaries (Nil / Rs 1,250 / Rs 2,500)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (family.run [] (mkTgHousehold [("self_employment", toJson (300000 : Int)), ("turnover", toJson (999999 : Int)), ("apvatRegistered", Json.bool true)]) []).map (·.due) == [0]
#guard (family.run [] (mkTgHousehold [("self_employment", toJson (300000 : Int)), ("turnover", toJson (1000000 : Int)), ("apvatRegistered", Json.bool true)]) []).map (·.due) == [1250]
#guard (family.run [] (mkTgHousehold [("self_employment", toJson (300000 : Int)), ("turnover", toJson (5000000 : Int)), ("apvatRegistered", Json.bool true)]) []).map (·.due) == [1250]
#guard (family.run [] (mkTgHousehold [("self_employment", toJson (300000 : Int)), ("turnover", toJson (5000001 : Int)), ("apvatRegistered", Json.bool true)]) []).map (·.due) == [2500]

-- 4. Entry 40 income threshold boundary (more than Rs 1,80,000)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (family.run [] (mkTgHousehold [("self_employment", toJson (180000 : Int))]) []).map (·.due) == []
#guard (family.run [] (mkTgHousehold [("self_employment", toJson (180001 : Int))]) []).map (·.due) == [2500]

-- 5. Entry 39 / Section 31 exemption -> no charge
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (family.run [] (mkTgHousehold [("self_employment", toJson (300000 : Int)), ("entry39Exempt", Json.bool true)]) []).map (·.due) == []
#guard (family.run [] (mkTgHousehold [("self_employment", toJson (300000 : Int)), ("section31Exempt", Json.bool true)]) []).map (·.due) == []

-- 6. Pure wage earner (Entry 1 out of scope here) -> no charge
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (family.run [] (mkTgHousehold [("wages", toJson (500000 : Int)), ("self_employment", toJson (0 : Int))]) []).map (·.due) == []

-- 7. Companies: Entry 20 (non-APVAT >= 10L -> 2500) vs Entry 8 (APVAT dealer) vs Entry 40 (< 10L, profit > 1.8L)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (family.run [] (mkTgCompany 2500000 300000) []).map (·.due) == [2500]
#guard (family.run [] (mkTgCompany 2500000 300000 ["apvatDealer"]) []).map (·.due) == [1250]
#guard (family.run [] (mkTgCompany 999999 300000 ["apvatDealer"]) []).map (·.due) == [0]
#guard (family.run [] (mkTgCompany 999999 300000) []).map (·.due) == [2500]
#guard (family.run [] (mkTgCompany 999999 180000) []).map (·.due) == []

-- 8. Non-Telangana region -> no charge
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (family.run [] (mkTgHousehold [("self_employment", toJson (300000 : Int))] "IN-MH") []).map (·.due) == []
#guard (family.run [] (mkTgHousehold [("self_employment", toJson (300000 : Int))] "") []).map (·.due) == []

end InGlobal.Y2026.Req94TgProfTax
