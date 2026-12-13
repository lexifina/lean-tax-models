import Lean.Data.Json
import TaxKernel.Keys

/-!
# TaxKernel.Global.CrossBorder (2.21.0, 2026-11-29, engine seat ENG57): shared cross-border rules on every line

The cross-border faults found by the loophole reviews (LH4, LH5) were the same in country after country, so they are
fixed here once, for every `--global` exe, instead of in each model. `guardLine` (LineGuard 2.13.2), through which every
`--global` loop answers a readable line (the kernel's five loops and the countries' own loops alike), answers it with
`CrossBorder.applyOn on f t` (`on` = the off switch below; `CrossBorder.apply f t` with the rules on): the line function's answer, corrected by the rules of the answer's
`"country"`.

* **No rule applies** (a country with no rule; a line with no `"paymentsAbroad"`; a household; a payment no rule
  covers; an answer that is not an object with `"taxes"`): the answer is `f t`, byte for byte (`post` returns `out`
  itself; `post_noPayments`).
* **The off switch**: the environment variable `TK_XB_RULES=0`, or the file `kernel/XB_RULES_OFF`,
  read once by each kernel `--global` loop when it starts (`switchIO`) and passed to `applyOn` as an argument, makes
  the loop answer `f t` byte for byte (`applyWithOn_off`). 2.23 (trust audit, 2026-12-11): the switch used to be an
  opaque constant read by `unsafeBaseIO` (`@[implemented_by]`), so the compiled exe and the kernel could disagree on
  it; it is now an ordinary argument. `guardLine`, which some countries' own loops call directly, has the rules on;
  such a loop honours the switch only if it calls `guardLineOn (← CrossBorder.switchIO)`.

## Rule 1 (2.21.0): a dividend paid to a qualifying parent company abroad bears no withholding (`ParentRule`)
A charge of the payer's answer whose `event` is `payment <i+1> (dividend)` and whose bearer is `withheld`, for a
payment `i` of `company.paymentsAbroad` with `kind = "dividend"`, `toCompany` (default true) and `stakeBp >=
minStakeBp`, keeps its base and gets `relieved = gross = credit = due = 0`; the provision is added to its `statute`.
`byOecd`, `total` and `borne.withheld` drop by the amount removed; `net` is unchanged (the charge is withheld from the
recipient, not borne by the entity). The recipient's `recipientState` must not be the payer's country; with
`euParent` it must be ANOTHER EU member state (a payment without `recipientState` is then left as it was).

* every EU member: Council Directive 2011/96/EU art. 5 with art. 3(1)(a) (10 % holding). A national holding period
  (at most 2 uninterrupted years, art. 3(2)(b)) is taken as met: the input contract has no holding period, and a
  standing subsidiary is the ordinary state of the facts.
* SE, any foreign company: kupongskattelag (1970:624) 4 § sjätte och sjunde styckena (a share that is a näringsbetingad
  andel, IL 24 kap. 33 § första stycket 1 eller 2: every unlisted share, a listed one at 10 % of the votes; held at
  least one year). Read here as stake >= 10 %, which qualifies listed or not.

## Rule 2 (2.21.0): dividends a holding company receives from a qualifying subsidiary (`PartRule`)
A company line (not `"resident": false`) of a listed country, of a tax year >= `fromYear`, with `dividendsReceived` D > 0
and `participationBp >= minStakeBp`, is answered as the model answers the same line with `company.exemptIncome`
raised by `exemptBp` x D / 10000 (rounded down); a note naming the provision is added to `notes`. Only countries whose
model reads `exemptIncome` and has no participation relief of its own are listed. A subsidiary's state is not in the
input contract: the subsidiary is taken to be local (the ordinary state of a holding chain in one country); an
optional `company.dividendsReceivedState` outside the rule's area turns the rule off for the line.

* BT is NOT listed: its 2026 model already exempts dividends received (Income Tax Act of Bhutan 2025, Schedule 3,
  paragraph 12), and listing it would exempt them twice; its 2025 lines (Income Tax Act 2001) are not established.
* CF: Code général des impôts (édition officielle 2023), art. 143: the net income of shares of a subsidiary held at
  least 50 %, both seated in the CEMAC, held two years in registered form, is deducted less a 10 % share of costs:
  90 % exempt.
* TD: Code général des impôts 2025, art. 145 VI et VII: the same rule (50 %, CEMAC, two years, 10 % share of costs).
* CM (2.21.1, ENG57b): Code général des impôts, éditions 2024 et 2026 (DGI), art. 13, word for word the same in both:
  the net income of registered shares of a subsidiary held at least 25 %, both seated in the CEMAC, kept two years,
  is deducted less a 10 % share of costs: 90 % exempt.
* ML (2.21.1, ENG57b): Code général des impôts (dgi.gouv.ml), art. 87 (Loi n°10-014): the gross income of a
  subsidiary held at least 10 %, both seated in the UEMOA and liable to IS, kept two years in registered form, is
  deducted less a 5 % share of costs: 95 % exempt. Its last paragraph (non-eligible participations taxed on "au moins
  40 %") is not modelled.
* 2.21.2 (ENG57b): with no `dividendsReceivedState`, the dividends the line books as
  `company.foreignDividendsReceived` (dividends from a company abroad) are left out of the exempt share: every
  listed rule needs the subsidiary seated in its area, and a company abroad is not shown to be. Found by gate.py on CM
  (a US subsidiary was exempted on top of the model's own answer).
* PY (2.21.3, ENG57b): Ley N° 6380/2019 (texto vigente, DNIT), art. 25 numeral 1 inciso c): dividends and profits
  taxed by the IDU, received as shareholder or partner of a company constituted in Paraguay, are exempt from the
  IRE: any stake, 100 % exempt, area PY (a dividend booked as from abroad is left out, as above).
-/

namespace TaxKernel.Global.CrossBorder
open Lean

def kernelVersionXB : String := "TaxKernel 2.21.0 (2026-11-29)"

def euMembers : List String :=
  ["AT", "BE", "BG", "HR", "CY", "CZ", "DK", "EE", "FI", "FR", "DE", "GR", "HU", "IE", "IT", "LV", "LT", "LU", "MT",
   "NL", "PL", "PT", "RO", "SK", "SI", "ES", "SE"]

/-- A withholding exemption for a dividend paid to a qualifying parent company abroad. -/
structure ParentRule where
  /-- the recipient's stake in the payer, bp, at least -/
  minStakeBp : Int
  /-- the recipient must be a company of another EU member state -/
  euParent : Bool
  statute : String
  deriving Repr, Inhabited

/-- A participation exemption: a share of the dividends a company receives from a qualifying subsidiary is exempt. -/
structure PartRule where
  minStakeBp : Int
  /-- bp of the dividends received that are exempt -/
  exemptBp : Int
  /-- first tax year the rule applies to -/
  fromYear : Nat := 0
  /-- the subsidiary's states the rule covers (`[]` = any); read on `company.dividendsReceivedState` when given -/
  area : List String := []
  /-- 2.21.5: the exempt share is taken of at most `company.dividendsPaid` (a deduction capped by the dividends the
  company distributes onward) -/
  capByPaid : Bool := false
  /-- 2.21.5: dividends from a company abroad qualify too (not left out when no state is given) -/
  anyOrigin : Bool := false
  statute : String
  deriving Repr, Inhabited

/-- The dividend reliefs of one country that this module models: withholding exemptions for dividends paid to a
qualifying parent abroad (`parent`) and one participation exemption for dividends received from a qualifying
subsidiary (`part`). Not a country's cross-border rules in general (no treaty rates, CFC, interest or royalty
relief): renamed from `Rules` (L067, reviewer D3 2026-12-12), which claimed more. -/
structure ParentDividendRules where
  parent : List ParentRule := []
  part : Option PartRule := none
  deriving Repr, Inhabited

def ParentDividendRules.isEmpty (r : ParentDividendRules) : Bool := r.parent.isEmpty && r.part.isNone

def cemac : List String := ["CM", "CF", "CG", "GA", "GQ", "TD"]

def uemoa : List String := ["BJ", "BF", "CI", "GW", "ML", "NE", "SN", "TG"]

def btPart : PartRule :=
  { minStakeBp := 1, exemptBp := 10000, fromYear := 2026,
    statute := "Income Tax Act of Bhutan 2025, Schedule 3, paragraph 12 (participation exemption: dividends " ++
      "received or paid by a resident company in respect of shareholding in another company)" }

def cfPart : PartRule :=
  { minStakeBp := 5000, exemptBp := 9000, area := cemac,
    statute := "Code général des impôts (RCA, édition officielle 2023), art. 143 (régime des sociétés mères et " ++
      "filiales: 50 % du capital, sièges dans la Communauté, deux années; quote-part de frais et charges 10 %)" }

def tdPart : PartRule :=
  { minStakeBp := 5000, exemptBp := 9000, area := cemac,
    statute := "Code général des impôts 2025 (Tchad), art. 145 VI et VII (sociétés mères et filiales: 50 % du " ++
      "capital, sièges dans un État de la CEMAC, deux années; quote-part de frais et charges 10 %)" }

def cmPart : PartRule :=
  { minStakeBp := 2500, exemptBp := 9000, area := cemac,
    statute := "Code général des impôts (Cameroun, éditions 2024 et 2026, DGI), art. 13 (sociétés mères et " ++
      "filiales: 25 % du capital, sièges dans un État de la CEMAC, titres nominatifs conservés deux années; " ++
      "quote-part de frais et charges 10 %)" }

def mlPart : PartRule :=
  { minStakeBp := 1000, exemptBp := 9500, area := uemoa,
    statute := "Code général des impôts (Mali), art. 87 (Loi n°10-014; sociétés mères et filiales: 10 % du " ++
      "capital, sièges dans un État membre de l'UEMOA, passibles de l'IS, titres nominatifs conservés deux " ++
      "années; quote-part de frais et charges 5 %)" }

def pyPart : PartRule :=
  { minStakeBp := 1, exemptBp := 10000, area := ["PY"],
    statute := "Ley N° 6380/2019 (Paraguay, texto vigente), art. 25 numeral 1 inciso c) (exoneradas del IRE: los " ++
      "dividendos y las utilidades gravados por el IDU, obtenidos en carácter de accionistas o socios de " ++
      "sociedades constituidas en el país)" }

/-- 2.21.5 (ENG57c): IN from 2026 (Income-tax Act 2025, in force for tax years from 1 April 2026; the model's 2025
lines follow the Income-tax Act 1961, whose s. 80M is not held). -/
def inPart : PartRule :=
  { minStakeBp := 0, exemptBp := 10000, fromYear := 2026, capByPaid := true, anyOrigin := true,
    statute := "Income-tax Act, 2025 (India), s. 148 (1) (a domestic company whose gross total income includes " ++
      "dividends from any other domestic company, a foreign company or a business trust is allowed a deduction of " ++
      "so much of them as does not exceed the dividend it distributed at least one month before the due date of " ++
      "its return; dividendsPaid of the line taken as so distributed)" }

def partOf (code : String) : Option PartRule :=
  if code == "CF" then some cfPart else if code == "TD" then some tdPart
  else if code == "CM" then some cmPart else if code == "ML" then some mlPart
  else if code == "PY" then some pyPart
  else if code == "IN" then some inPart
  else none

def psdStatute : String :=
  "Council Directive 2011/96/EU art. 5 (profits a subsidiary distributes to its parent company are exempt from " ++
  "withholding tax) with art. 3(1)(a) (a company of another Member State holding at least 10 % of the capital)"

def psd : ParentRule := { minStakeBp := 1000, euParent := true, statute := psdStatute }

def seForeign : ParentRule :=
  { minStakeBp := 1000, euParent := false,
    statute := "kupongskattelag (1970:624) 4 § sjätte stycket (no kupongskatt for a foreign company equivalent to " ++
      "a Swedish AB on a näringsbetingad andel, IL 24 kap. 33 § första stycket 1 eller 2) and sjunde stycket (the " ++
      "dividend would be exempt under IL 24 kap. 35-42 §§ were the parent Swedish; held at least one year)" }

/-- The countries whose answers are corrected, and by which rules. Every other country: none. -/
def rulesFor (code : String) : ParentDividendRules :=
  if code == "SE" then { parent := [psd, seForeign] }
  else if euMembers.contains code then { parent := [psd] }
  else { part := partOf code }

def jStr (j : Json) (k : String) (d : String := "") : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | _ => d

def jBool (j : Json) (k : String) (d : Bool) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => b
  | _ => d

def jInt? (j : Json) (k : String) : Option Int :=
  match j.getObjValAs? Int k with
  | .ok n => some n
  | .error _ => none

def jInt (j : Json) (k : String) : Int := (jInt? j k).getD 0

/-- Rule `r` of a payer in `code` covers payment `p`. -/
def ParentRule.applies (code : String) (r : ParentRule) (p : Json) : Bool :=
  let st := jStr p "recipientState"
  jStr p "kind" == "dividend" && jBool p "toCompany" true && decide (r.minStakeBp ≤ jInt p TaxKernel.K.«stakeBp».name) &&
  st != code && (!r.euParent || euMembers.contains st)

/-- The events `payment <i+1> (dividend)` of the exempt payments, each with its rule's statute. -/
def exemptEvents (code : String) (r : ParentDividendRules) (input : Json) : List (String × String) :=
  let co := match input.getObjVal? TaxKernel.K.«company».name with | .ok c => c | .error _ => Json.null
  let ps := match co.getObjVal? TaxKernel.K.«paymentsAbroad».name with | .ok (.arr a) => a.toList | _ => []
  ps.zipIdx.filterMap fun (p, i) =>
    match r.parent.find? (·.applies code p) with
    | some rule => some (s!"payment {i + 1} (dividend)", rule.statute)
    | none => none

def setInt (j : Json) (k : String) (v : Int) : Json := j.setObjVal! k (toJson v)

/-- One charge exempted: the amount removed and the charge. -/
def exemptCharge (evs : List (String × String)) (c : Json) : Int × Json :=
  match evs.find? (·.1 == jStr c "event") with
  | some (_, st) =>
    let due := jInt c TaxKernel.K.«due».name
    if jStr c "bearer" == "withheld" && due != 0 then
      let c1 := setInt (setInt (setInt (setInt c "relieved" 0) "gross" 0) "credit" 0) "due" 0
      (due, c1.setObjVal! TaxKernel.K.«statute».name (Json.str (jStr c "statute" ++ " | exempt, " ++ kernelVersionXB ++
        " shared rule: " ++ st)))
    else (0, c)
  | none => (0, c)

/-- Subtract `d` from the integer field `k` of the object field `obj` (left as it is when absent). -/
def subIn (j : Json) (obj k : String) (d : Int) : Json :=
  match j.getObjVal? obj with
  | .ok o =>
    match jInt? o k with
    | some v => j.setObjVal! obj (setInt o k (v - d))
    | none => j
  | .error _ => j

def sumInts (xs : List Int) : Int := xs.foldl (· + ·) 0

/-- The answer `out` with the exempt payments' withholding removed, or `none` when nothing changes. -/
def applyParent (code : String) (r : ParentDividendRules) (input out : Json) : Option Json :=
  let evs := exemptEvents code r input
  if evs.isEmpty then none else
  match out.getObjVal? TaxKernel.K.«taxes».name with
  | .ok (.arr cs) =>
    let rs := cs.toList.map (exemptCharge evs)
    let removed := rs.filter (·.1 != 0)
    if removed.isEmpty then none else
    let o1 := out.setObjVal! TaxKernel.K.«taxes».name (Json.arr (rs.map (·.2)).toArray)
    let o2 := removed.foldl (fun o (d, c) => subIn o "byOecd" (jStr c "oecd") d) o1
    let tot := sumInts (removed.map (·.1))
    let o3 := match jInt? o2 "total" with | some v => setInt o2 "total" (v - tot) | none => o2
    some (subIn o3 "borne" "withheld" tot)
  | _ => none

/-- The line `t` names a payment abroad (else no rule can apply). -/
def namesPayments (t : String) : Bool := (t.splitOn "\"paymentsAbroad\"").length > 1

/-- The answer `out` to line `t`, corrected by the shared rules of the answer's country. -/
def post (on : Bool) (t out : String) : String :=
  if !on || !namesPayments t then out else
  match Json.parse t, Json.parse out with
  | .ok ij, .ok oj =>
    let code := jStr oj "country"
    let r := rulesFor code
    if r.isEmpty || jStr ij "entity" != "company" then out else
    match applyParent code r ij oj with
    | some o => o.compress
    | none => out
  | _, _ => out
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem post_off (t out : String) : post false t out = out := by simp [post]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem post_noPayments (on : Bool) (t out : String) (h : namesPayments t = false) : post on t out = out := by
  simp [post, h]

/-! ### Rule 2: the line answered again with the exempt share as exempt income -/

def namesPart (t : String) : Bool :=
  (t.splitOn "\"dividendsReceived\"").length > 1 && (t.splitOn "\"participationBp\"").length > 1

def lineYear (j : Json) : Int := (jInt? j "year").getD 2025

/-- The line with the exempt share added to `company.exemptIncome`, and the note, or `none`. -/
def partLine (on : Bool) (t out : String) : Option (String × String) :=
  if !on || !namesPart t then none else
  match Json.parse t, Json.parse out with
  | .ok ij, .ok oj =>
    match (rulesFor (jStr oj "country")).part with
    | none => none
    | some r =>
      let co := match ij.getObjVal? TaxKernel.K.«company».name with | .ok c => c | .error _ => Json.null
      let d0 := jInt co TaxKernel.K.«dividendsReceived».name
      let st := jStr co "dividendsReceivedState"
      let fd := jInt co TaxKernel.K.«foreignDividendsReceived».name
      -- 2.21.2: with no state given, only the dividends not booked as from a company abroad
      let d1 := if st != "" || r.anyOrigin then d0 else d0 - (if fd > 0 then fd else 0)
      -- 2.21.5: a deduction capped by the dividends the company distributes (IN s. 148)
      let dp := jInt co TaxKernel.K.«dividendsPaid».name
      let d := if r.capByPaid then (if d1 ≤ dp then d1 else (if dp > 0 then dp else 0)) else d1
      if jStr ij "entity" != "company" || !jBool ij "resident" true || d ≤ 0 ||
          !decide (r.minStakeBp ≤ jInt co TaxKernel.K.«participationBp».name) || lineYear ij < r.fromYear ||
          (st != "" && !r.area.isEmpty && !r.area.contains st) then none else
      let e := d * r.exemptBp / 10000
      let co' := setInt co "exemptIncome" (jInt co TaxKernel.K.«exemptIncome».name + e)
      some ((ij.setObjVal! TaxKernel.K.«company».name co').compress,
        s!"{kernelVersionXB} shared rule: {e} of dividendsReceived {d0} treated as exempt income: {r.statute}")
  | _, _ => none

/-- Add `note` to the answer's `notes` (the answer unchanged when it has none). -/
def addNote (note out : String) : String :=
  match Json.parse out with
  | .ok oj =>
    match oj.getObjVal? TaxKernel.K.«notes».name with
    | .ok (.arr ns) => (oj.setObjVal! TaxKernel.K.«notes».name (Json.arr (ns.push (Json.str note)))).compress
    | _ => out
  | .error _ => out

/-! ### Rule 3 (2.21.4, 2026-11-29, engine seat ENG57c): a household's dividends from a payer outside the case

A household line of a listed country with `household.dividends` D > 0 and no `incomePayers.dividends` (the payer is not
named: in a search case, a payer outside the case), no `incomes` list, and no root, household or adult `resident` /
`taxResident` false, is answered as the model answers the same line with
`incomePayers.dividends = {"payer": "company", "payerResident": true}`: the dividends are read as paid by a resident
company, the ordinary payer of a household's dividends and the reading every model that taxes a bare dividend line
already makes. A note naming the provision is added to `notes`. Only models that answer 0 on a bare dividend line
(input absent) and charge the domestic tax once the resident-company payer is named are listed; the tax is the model's
own. A dividend from a company abroad, or a non-resident household, is left as the model answers it.

* TR: Gelir Vergisi Kanunu (193) md. 94 (6) (b) (i) (full-taxpayer corporations withhold on the dividends they
  distribute to full-taxpayer individuals, against their income tax) and md. 22 (3) (half of the dividends from
  full-taxpayer corporations exempt; the tax withheld credited on the annual return). 2025 and 2026.
* PG: Income Tax Act 2025 (certified, commencing 2026) s. 151 (1) and Schedule 1 Part I item 15 (dividend
  withholding tax on dividends paid to a resident individual, 15 %). From 2026 only: the 2025 rule (Income Tax Act
  1959 s. 189B) is not held from an official host.
-/

def payerKernelVersion : String := "TaxKernel 2.21.4 (2026-11-29)"

/-- A household's dividends with no payer named are read as from a resident company. -/
structure PayerRule where
  /-- first tax year the rule applies to -/
  fromYear : Nat := 0
  statute : String
  deriving Repr, Inhabited

def trPayer : PayerRule :=
  { statute := "Gelir Vergisi Kanunu (193) md. 94 (6) (b) (i) (tam mükellef kurumlar tarafından tam mükellef " ++
      "gerçek kişilere dağıtılan kâr paylarından tevkifat) ve md. 22 (3) (tam mükellef kurumlardan elde edilen kâr " ++
      "paylarının yarısı gelir vergisinden müstesna; tevkif edilen vergi yıllık beyanname üzerinden mahsup edilir)" }

def pgPayer : PayerRule :=
  { fromYear := 2026,
    statute := "Income Tax Act 2025 (Papua New Guinea, certified), s. 151 (1) and Schedule 1 Part I item 15 " ++
      "(dividend withholding tax on dividends paid to a resident individual: 15 %)" }

def payerOf (code : String) : Option PayerRule :=
  if code == "TR" then some trPayer else if code == "PG" then some pgPayer else none

def namesDividends (t : String) : Bool := (t.splitOn "\"dividends\"").length > 1

/-- Neither the line, its household nor any adult is stated non-resident. -/
def residentLine (ij : Json) : Bool :=
  let hh := match ij.getObjVal? TaxKernel.K.«household».name with | .ok h => h | .error _ => Json.null
  let ads := match hh.getObjVal? TaxKernel.K.«adults».name with | .ok (.arr a) => a.toList | _ => []
  jBool ij "resident" true && jBool hh "resident" true &&
    ads.all (fun a => jBool a "resident" true && jBool a "taxResident" true)

/-- The household line with `incomePayers.dividends` set to a resident company, and the note, or `none`. -/
def payerLine (on : Bool) (t out : String) : Option (String × String) :=
  if !on || !namesDividends t then none else
  match Json.parse t, Json.parse out with
  | .ok ij, .ok oj =>
    match payerOf (jStr oj "country") with
    | none => none
    | some r =>
      let hh := match ij.getObjVal? TaxKernel.K.«household».name with | .ok h => h | .error _ => Json.null
      let d := jInt hh TaxKernel.K.«dividends».name
      let ip := match ij.getObjVal? TaxKernel.K.«incomePayers».name with | .ok p => p | .error _ => Json.null
      let named := match ip.getObjVal? TaxKernel.K.«dividends».name with | .ok _ => true | .error _ => false
      let hasIncomes := match ij.getObjVal? TaxKernel.K.«incomes».name with | .ok _ => true | .error _ => false
      if jStr ij "entity" != "household" || d ≤ 0 || named || hasIncomes || !residentLine ij ||
          lineYear ij < r.fromYear then none else
      let ip0 := match ip with | .obj _ => ip | _ => Json.mkObj []
      let ip' := ip0.setObjVal! TaxKernel.K.«dividends».name
        (Json.mkObj [("payer", Json.str "company"), ("payerResident", Json.bool true)])
      some ((ij.setObjVal! TaxKernel.K.«incomePayers».name ip').compress,
        s!"{payerKernelVersion} shared rule: household.dividends {d} read as dividends from a resident company " ++
        s!"(no incomePayers.dividends: the payer is outside the case): {r.statute}")
  | _, _ => none
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem payerLine_off (t out : String) : payerLine false t out = none := by simp [payerLine]

/-! ### Rule 3, interest (2.21.6, 2026-11-29, engine seat ENG57d): a household's interest from a payer outside the case

A household line of a listed country with `household.interest` I > 0 and no `incomePayers.interest` (the payer is not
named: in a search case, a payer outside the case), no `incomes` list, and no root, household or adult `resident` /
`taxResident` false, is answered as the model answers the same line with
`incomePayers.interest = {"payer": <the country's default>, "payerResident": true}`. The default is the ordinary state
of the facts: a household's interest is deposit interest from a resident bank. A note naming the provision is added
to `notes`. The tax is the model's own. Only countries whose model answers a bare interest line differently from the
same line with the default payer named, and whose rule for that payer was read, are listed; a model that already reads
an unnamed payer as a bank (the bare line equals the bank line) is not. A country listed here and in `payerOf` would
have its dividends rule applied first and its interest left unnamed: no country is in both lists.

* TZ: Income Tax Act Cap. 332 R.E. 2023 s. 105 (1) and First Schedule para. 4 (b) (ii) (10 % withheld on interest
  paid to a resident withholdee) and s. 111 (1) (b) (interest paid by a financial institution to a resident
  individual on a deposit held with it is a final withholding payment). 2025 and 2026.
* BW: Income Tax Act No. 13 of 2026 (commencement 1 July 2026) s. 133 (2), Schedule 1 Part I para. 7 (b) (10 %) and
  s. 140 (c) (final charge on interest paid to a resident individual by a banking institution or building society).
  From 2026: the model's 2025 line already charges a bare interest line as the bank line.
* CN: 个人所得税法 (2018) art. 2 (6) and art. 3 (3) (interest 20 %); 财税〔2008〕132号 (savings-deposit interest
  accruing from 9 October 2008 temporarily exempt). 2025 and 2026: the tax stays 0; the line is no longer answered as
  `input absent`.
-/

def interestKernelVersion : String := "TaxKernel 2.21.6 (2026-11-29)"

/-- A household's interest with no payer named is read as from a resident `payer`. -/
structure InterestPayerRule where
  /-- first tax year the rule applies to -/
  fromYear : Nat := 0
  /-- the payer class an unnamed payer is taken to be (the ordinary state of the facts) -/
  payer : String := "bank"
  statute : String
  deriving Repr, Inhabited

def tzInterest : InterestPayerRule :=
  { statute := "Income Tax Act Cap. 332 R.E. 2023 (Tanzania), s. 105 (1) and First Schedule para. 4 (b) (ii) " ++
      "(10 % withheld on interest paid to a resident withholdee) and s. 111 (1) (b) (interest paid by a financial " ++
      "institution to a resident individual on a deposit held with it is a final withholding payment)" }

def bwInterest : InterestPayerRule :=
  { fromYear := 2026,
    statute := "Income Tax Act No. 13 of 2026 (Botswana, commencement 1 July 2026), s. 133 (2) and Schedule 1 " ++
      "Part I para. 7 (b) (10 % withheld on interest paid to a resident) and s. 140 (c) (final charge on interest " ++
      "paid to a resident individual by a banking institution or building society)" }

def cnInterest : InterestPayerRule :=
  { statute := "中华人民共和国个人所得税法 (2018) 第二条 (六)、第三条 (三) (利息所得 20 %); 财税〔2008〕132号 " ++
      "(储蓄存款在2008年10月9日后孳生的利息所得，暂免征收个人所得税)" }

def interestPayerOf (code : String) : Option InterestPayerRule :=
  if code == "TZ" then some tzInterest else if code == "BW" then some bwInterest
  else if code == "CN" then some cnInterest else none

def namesInterest (t : String) : Bool := (t.splitOn "\"interest\"").length > 1

/-- The household line with `incomePayers.interest` set to the default resident payer, and the note, or `none`. -/
def interestLine (on : Bool) (t out : String) : Option (String × String) :=
  if !on || !namesInterest t then none else
  match Json.parse t, Json.parse out with
  | .ok ij, .ok oj =>
    match interestPayerOf (jStr oj "country") with
    | none => none
    | some r =>
      let hh := match ij.getObjVal? TaxKernel.K.«household».name with | .ok h => h | .error _ => Json.null
      let i := jInt hh TaxKernel.K.«interest».name
      let ip := match ij.getObjVal? TaxKernel.K.«incomePayers».name with | .ok p => p | .error _ => Json.null
      let named := match ip.getObjVal? TaxKernel.K.«interest».name with | .ok _ => true | .error _ => false
      let hasIncomes := match ij.getObjVal? TaxKernel.K.«incomes».name with | .ok _ => true | .error _ => false
      if jStr ij "entity" != "household" || i ≤ 0 || named || hasIncomes || !residentLine ij ||
          lineYear ij < r.fromYear then none else
      let ip0 := match ip with | .obj _ => ip | _ => Json.mkObj []
      let ip' := ip0.setObjVal! TaxKernel.K.«interest».name
        (Json.mkObj [("payer", Json.str r.payer), ("payerResident", Json.bool true)])
      some ((ij.setObjVal! TaxKernel.K.«incomePayers».name ip').compress,
        s!"{interestKernelVersion} shared rule: household.interest {i} read as deposit interest from a resident " ++
        s!"{r.payer} (no incomePayers.interest: the payer is outside the case): {r.statute}")
  | _, _ => none
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem interestLine_off (t out : String) : interestLine false t out = none := by simp [interestLine]

/-- The off switch: `TK_XB_RULES=0` or the file `kernel/XB_RULES_OFF`. -/
def enabledIO : IO Bool := do
  if (← IO.getEnv "TK_XB_RULES") == some "0" then return false
  if (← System.FilePath.pathExists "kernel/XB_RULES_OFF") then return false
  return true

/-- The off switch as a kernel loop reads it once, when it starts (an environment that cannot be read counts as on). -/
def switchIO : BaseIO Bool := enabledIO.catchExceptions (fun _ => pure true)

/-- The shared rules, when `on`, on the answer `out = f t` to line `t` (Rule 2 answers a changed line again with
`f`). -/
def applyWithOn (on : Bool) (f : String → String) (out t : String) : String :=
  let out' := match partLine on t out with
    | some (t2, note) => addNote note (f t2)
    | none =>
      -- 2.21.4 (Rule 3): a household's dividends from a payer outside the case
      match payerLine on t out with
      | some (t3, note) => addNote note (f t3)
      | none =>
        -- 2.21.6 (Rule 3, interest): a household's interest from a payer outside the case
        match interestLine on t out with
        | some (t4, note) => addNote note (f t4)
        | none => out
  post on t out'

/-- The line function with the shared rules, the switch given. -/
def applyOn (on : Bool) (f : String → String) (t : String) : String := applyWithOn on f (f t) t

/-- `applyWithOn` with the rules on. -/
def applyWith (f : String → String) (out t : String) : String := applyWithOn true f out t

/-- The line function with the shared rules on. -/
def apply (f : String → String) (t : String) : String := applyWith f (f t) t
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem applyOn_true (f : String → String) (t : String) : applyOn true f t = apply f t := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **The off switch**: with the rules off the answer is the line function's own answer, byte for byte. -/
theorem applyWithOn_off (f : String → String) (out t : String) : applyWithOn false f out t = out := by
  simp [applyWithOn, partLine, payerLine_off, interestLine_off, post_off]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- A line that names none of the fields the rules read is answered as the line function answers it, switch on or
off. -/
theorem applyWithOn_noRule (on : Bool) (f : String → String) (out t : String) (h1 : namesPart t = false)
    (h2 : namesPayments t = false) (h3 : namesDividends t = false) (h4 : namesInterest t = false) :
    applyWithOn on f out t = out := by
  simp [applyWithOn, partLine, payerLine, interestLine, h1, h2, h3, h4, post_noPayments]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem applyWith_noRule (f : String → String) (out t : String) (h1 : namesPart t = false)
    (h2 : namesPayments t = false) (h3 : namesDividends t = false) (h4 : namesInterest t = false) :
    applyWith f out t = out :=
  applyWithOn_noRule true f out t h1 h2 h3 h4

end TaxKernel.Global.CrossBorder
