import ChGlobal.Model
import ChGlobal.Y2026.PitLine
import ChGlobal.Y2026.CantonIncome
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Switzerland 2026: the canton of residence (30 Nov 2026)

The model's cantonal and communal taxes are those of the canton and City of Zürich, its reference. Cantonal and
communal taxes are levied by each canton under its own law (StHG SR 642.14 Art. 1 (1)-(3): "Die Kantone ... erheben
... Einkommens- und Vermögenssteuer"; Art. 1 (3): "Die Bestimmung der Steuertarife, Steuersätze und Steuerfreibeträge
bleibt Sache der Kantone"), so a household in another canton does not owe Zürich's. Before this file a line that
stated another canton (`region: "SG"`) got Zürich's cantonal/communal income tax, wealth tax, inheritance tax and
vehicle tax. The direct federal tax (DBG) is the same in every canton and is untouched.

For a stated canton other than Zürich this family
- removes Zürich's cantonal and communal income tax (`localIncomeTax` of the 1.x line: Staat, Stadt Zürich,
  Personalsteuer, Kirchensteuer), and every other charge that names Zürich (Vermögenssteuer, Kapitalsteuer,
  Gewinnsteuer, Erbschafts- und Schenkungssteuer, Verkehrsabgabe), keeping an inheritance or gift whose transfer names
  Zürich (`taxCanton`, `donorDomicile` or `estatePlace` "ZH": the canton of the deceased's or donor's domicile taxes
  it, ESchG ZH § 2) and a vehicle whose asset `region` is "ZH" (registered there);
- adds the canton's own cantonal and communal income tax where `ownIncomeTax` has the canton (none yet), and
  otherwise reports it as not modelled (no figure, never Zürich's).

Input keys read (all existing): `canton` (line or household), `region` (line, household or company; a canton code or
the canton's name), `transfers[].taxCanton|donorDomicile|estatePlace`, `assets[].region`. No line without a stated
non-Zürich canton changes. Tax year 2026 only (wired in `ChGlobal.Y2026.Model`).
-/

namespace ChGlobal.Y2026.Cantons
open TaxKernel TaxKernel.Global Lean

def codes : List String :=
  ["AG", "AI", "AR", "BE", "BL", "BS", "FR", "GE", "GL", "GR", "JU", "LU", "NE", "NW", "OW", "SG", "SH", "SO", "SZ",
   "TG", "TI", "UR", "VD", "VS", "ZG", "ZH"]

/-- Names as `String.toUpper` gives them (it changes ASCII letters only). -/
def names : List (String × String) :=
  [("ZURICH", "ZH"), ("ZüRICH", "ZH"), ("ZUERICH", "ZH"), ("BERN", "BE"), ("BERNE", "BE"), ("LUZERN", "LU"),
   ("LUCERNE", "LU"), ("URI", "UR"), ("SCHWYZ", "SZ"), ("OBWALDEN", "OW"), ("NIDWALDEN", "NW"), ("GLARUS", "GL"),
   ("ZUG", "ZG"), ("FRIBOURG", "FR"), ("FREIBURG", "FR"), ("SOLOTHURN", "SO"), ("BASEL-STADT", "BS"),
   ("BASEL STADT", "BS"), ("BASEL-LANDSCHAFT", "BL"), ("BASEL-LAND", "BL"), ("SCHAFFHAUSEN", "SH"),
   ("APPENZELL AUSSERRHODEN", "AR"), ("APPENZELL INNERRHODEN", "AI"), ("ST. GALLEN", "SG"), ("ST.GALLEN", "SG"),
   ("SANKT GALLEN", "SG"), ("ST GALLEN", "SG"), ("GRAUBüNDEN", "GR"), ("GRAUBUENDEN", "GR"), ("GRISONS", "GR"),
   ("AARGAU", "AG"), ("THURGAU", "TG"), ("TICINO", "TI"), ("TESSIN", "TI"), ("VAUD", "VD"), ("WAADT", "VD"),
   ("VALAIS", "VS"), ("WALLIS", "VS"), ("NEUCHâTEL", "NE"), ("NEUCHATEL", "NE"), ("GENèVE", "GE"),
   ("GENEVE", "GE"), ("GENEVA", "GE"), ("GENF", "GE"), ("JURA", "JU")]

/-- A canton code from a stated value ("" when it names no canton). -/
def codeOf (s : String) : String :=
  let u := s.toUpper
  let u := if u.startsWith "CH-" then u.drop 3 |>.toString else u
  if codes.contains u then u else (names.lookup u).getD ""

/-- The canton the line states: `canton` (line, household), then `region` (line, household, company). -/
def canton (g : CanonGlobal) : String :=
  -- model review, 2 Dec 2026: the canton is also read where a line carries it under `state`, `usState` or `province`
  -- (before, such a line was answered with Zürich's cantonal taxes).
  let cands := [TaxKernel.K.«canton».str g.raw, TaxKernel.K.«canton».str g.household.raw, TaxKernel.K.«region».str g.raw,
    TaxKernel.K.«region».str g.household.raw, TaxKernel.K.«chIncomeCanton».str g.household.raw, TaxKernel.K.«region».str (g.raw.getObjValD TaxKernel.K.«company».name), g.company.region,
    TaxKernel.K.«state».str g.raw, TaxKernel.K.«state».str g.household.raw, TaxKernel.K.«usState».str g.raw, TaxKernel.K.«usState».str g.household.raw,
    TaxKernel.K.«province».str g.raw, TaxKernel.K.«province».str g.household.raw]
  ((cands.map codeOf).find? (· != "")).getD ""

/-- True when the line states a canton other than Zürich (the model's reference). -/
def isOther (g : CanonGlobal) : Bool :=
  let c := canton g
  c != "" && c != "ZH"

def contains (s pat : String) : Bool := (s.splitOn pat).length > 1

def namesZurich (tax : String) : Bool :=
  contains tax "Zürich" || contains tax "Zurich" || contains tax "ZH"

/-- The 1-based number at the end of an event ("inheritance 2" → 2) or after "(asset " ("vehicle 1 (asset 3)" → 3). -/
def eventNo (ev : String) : Nat :=
  ((ev.splitOn " ").getLast?.bind (·.toNat?)).getD 0

def assetNo (ev : String) : Nat :=
  match ev.splitOn "(asset " with
  | [_, rest] => ((rest.splitOn ")").headD "").toNat?.getD 0
  | _ => 0

/-- A transfer that names Zürich as the taxing canton keeps Zürich's inheritance or gift tax. -/
def transferInZh (g : CanonGlobal) (n : Nat) : Bool :=
  if n == 0 then false else
  let t := (TaxKernel.K.«transfers».arr g.raw).getD (n - 1) Json.null
  codeOf (TaxKernel.K.«taxCanton».str t) == "ZH" || codeOf (TaxKernel.K.«donorDomicile».str t) == "ZH" ||
    codeOf (TaxKernel.K.«estatePlace».str t) == "ZH"

/-- A vehicle registered in Zürich keeps the Verkehrsabgabe. -/
def assetInZh (g : CanonGlobal) (n : Nat) : Bool :=
  if n == 0 then false else
  codeOf (strField ((TaxKernel.K.«assets».arr g.raw).getD (n - 1) Json.null) "region") == "ZH"

/-- The Zürich charges a household or company in canton `cc` does not owe. -/
def zurichCharge (g : CanonGlobal) (c : Charge) : Bool :=
  if c.isId legacyLocalIncomeTaxId then true
  else if !namesZurich c.tax then false
  else if c.oecd == .estate then !transferInZh g (eventNo c.event)
  else if c.oecd == .useOfGoods then !assetInZh g (assetNo c.event)
  else true

def statuteOut (cc : String) : String :=
  s!"StHG Art. 1 (1)-(3), Art. 2 (1): cantonal and communal taxes are levied by the canton of residence under its own law; the line states canton {cc}, so the Zürich tax (the model's reference canton) does not apply"

/-! ## Own cantonal tax: Lucerne income tax (ordinary assessment) and St. Gallen capital benefits

**LU** (SRL 620, StG LU version 4926 in force 1.10.2026, held `exchange/law/CH/rf_op23_ch_lu_stg_render.txt`):
§ 33 (1) c, (2) Berufskosten as the Finanzdepartement's flat rate (3 % of the net wage, at least 2 000, at most 4 000:
ESTV deduction table 2026 for Luzern, `owners/CH/sources/estv_published_deductions2026_0145.json.gz`; travel and meals
not claimed, as the model does for Zürich); § 40 (1) d, f AHV/IV/EO, ALV, NBU and BVG contributions; § 40 (1) g
insurance 2 600 (5 200 married), +700 (+1 500) without pillar contributions, +700 per child; § 40 (2) 5 000 from the
second spouse's earned income; § 42 (1) a 8 100 per child, b 2 000 per child under 14 (own care), e/f 14 % of
50 400 (§ 57 (1) tariff) or 80 700 (§ 57 (2) tariff) less the Reineinkommen; § 57 tariffs (`Cover.luIncomeTicks26`,
2026 table), taxable income rounded down to 100; units 2026: Kanton 1.45, Stadt Luzern 1.45 (Horw 1058: 1.40), as in
`Cover.incomeAssessment26`; § 232 Personalsteuer 50 per household (§ 230 (2)-(3)). Not modelled for LU: self-employment,
unmarried couples (two returns), church tax, qualifying-dividend partial taxation. § 58 capital benefits: `luCapital`.

**SG** (sGS 811.1 Art. 52, held `othertax/wo1/sources/ch_statutes/SG/current.txt`): capital benefits from pension
provision (`capitalWithdrawal`) taxed separately: simple tax 2.2 % (2.0 % married or with children, Art. 52 (3)), no
deductions (Art. 52 (4)), times the Steuerfuss 2026 of Kanton 105 % and Stadt St. Gallen 138 % (ESTV simple rates 2026,
`jobs/mfx09/estv_simple_rates2026.json.gz`). Only this separate tax is modelled for SG. -/

def soloDetail (args : List String) (g : CanonGlobal) (i : Nat) : Json :=
  let a := (TaxKernel.K.«adults».arr g.household.raw).getD i Json.null
  let hh := Json.mkObj [("id", Json.str "solo"), ("year", toJson (2026 : Nat)), ("adults", Json.arr #[a]),
    ("chNbuBp", g.household.raw.getObjValD TaxKernel.K.«chNbuBp».name),
    -- the stated BVG contribution of this adult (key bvg<n>) is that adult's bvg1 in the one-person line
    ("bvg1", g.household.raw.getObjValD ("bvg" ++ toString (i + 1)))]
  (ChGlobal.Y2026.pitLine26 args hh).getObjValD TaxKernel.K.«detail».name

/-- The employee contributions of adult `i` (AHV/IV/EO, ALV, NBU in Rappen; BVG in francs), in francs. -/
def contribution (args : List String) (g : CanonGlobal) (i : Nat) : Int :=
  let d := soloDetail args g i
  divR .halfUp (TaxKernel.K.«ahvIvEoRp».int d + TaxKernel.K.«alvRp».int d + TaxKernel.K.«nbuRp».int d) 100 + TaxKernel.K.«bvgEmployee».int d

structure LuResult where
  reinEinkommen : Int
  taxable : Int
  simpleTicks : Int
  tax : Int
  personal : Int
  deriving Repr, Inhabited

def luSupported (g : CanonGlobal) : Bool :=
  let c := g.household
  g.entity == .household && c.adults.all (·.selfEmployment == 0) &&
    (c.adults.length == 1 || (c.adults.length == 2 && c.married))

def luIncome (args : List String) (g : CanonGlobal) : LuResult :=
  let c := g.household
  let n := c.adults.length
  let married := c.married && n == 2
  let earned := (List.range n).map fun i =>
    let a := c.adults.getD i default
    if a.wages ≤ 0 then (0, 0) else
    let net := pos (a.wages - contribution args g i)
    let bk := min net (max 2000 (min 4000 (divR .halfUp (net * 3) 100)))
    (net - bk, contribution args g i)
  let contribs := (earned.map (·.2)).foldl (· + ·) 0
  let work := (earned.map (·.1)).foldl (· + ·) 0
  let pensions := (c.adults.map (·.pension)).foldl (· + ·) 0
  let einkuenfte := work + pensions + c.interest + c.dividends + c.rentalIncome
  let kids := (c.children.filter (·.age < 25)).length
  let kids14 := (c.children.filter (·.age < 14)).length
  let ins : Int := (if married then 5200 else 2600) + (if contribs == 0 then (if married then 1500 else 700) else 0) + 700 * kids
  let two : Int := if married then
      (match earned with | [(e1, _), (e2, _)] => if e1 > 0 && e2 > 0 then min 5000 (min e1 e2) else 0 | _ => 0) else 0
  let rein := pos (einkuenfte - ins - two)
  let jointTariff := married || kids > 0
  let entl := divR .halfUp (14 * pos ((if jointTariff then 80700 else 50400) - rein)) 100
  let taxable := toMultiple .down 100 (pos (rein - 8100 * kids - 2000 * kids14 - entl))
  let ticks := ChGlobal.Cover.luIncomeTicks26 jointTariff taxable
  let city : Int := if TaxKernel.K.«municipality».str g.household.raw == "1058" || TaxKernel.K.«municipality».str g.raw == "1058" then 14000 else 14500
  let tax := divR .halfUp (ticks * (14500 + city)) 100000000
  { reinEinkommen := rein, taxable, simpleTicks := ticks, tax,
    personal := if c.adults.any (·.age ≥ 18) then 50 else 0 }

/-- StG SG (sGS 811.1) Art. 52 Abs. 2 (version in force 1.1.2026): "Die einfache Steuer beträgt 2,0 Prozent für
gemeinsam steuerpflichtige Ehegatten und 2,2 Prozent für die übrigen Steuerpflichtigen" (basis points). -/
def sgCapitalRateJoint : Int := 200
def sgCapitalRateOther : Int := 220

def sgCapital (g : CanonGlobal) : Int :=
  let cap := pos (TaxKernel.K.«capitalWithdrawal».int g.household.raw)
  if cap == 0 then 0 else
  let rate : Int := if g.household.married || !g.household.children.isEmpty then sgCapitalRateJoint else sgCapitalRateOther
  divR .halfUp (cap * rate * (105 + 138)) 1000000

/-- A line on the model's regional assessed-income route (`Cover.incomeAssessment26`) already has its canton's tax in
`localIncomeTax`; it is not Zürich's. -/
def regionalRoute (args : List String) (g : CanonGlobal) : Bool :=
  ChGlobal.Cover.incomeAssessment26 2026 args g.household

/-- StG LU § 58 (2) (version in force since 1.1.2025, G 2024-074): capital benefits from pension provision taxed
separately, per unit 0.5 % on the first 40,000 and 1 % above; no § 42 social deductions (§ 58 (3)); units 2026 Kanton 1.45
+ Gemeinde (Luzern 1.45, Horw 1.40). 2026-11-30: § 259f (1) (G 2024-074, in force 1.1.2025): "In Abweichung von
§ 58 Absatz 2 beträgt die Steuer je Einheit in den drei Steuerjahren nach Inkrafttreten der Änderung vom 18. März 2024
0,5 Prozent auf den ersten 40 000 Franken und 1,4 Prozent ab 40 000 Franken": 1.4 % above 40,000 for 2025-2027. -/
def luCapital (g : CanonGlobal) : Int :=
  let cap := pos (TaxKernel.K.«capitalWithdrawal».int g.household.raw)
  if cap == 0 then 0 else
  let upper : Int := if g.household.year ≤ 2027 then 140 else 100   -- § 259f (1) for 2025-2027, § 58 (2) after
  let perUnitTicks := min cap 40000 * 50 + pos (cap - 40000) * upper   -- francs x bp
  let city : Int := if TaxKernel.K.«municipality».str g.household.raw == "1058" || TaxKernel.K.«municipality».str g.raw == "1058" then 140 else 145
  divR .halfUp (perUnitTicks * (145 + city)) 1000000

/-- StG AI (GS 640.000, held `exchange/law/CH/rf_op23_ch_ai_stg_render.txt`, version in force since 1.1.2024) Art. 38 (1):
simple tax 0 % on the first 3,000, then 1 / 2 / 3 / 4 / 5 % on further 3,000 each, 6 % and 7 % on 4,000 each, 7.5 % on
4,000, 8 % on 10,000, 8.5 % on 34,000, 9 % on 66,000, 8.5 % on 60,000; (2) above 200,000 8 % of the whole; (5) taxable
income rounded down to 100. Ticks = francs x bp. -/
def aiSimpleTicks (b : Int) : Int :=
  if b > 200000 then b * 800 else
  (Schedule.ofList [(0, 0), (3000, 100), (6000, 200), (9000, 300), (12000, 400), (15000, 500), (18000, 600),
    (22000, 700), (26000, 750), (30000, 800), (40000, 850), (74000, 900), (140000, 850)]).ticks b

/-- Art. 40 (1): capital benefits taxed separately at a quarter of the Art. 38 (1)-(3) rate (married or with children:
the rate of half the amount, Art. 38 (3)), at least 0.5 %; Steuerfüsse 2026 Kanton 96 % + Appenzell 56 % (ESTV simple
rates 2026). -/
def aiCapitalShareDen : Int := 4
def aiCapitalMinBp : Int := 50

/-- Art. 40 Abs. 1 (see above): quarter (`aiCapitalShareDen`), at least 0,5 % (`aiCapitalMinBp`). -/
def aiCapital (g : CanonGlobal) : Int :=
  let cap := pos (TaxKernel.K.«capitalWithdrawal».int g.household.raw)
  if cap == 0 then 0 else
  let b := toMultiple .down 100 cap
  let half := g.household.married || !g.household.children.isEmpty
  let rb := if half then toMultiple .down 100 (b / 2) else b
  -- rate in bp x 10000 of the rate base, quarter, at least 0.5 %
  let rateTicks := if rb == 0 then 0 else aiSimpleTicks rb * 10000 / rb   -- bp x 10000
  let q := max (rateTicks / aiCapitalShareDen) (aiCapitalMinBp * 10000)
  divR .halfUp (b * q * (96 + 56)) (10000 * 10000 * 100)

/-- The canton's own cantonal and communal tax for 2026 (francs), where modelled. -/
def ownIncomeTax (cc : String) (args : List String) (g : CanonGlobal) (_prev : List Charge) : List Charge :=
  if cc == "LU" then
    (if luSupported g && !regionalRoute args g then
      let r := luIncome args g
      [flatCharge .pit "Staats- und Gemeindesteuer Luzern (Einkommen)" r.tax (level := .local) (base := r.taxable)
        (statute := s!"StG LU (SRL 620) §§ 33, 40 (1) d, f, g, 40 (2), 42 (1) a, b, e, f, 57; Reineinkommen {r.reinEinkommen}, steuerbares Einkommen {r.taxable}; einfache Steuer x (Kanton 1.45 + Gemeinde) Einheiten 2026"),
       flatCharge .pit "Personalsteuer Luzern" r.personal (level := .local)
        (statute := "StG LU §§ 230, 232 (1): 50 Franken, Ehegatten zusammen einmal")]
     else [])
    ++ (if luCapital g > 0 then
      [flatCharge .pit "Kapitalleistungssteuer Luzern (Staat und Gemeinde)" (luCapital g) (level := .local)
        (base := pos (TaxKernel.K.«capitalWithdrawal».int g.household.raw))
        (statute := "StG LU (SRL 620) § 58 (1)-(3): je Einheit 0,5 % für die ersten 40 000 Franken und 1,4 % darüber (§ 259f (1), Steuerjahre 2025-2027), gesondert, ohne Sozialabzüge; Einheiten 2026 Kanton 1.45 + Gemeinde")]
      else [])
  else if cc == "AI" && aiCapital g > 0 then
    [flatCharge .pit "Kapitalleistungssteuer Appenzell I.Rh. (Kanton und Bezirk/Gemeinde)" (aiCapital g) (level := .local)
      (base := pos (TaxKernel.K.«capitalWithdrawal».int g.household.raw))
      (statute := "StG AI (GS 640.000, version 1.1.2024) Art. 40 (1): einfache Steuer ein Viertel des Satzes nach Art. 38 Abs. 1-3, mindestens 0,5 %, keine Abzüge; Steuerfüsse 2026 Kanton 96 % + Appenzell 56 % (ESTV 2026)")]
  else if cc == "SG" && sgCapital g > 0 then
    [flatCharge .pit "Kapitalleistungssteuer St. Gallen (Staat und Stadt)" (sgCapital g) (level := .local)
      (base := pos (TaxKernel.K.«capitalWithdrawal».int g.household.raw))
      (statute := "StG SG (sGS 811.1) Art. 52 (1)-(4): einfache Steuer 2,2 % (2,0 % Ehegatten / mit Kindern), keine Abzüge; Steuerfuss 2026 Kanton 105 % + Stadt St. Gallen 138 % (ESTV 2026)")]
  else []

/-! model review, 2 Dec 2026 (CALC-CH-1). (a) A transfer or a vehicle that itself names another canton (`taxCanton`,
`donorDomicile`, `estatePlace`, `region` or `canton` on the transfer; `region` on the asset) does not owe Zürich's
inheritance, gift or vehicle tax even when the line states no canton of residence (ESchG ZH § 2: the canton of the
deceased's or donor's last domicile taxes). (b) Tax year 2025: the same removal of Zürich's cantonal and communal taxes
for a stated canton other than Zürich (StHG Art. 1 (1)-(3)); no other canton's 2025 tax is computed. Before, the 2025
key answered every canton with Zürich's figures. -/
def otherCode (s : String) : Bool :=
  let c := codeOf s
  c != "" && c != "ZH"

def transferOther (g : CanonGlobal) (n : Nat) : Bool :=
  if n == 0 then false else
  let t := (TaxKernel.K.«transfers».arr g.raw).getD (n - 1) Json.null
  !transferInZh g n && (["taxCanton", "donorDomicile", "estatePlace", "region", "canton"].any fun k => otherCode (strField t k))

def assetOther (g : CanonGlobal) (n : Nat) : Bool :=
  if n == 0 then false else otherCode (strField ((TaxKernel.K.«assets».arr g.raw).getD (n - 1) Json.null) "region")

def recordCharge (g : CanonGlobal) (c : Charge) : Bool :=
  namesZurich c.tax && ((c.oecd == .estate && transferOther g (eventNo c.event)) ||
    (c.oecd == .useOfGoods && assetOther g (assetNo c.event)))

def negate (why : String) (cs : List Charge) : List Charge :=
  (cs.filter (·.due != 0)).map fun c =>
    flatCharge c.oecd c.tax (-c.due) (event := c.event) (level := c.level) (bearer := c.bearer) (statute := why)

def recordStatute : String :=
  "StHG Art. 1 (1)-(3); ESchG ZH § 2: the record names another canton (domicile of the deceased or donor, or the canton where the vehicle is registered), so the Zürich tax (the model's reference canton) does not apply; that canton's own tax is not modelled"

def charges25 (args : List String) (g : CanonGlobal) (prev : List Charge) : List Charge :=
  if !isOther g then negate recordStatute (prev.filter (recordCharge g)) else
  negate (statuteOut (canton g)) ((prev.filter (zurichCharge g)).filter fun c =>
    !(c.isId legacyLocalIncomeTaxId && ChGlobal.Cover.incomeAssessment26 2025 args g.household))

def family25 : Family :=
  { name := "1100/4200/4300/5200 canton other than Zürich: Zürich's cantonal taxes removed (2025)",
    covers := [],
    run := charges25 }

def note25 (g : CanonGlobal) : List String :=
  if !isOther g then [] else
  [s!"Canton {canton g}: the cantonal and communal taxes of {canton g} are not modelled for 2025; the Zürich taxes of the model's reference canton are removed (StHG Art. 1), the federal taxes kept"]

def with25 (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++ [family25], unsupported := fun a g => m.unsupported a g ++ note25 g }

def charges (args : List String) (g : CanonGlobal) (prev : List Charge) : List Charge :=
  if !isOther g then negate recordStatute (prev.filter (recordCharge g)) else
  let cc := canton g
  let out := ((prev.filter (zurichCharge g)).filter (·.due != 0)).filter fun c =>
    !(c.isId legacyLocalIncomeTaxId && regionalRoute args g)
  out.map (fun c => flatCharge c.oecd c.tax (-c.due) (event := c.event) (level := c.level) (bearer := c.bearer)
      (statute := statuteOut cc))
  ++ ownIncomeTax cc args g prev ++ ChGlobal.Y2026.CantonIncome.charges cc args g (regionalRoute args g)

def family : Family :=
  { name := "1100/4200/4300/5200 canton of residence other than Zürich",
    covers := [],
    run := charges }

def unsupported (g : CanonGlobal) : List String :=
  if !isOther g then [] else
  let cc := canton g
  (if cc == "LU" && luSupported g then
    ["Canton LU 2026: ordinary cantonal and communal income tax (Stadt Luzern, or Horw with municipality 1058) and Personalsteuer computed; travel and meal costs not claimed, church tax and qualifying-dividend partial taxation not modelled; capital benefits (capitalWithdrawal) taxed separately under § 58; children under 25 counted as in education"]
   else if (ChGlobal.Y2026.CantonIncome.specOf cc).isSome then ChGlobal.Y2026.CantonIncome.note cc g
   else if cc == "SG" then
    [s!"Canton SG: ordinary cantonal and communal income tax not modelled (the Zürich tax is removed); the separate tax on pension capital benefits (capitalWithdrawal, StG SG Art. 52) is computed for the City of St. Gallen"]
   else if cc == "AI" then
    [s!"Canton AI: ordinary cantonal and district income tax not modelled (the Zürich tax is removed); the separate tax on pension capital benefits (capitalWithdrawal, StG AI Art. 40) is computed for Appenzell (Kanton 96 % + 56 %)"]
   else if cc == "NW" then []
   else if cc == "GL" then []
   else
    [s!"Canton {cc}: cantonal and communal income tax (and church tax) of {cc} not modelled; the Zürich tax of the model's reference canton is removed, so 1100 holds the direct federal tax only"])
  ++ (if g.assets.isEmpty then [] else
    [s!"Canton {cc}: Zürich's wealth tax and vehicle tax are removed; {cc}'s own are computed only where the model has a {cc} route"])
  ++ (if g.transfers.isEmpty then [] else
    [s!"Canton {cc}: Zürich's inheritance and gift tax is removed unless the transfer names Zürich (taxCanton, donorDomicile or estatePlace \"ZH\")"])
  ++ (if g.entity == .company then
    [s!"Canton {cc}: cantonal and communal profit and capital tax of {cc} not modelled; Zürich's removed, the direct federal tax kept"] else [])

/-! Guards -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard codeOf "sg" == "SG" && codeOf "St. Gallen" == "SG" && codeOf "Zürich" == "ZH" && codeOf "CH-LU" == "LU"
#guard codeOf "CH" == "" && codeOf "8001" == ""
#guard eventNo "inheritance 2" == 2 && assetNo "vehicle 1 (asset 3)" == 3
#guard namesZurich "Vermögenssteuer Stadt Zürich (Gemeinde)" && !namesZurich "Direkte Bundessteuer (Gewinnsteuer)"

private def lineOf (s : String) : CanonGlobal :=
  match Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default

private def sgLine : CanonGlobal := lineOf "{\"id\":\"x\",\"year\":2026,\"schema\":\"global/2.0\",\"household\":{\"id\":\"x\",\"region\":\"SG\",\"adults\":[{\"age\":45,\"wages\":80000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1,\"relation\":\"unrelated\"},{\"kind\":\"gift\",\"value\":1,\"relation\":\"unrelated\",\"taxCanton\":\"ZH\"}]}"
private def zhLine : CanonGlobal := lineOf "{\"id\":\"x\",\"year\":2026,\"schema\":\"global/2.0\",\"household\":{\"id\":\"x\",\"region\":\"ZH\",\"adults\":[{\"age\":45,\"wages\":80000}]}}"
private def plainLine : CanonGlobal := lineOf "{\"id\":\"x\",\"year\":2026,\"schema\":\"global/2.0\",\"household\":{\"id\":\"x\",\"adults\":[{\"age\":45,\"wages\":80000}]}}"
private def prevEx : List Charge :=
  [(flatCharge .pit "incomeTax" 876).withId legacyIncomeTaxId, (flatCharge .pit "localIncomeTax" 6868 (level := .local)).withId legacyLocalIncomeTaxId,
   flatCharge .estate "Erbschaftssteuer Zürich" 100 (event := "inheritance 1") (level := .state),
   flatCharge .estate "Schenkungssteuer Zürich" 50 (event := "gift 2") (level := .state)]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard canton sgLine == "SG" && isOther sgLine && !isOther zhLine && !isOther plainLine
#guard (charges [] sgLine prevEx).map (·.due) == [-6868, -100, 9235]
#guard (charges [] zhLine prevEx).isEmpty && (charges [] plainLine prevEx).isEmpty

-- LU, single, wages 80 000, age 45: contributions 4 240 + 880 + 4 016 = 9 136; net 70 864; Berufskosten 3 % = 2 126;
-- insurance 2 600: Reineinkommen 66 138; no § 42 (1) e relief (above 50 400); taxable 66 100. § 57 (1):
-- 12 + 32 + 24 + 36 + 116 + 193.50 + 5 % x 41 000 = 2 463.50 per unit; x 2.90 = 7 144.15 -> 7 144; Personalsteuer 50
private def luLine : CanonGlobal := lineOf "{\"id\":\"x\",\"year\":2026,\"schema\":\"global/2.0\",\"household\":{\"id\":\"x\",\"year\":2026,\"region\":\"LU\",\"adults\":[{\"age\":45,\"wages\":80000}]}}"
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (luIncome [] luLine).reinEinkommen == 66138 && (luIncome [] luLine).taxable == 66100
#guard (luIncome [] luLine).tax == 7144 && (luIncome [] luLine).personal == 50
#guard (charges [] luLine [(flatCharge .pit "localIncomeTax" 6868 (level := .local)).withId legacyLocalIncomeTaxId]).map (·.due) == [-6868, 7144, 50]
-- SG capital benefit CHF 20 000, single: 2.2 % x 243 % = 1 069.20 -> 1 069; married 2.0 %: 972
private def sgCap (m : String) : CanonGlobal := lineOf ("{\"id\":\"x\",\"year\":2026,\"schema\":\"global/2.0\",\"household\":{\"id\":\"x\",\"year\":2026,\"region\":\"SG\",\"capitalWithdrawal\":20000" ++ m ++ ",\"adults\":[{\"age\":64}]}}")
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sgCapital (sgCap "") == 1069 && sgCapital (sgCap ",\"married\":true") == 972
-- LU capital benefit CHF 20 000: 0.5 % x 2.90 = 290; CHF 100 000: (200 + 840) x 2.90 = 3 016 (§ 259f 1.4 %);
-- CHF 500 000: (200 + 6 440) x 2.90 = 19 256
private def luCap (v : String) : CanonGlobal := lineOf ("{\"id\":\"x\",\"year\":2026,\"schema\":\"global/2.0\",\"household\":{\"id\":\"x\",\"year\":2026,\"region\":\"LU\",\"capitalWithdrawal\":" ++ v ++ ",\"adults\":[{\"age\":64}]}}")
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard luCapital (luCap "20000") == 290 && luCapital (luCap "100000") == 3016 && luCapital (luCap "500000") == 19256
-- AI: Art. 38 simple tax on 200,000 = 16,000 (= 8 %); capital 100,000 single: simple 7,300 (7.3 %), quarter 1.825 %,
-- x 1.52 = 2,774; 10,000: simple 120 (1.2 %), quarter 0.3 % -> minimum 0.5 %: 50 x 1.52 = 76
#guard aiSimpleTicks 200000 == 160000000 && aiSimpleTicks 100000 == 73000000
private def aiCap (v : String) : CanonGlobal := lineOf ("{\"id\":\"x\",\"year\":2026,\"schema\":\"global/2.0\",\"household\":{\"id\":\"x\",\"year\":2026,\"region\":\"AI\",\"capitalWithdrawal\":" ++ v ++ ",\"adults\":[{\"age\":64}]}}")
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard aiCapital (aiCap "100000") == 2774 && aiCapital (aiCap "10000") == 76

/-! ## Besteuerung nach dem Aufwand (2 Dec 2026)

DBG (SR 642.11) Art. 14: (1) persons without Swiss citizenship, taxable in Switzerland for the first time or after
ten years, with no gainful activity in Switzerland, may pay a tax on expenditure «anstelle der Einkommenssteuer»;
(3) it is assessed on the yearly living costs, «mindestens aber nach dem höchsten der folgenden Beträge»: a. 435 000
Franken; b. «dem Siebenfachen des jährlichen Mietzinses oder des Mietwerts»; d. the sum of the gross Swiss-source
income; (4) «nach dem ordentlichen Steuertarif (Art. 36) berechnet. Die Ermässigung nach Artikel 36 Absatz 2bis
zweiter Satz kommt nicht zur Anwendung».
StG BE (BSG 661.11, version in force 1.1.2026) Art. 16: (1) the same right «anstelle der Einkommens- und
Vermögenssteuern»; (3) a. 400'000 Franken, b. seven times the yearly rent or rental value; (5) «nach dem ordentlichen
Steuertarif (Art. 42 Abs. 1 und 2)»; (6) «Der Vermögenssteuer unterliegen die im Kanton Bern gelegenen Grundstücke»;
(8) at least the ordinary taxes on the Swiss-source gross amounts.
Input: `chLumpSumTaxation` = {livingCosts, annualRent, swissSourceIncome} on the household. Applied for canton BE
(Stadt Bern multipliers) and no wages or self-employment; every income-tax charge of the line is taken back and the
two taxes on the expenditure base are booked. -/

def lumpSumJson (g : CanonGlobal) : Json :=
  match g.household.raw.getObjVal? TaxKernel.K.«chLumpSumTaxation».name with
  | .ok (.obj o) => .obj o
  | _ => match g.raw.getObjVal? TaxKernel.K.«chLumpSumTaxation».name with
    | .ok (.obj o) => .obj o
    | _ => Json.null

def lumpSumAsked (g : CanonGlobal) : Bool :=
  g.entity == .household && (match lumpSumJson g with | .obj _ => true | _ => false)

def lumpSumOk (g : CanonGlobal) : Bool :=
  lumpSumAsked g && canton g == "BE" && g.household.adults.all (fun a => a.wages == 0 && a.selfEmployment == 0)

def lumpSumBase (g : CanonGlobal) (minimum : Int) : Int :=
  let j := lumpSumJson g
  toMultiple .down 100 (max (max (pos (TaxKernel.K.«livingCosts».int j)) minimum)
    (max (7 * pos (TaxKernel.K.«annualRent».int j)) (pos (TaxKernel.K.«swissSourceIncome».int j))))

def lumpSumFederal (joint : Bool) (base : Int) : Int :=
  divR .halfUp (ChTax26.fedBeforeCreditRp false { persons := [], married := joint, yr := 2026 } base) 100

def lumpSumBern (joint : Bool) (base : Int) : Int :=
  let p := ChGlobal.Y2026.CantonIncome.bern
  divR .halfUp (ChGlobal.Y2026.CantonIncome.simpleTicks p joint base * p.units) 100000000

def lumpSumCharges (_args : List String) (g : CanonGlobal) (prev : List Charge) : List Charge :=
  if !lumpSumOk g then [] else
  let joint := g.household.married && g.household.adults.length == 2
  let fb := lumpSumBase g 435000
  let cb := lumpSumBase g 400000
  negate "DBG Art. 14 (1); StG BE Art. 16 (1): the tax on expenditure is paid instead of the income tax" (prev.filter (·.oecd == .pit))
  ++ [flatCharge .pit "direkte Bundessteuer nach dem Aufwand" (lumpSumFederal joint fb) (base := fb)
        (statute := "DBG Art. 14 (3) a (435 000), b (seven times the rent), d (Swiss-source gross income), (4): ordinary tariff of Art. 36, no reduction of Art. 36 (2bis) second sentence"),
      flatCharge .pit "Staats- und Gemeindesteuer BE nach dem Aufwand (Stadt Bern)" (lumpSumBern joint cb) (level := .local) (base := cb)
        (statute := "StG BE (BSG 661.11) Art. 16 (3) a (400 000), b (seven times the rent), (5): ordinary tariff of Art. 42, (8); Steueranlage 2026 Kanton 2.975 + Stadt Bern 1.54")]

def lumpSumFamily : Family :=
  { name := "1100 Besteuerung nach dem Aufwand (DBG Art. 14, StG BE Art. 16)", covers := [], run := lumpSumCharges }

def lumpSumNotes (g : CanonGlobal) : List String :=
  if !lumpSumAsked g then [] else
  if !lumpSumOk g then
    ["chLumpSumTaxation: not applied: the election is modelled for a resident of canton BE (region BE) without wages or self-employment (DBG Art. 14 (1) c: no gainful activity in Switzerland); ordinary taxation is shown"]
  else
    ["chLumpSumTaxation applied (DBG Art. 14, StG BE Art. 16): base = the highest of livingCosts, 435 000 (federal) or 400 000 (Bern), seven times annualRent and swissSourceIncome; the conditions of Art. 14 (1) a-b (no Swiss citizenship, first Swiss residence or after ten years) are taken as met; the wealth tax stays as computed (StG BE Art. 16 (6) limits it to real estate in the canton: not applied); three times the pension price (no own household) is not an input"]

end ChGlobal.Y2026.Cantons
