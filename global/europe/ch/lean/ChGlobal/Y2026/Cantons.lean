import ChGlobal.Model

/-!
# Switzerland 2026: the canton of residence (opusB, 30 Nov 2026)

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
  let cands := [strField g.raw "canton", strField g.household.raw "canton", strField g.raw "region",
    strField g.household.raw "region", strField (g.raw.getObjValD "company") "region", g.company.region]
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
  let t := (arrField g.raw "transfers").getD (n - 1) Json.null
  codeOf (strField t "taxCanton") == "ZH" || codeOf (strField t "donorDomicile") == "ZH" ||
    codeOf (strField t "estatePlace") == "ZH"

/-- A vehicle registered in Zürich keeps the Verkehrsabgabe. -/
def assetInZh (g : CanonGlobal) (n : Nat) : Bool :=
  if n == 0 then false else
  codeOf (strField ((arrField g.raw "assets").getD (n - 1) Json.null) "region") == "ZH"

/-- The Zürich charges a household or company in canton `cc` does not owe. -/
def zurichCharge (g : CanonGlobal) (c : Charge) : Bool :=
  if c.tax == "localIncomeTax" then true
  else if !namesZurich c.tax then false
  else if c.oecd == .estate then !transferInZh g (eventNo c.event)
  else if c.oecd == .useOfGoods then !assetInZh g (assetNo c.event)
  else true

def statuteOut (cc : String) : String :=
  s!"StHG Art. 1 (1)-(3), Art. 2 (1): cantonal and communal taxes are levied by the canton of residence under its own law; the line states canton {cc}, so the Zürich tax (the model's reference canton) does not apply"

/-- The canton's own cantonal and communal income tax for 2026 (francs), where modelled. -/
def ownIncomeTax (_cc : String) (_args : List String) (_g : CanonGlobal) (_prev : List Charge) : List Charge := []

def charges (args : List String) (g : CanonGlobal) (prev : List Charge) : List Charge :=
  if !isOther g then [] else
  let cc := canton g
  let out := (prev.filter (zurichCharge g)).filter (·.due != 0)
  out.map (fun c => flatCharge c.oecd c.tax (-c.due) (event := c.event) (level := c.level) (bearer := c.bearer)
      (statute := statuteOut cc))
  ++ ownIncomeTax cc args g prev

def family : Family :=
  { name := "1100/4200/4300/5200 canton of residence other than Zürich (opusB)",
    covers := [],
    run := charges }

def modelledIncome : List String := []

def unsupported (g : CanonGlobal) : List String :=
  if !isOther g then [] else
  let cc := canton g
  (if modelledIncome.contains cc then [] else
    [s!"Canton {cc}: cantonal and communal income tax (and church tax) of {cc} not modelled; the Zürich tax of the model's reference canton is removed, so 1100 holds the direct federal tax only"])
  ++ (if g.assets.isEmpty then [] else
    [s!"Canton {cc}: Zürich's wealth tax and vehicle tax are removed; {cc}'s own are computed only where the model has a {cc} route"])
  ++ (if g.transfers.isEmpty then [] else
    [s!"Canton {cc}: Zürich's inheritance and gift tax is removed unless the transfer names Zürich (taxCanton, donorDomicile or estatePlace \"ZH\")"])
  ++ (if g.entity == .company then
    [s!"Canton {cc}: cantonal and communal profit and capital tax of {cc} not modelled; Zürich's removed, the direct federal tax kept"] else [])

/-! Guards -/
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
  [flatCharge .pit "incomeTax" 876, flatCharge .pit "localIncomeTax" 6868 (level := .local),
   flatCharge .estate "Erbschaftssteuer Zürich" 100 (event := "inheritance 1") (level := .state),
   flatCharge .estate "Schenkungssteuer Zürich" 50 (event := "gift 2") (level := .state)]

#guard canton sgLine == "SG" && isOther sgLine && !isOther zhLine && !isOther plainLine
#guard (charges [] sgLine prevEx).map (·.due) == [-6868, -100]
#guard (charges [] zhLine prevEx).isEmpty && (charges [] plainLine prevEx).isEmpty

end ChGlobal.Y2026.Cantons
