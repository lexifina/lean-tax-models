import CzGlobal.Consumption
import TaxKernel.WellFormed

/-! # Czechia 2026: VAT and excise

Official e-Sbírka, Act 353/2003, versions 2025-01-01, 2025-07-01 and 2026-01-01;
the requested 2026-11-01 text resolves to 2026-01-01. Sources, hashes and conditions:
owners/CZ/EXCISE_LAW.md and EXCISE_QUOTES.md.

§ 70 (1): ordinary spirits "41 050 Kč/hl etanolu" in 2026; 2025 "39 100 Kč/hl etanolu".
Act 349/2023, Article LIV point 22 and Article CXIV(g): effective 1 January 2026.
§ 69: "množství lihu menší než 0,005 hl etanolu se zaokrouhluje na 3 desetinná místa".
§ 104 (1): cigarettes "30 %", "2,39 Kč/kus", "celkem nejméně však 4,66 Kč/kus".
§ 104 (3): the components are a "součet"; (7) applies the minimum when greater.
Tax Code 280/2009 § 146 (1): "Daň se zaokrouhluje na celé koruny nahoru";
(3): "Postupné zaokrouhlování ve dvou nebo více stupních je nepřípustné".
The pre-existing VAT and other product definitions are retained.
-/

namespace CzGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global

def ev : String :=
  "2026: VAT and other product definitions retained; spirits and cigarette provisions separately read in official e-Sbírka"

def spiritsStatute : String :=
  "zákon 353/2003 Sb. §§ 67, 69-70 (2026): více než 1,2 % objemových etanolu; 41 050 Kč/hl etanolu; below 0.005 hl round to three decimal places; zákon 349/2023 čl. LIV bod 22, čl. CXIV(g); daňový řád § 146"

def cigStatute : String :=
  "zákon 353/2003 Sb. § 104 (1) as in force 2026 (e-Sbírka): 30 % + 2,39 Kč/kus, nejméně 4,66 Kč/kus"

def excise : Excise :=
  { CzGlobal.Consumption.excise with
    rates := CzGlobal.Consumption.excise.rates.map fun r =>
      if r.good == .cigarettes then { r with perUnitNum := 239, minNum := 466, statute := cigStatute }
      else if r.good == .spirits then { r with perUnitNum := 41050, perUnitDen := 100, statute := spiritsStatute }
      else r }

-- provenance: property (well-formedness of the parameter record)
theorem excise_valid : TaxKernel.Global.Excise.wf excise = true := by decide

/-- § 104 (3), (4), (7): combine the specific and retail components before final rounding. -/
def cigaretteDue2026 (s : Spend) : Int :=
  let ordinary := divR .up (pos s.quantity * 239 * 10000 + pos s.amount * 3000 * 100 * 1000) (100 * 1000 * 10000)
  let minimum := divR .up (pos s.quantity * 466) (100 * 1000)
  max ordinary minimum

def cigaretteCharges (g : CanonGlobal) : List Charge :=
  (g.consumption.filter (fun s => s.good == .cigarettes)).map fun s =>
    charge .excise "Spotřební daň z tabákových výrobků (cigarety)" s.quantity id
      (fun _ => cigaretteDue2026 s) (eventTag := some (.goods .cigarettes)) (bearer := .consumer)
      (statute := cigStatute ++ "; § 104 (3), (4), (7); daňový řád § 146")

def spiritsCharges (g : CanonGlobal) : List Charge :=
  (g.consumption.filter (fun s => s.good == .spirits)).map fun s =>
    charge .excise "Spotřební daň z lihu" s.quantity id
      (fun _ =>
        -- § 67 (1): "více než 1,2 % objemových etanolu".
        if s.abvBp <= 120 then 0 else
        let volume := pos s.quantity * pos s.abvBp
        if volume < 5000000 then
          divR .up (((volume + 500000) / 1000000) * 41050) 1000
        else divR .up (volume * 41050) 1000000000)
      (eventTag := some (.goods .spirits)) (bearer := .consumer) (statute := spiritsStatute)

/-! Tobacco products other than cigarettes, and heated tobacco products, 2026 (reviewer MQ4).
zákon 353/2003 Sb. as in force from 1.1.2026 (rates set by zákon 349/2023 Sb. from 1.1.2026; e-Sbírka text via
Global law czechia-law@e264a93, law/spd_gl_20260101.txt):
§ 102 (3): "Základem daně u doutníků a cigarillos je množství vyjádřené v kusech a u tabáku ke kouření množství
vyjádřené v kilogramech zaokrouhlené na 3 desetinná místa nahoru."
§ 104 (1): "doutníky, cigarillos ... 2,78 Kč/kus"; "tabák ke kouření | základní sazba | 3 650 Kč/kg";
"snížená sazba pro tabák do vodní dýmky | 654 Kč/kg" (2025-H2: 2,65 Kč/kus, 3 470 and 623 Kč/kg).
§ 104 (2): "Výše daně u doutníků, cigarillos a tabáku ke kouření se vypočítá jako součin základu daně a pevné sazby daně".
§ 130b (1): the base is "množství náplně ... vyjádřené v gramech zaokrouhlené na 1 desetinné místo".
§ 130c (1): "Sazba daně ze zahřívaných tabákových výrobků se stanoví ve výši 4,57 Kč/g." (2025-H2: 3,97 Kč/g); (2) součin.
§ 105 (2) (a): samples taken by the tax administrator are exempt (input czSampleTakenByTaxAuthority; § 130 (4) applies
the tobacco-product rules to heated tobacco). Daňový řád § 146 (1): "Daň se zaokrouhluje na celé koruny nahoru".
Input: good tobaccoOther with sub cigar / cigarillo (quantity in thousandths of a piece, whole pieces only) or
smokingTobacco / waterPipeTobacco / heatedTobacco (quantity in thousandths of a kilogram, i.e. grams; heated tobacco:
grams of filling). -/
def tobaccoOtherRate2026? (sub : String) : Option (Int × Int) :=
  if sub == "cigar" || sub == "cigarillo" then some (278, 100000)
  else if sub == "smokingTobacco" then some (3650, 1000)
  else if sub == "waterPipeTobacco" then some (654, 1000)
  else if sub == "heatedTobacco" then some (457, 100)
  else none

def tobaccoOtherValid2026 (sub : String) (q : Int) : Bool :=
  q >= 0 && (tobaccoOtherRate2026? sub).isSome && !((sub == "cigar" || sub == "cigarillo") && q % 1000 != 0)

/-- § 104 (2) / § 130c (2): base x fixed rate; daňový řád § 146 (1): rounded up to the whole crown. -/
def tobaccoOtherDue2026 (sub : String) (q : Int) : Int :=
  match tobaccoOtherRate2026? sub with
  | none => 0
  | some (num, den) => divR .up (q * num) den

/-- L057 (reviewer D11): the typed identity of the 2026 other-tobacco excise charge (isYearSpecific selects it by this id). -/
def tobaccoOther26Id : ChargeId := ⟨"cz.tobaccoOther2026"⟩

def tobaccoOtherCharges2026 (g : CanonGlobal) : List Charge :=
  (CzGlobal.Consumption.tobaccoOtherFacts g).filterMap fun (s, j) => (fun (c : Charge) => c.withId tobaccoOther26Id) <$>
    let sub := TaxKernel.K.«sub».str j
    if TaxKernel.K.«czSampleTakenByTaxAuthority».bool j || !tobaccoOtherValid2026 sub s.quantity then none else
    some (charge .excise
      (if sub == "heatedTobacco" then "Spotřební daň ze zahřívaných tabákových výrobků" else "Spotřební daň z tabákových výrobků (ostatní výrobky)")
      s.quantity id (fun _ => tobaccoOtherDue2026 sub s.quantity) (event := "tobacco product 2026") (bearer := .consumer)
      (statute := if sub == "heatedTobacco" then
        "zákon 353/2003 Sb. §§ 130a-130c as in force 1.1.2026 (zákon 349/2023): 4,57 Kč/g náplně; § 105 (2) (a) with § 130 (4); daňový řád § 146"
      else
        "zákon 353/2003 Sb. §§ 102 (3), 104 (1)-(2), 105 (2) (a) as in force 1.1.2026 (zákon 349/2023): doutníky, cigarillos 2,78 Kč/kus; tabák ke kouření 3 650 Kč/kg, do vodní dýmky 654 Kč/kg; daňový řád § 146"))

def tobaccoOtherUnsupported2026 (g : CanonGlobal) : List String :=
  let facts := (CzGlobal.Consumption.tobaccoOtherFacts g).filter (fun (_, j) => !TaxKernel.K.«czSampleTakenByTaxAuthority».bool j)
  (if facts.any (fun (s, j) => !tobaccoOtherValid2026 (TaxKernel.K.«sub».str j) s.quantity) then
    ["tobacco products other than cigarettes (2026): unknown product class (sub: cigar, cigarillo, smokingTobacco, waterPipeTobacco, heatedTobacco), negative quantity or part of a cigar; no duty computed for that line"] else [])
  ++ (if facts.any (fun (s, j) => tobaccoOtherValid2026 (TaxKernel.K.«sub».str j) s.quantity) then
    ["tobacco products other than cigarettes (2026): duty per line rounded up to the crown (daňový řád § 146); quantities in whole grams or pieces; other § 105 exemptions and the taxes on other tobacco and nicotine products (§§ 130h ff.) not modelled"] else [])

/-- The 2025 consumption caveats with the 2025-only tobacco lines replaced by the 2026 ones. -/
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  let old := CzGlobal.Consumption.tobaccoOtherUnsupported g
  (CzGlobal.Consumption.unsupported args g).filter (fun m => !old.contains m) ++ tobaccoOtherUnsupported2026 g

-- L057 (reviewer D11): by the typed tag the excise rules set (ChargeEvent.goods), not by the event text
def isYearSpecific (ch : Charge) : Bool :=
  (ch.isEvent (.goods .cigarettes)) || (ch.isEvent (.goods .spirits)) || (ch.isEvent (.goods .beer)) || (ch.isEvent (.goods .electricity)) || (ch.isId tobaccoOther26Id)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 DPH, 5121 spotřební daně", covers := [.vat, .excise],
     run := fun args g prev =>
       (CzGlobal.Consumption.vatCharges g
       ++ excise.charges (g.consumption.filter (fun s => s.good != .cigarettes && s.good != .spirits))
       ++ spiritsCharges g ++ cigaretteCharges g ++ CzGlobal.Consumption.beerCharges g ++ CzGlobal.Consumption.electricityCharges g ++ tobaccoOtherCharges2026 g).map fun ch => if isYearSpecific ch then ch else { ch with statute := ch.statute ++ "; 2026: " ++ ev } }]

-- 2026: 1 000 cigarettes at 5 000 Kč: 1 500 + 2 390 < 4 660 (the minimum binds); at 9 000 Kč: 2 700 + 2 390 = 5 090
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard excise.duty { good := .cigarettes, amount := 5000, quantity := 1000000 } == 4660
#guard excise.duty { good := .cigarettes, amount := 9000, quantity := 1000000 } == 5090
-- the year boundary: the 2025 definition on the same cases (minimum 4 440; 2 700 + 2 280)
#guard CzGlobal.Consumption.excise.duty { good := .cigarettes, amount := 5000, quantity := 1000000 } == 4440
#guard CzGlobal.Consumption.excise.duty { good := .cigarettes, amount := 9000, quantity := 1000000 } == 4980
-- around the 2026 minimum (7 566,67 Kč): 7 500 Kč binds (2 250 + 2 390 = 4 640 < 4 660), 8 000 Kč does not (4 790)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard excise.duty { good := .cigarettes, amount := 7500, quantity := 1000000 } == 4660
#guard excise.duty { good := .cigarettes, amount := 8000, quantity := 1000000 } == 4790
-- 2025 at 7 500 Kč: 2 250 + 2 280 = 4 530 > 4 440 (no minimum)
#guard CzGlobal.Consumption.excise.duty { good := .cigarettes, amount := 7500, quantity := 1000000 } == 4530
-- Other retained excise definitions
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard excise.duty { good := .petrol, amount := 40000, quantity := 1000000 } == 12840
#guard excise.duty { good := .diesel, amount := 40000, quantity := 1000000 } == 9950

end CzGlobal.Y2026.Consumption

-- B7 statute tests: begin (Kč, 2026 consumption lines; expected values by arithmetic from the anchored zákon 353/2003 § 104 rates (CzGlobal/Anchors.lean); not the model's output)
section B7Cig
private def b7g (s : String) : TaxKernel.Global.CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
/- Zákon 353/2003 Sb. § 104 (2026): cigarettes 30 % of the retail price plus 2,39 Kč a piece, at least 4,66 Kč a piece;
   daňový řád § 146: the tax rounded up to whole Kč. A pack of 20 at 200 Kč: 60 + 47,80 = 107,80 -> 108 (minimum 93,20);
   at 100 Kč: 30 + 47,80 = 77,80 < 93,20 -> 94. -/
-- provenance: statute (zákon 353/2003 Sb. § 104 (3), (4), daňový řád § 146, via anchor anchor_CzGlobal_Y2026_Consumption_cigaretteDue2026_a21)
#guard (CzGlobal.Y2026.Consumption.cigaretteCharges (b7g "{\"id\":\"c\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":200,\"quantity\":20000},{\"good\":\"cigarettes\",\"amount\":100,\"quantity\":20000}]}")).map (·.due) == [108, 94]
end B7Cig
-- B7 statute tests: end

-- MQ4 statute tests: begin (Kč; expected values by arithmetic from zákon 353/2003 Sb. § 104 (1)-(2) and § 130c as in
-- force 1.1.2026 (law/spd_gl_20260101.txt) and daňový řád § 146 (1) (round up); not the model's output)
section MQ4Tob
private def mq4g (s : String) : TaxKernel.Global.CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
private def mq4Lines : String :=
  "{\"id\":\"t\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40}]},\"consumption\":[" ++
  "{\"good\":\"tobaccoOther\",\"sub\":\"cigar\",\"amount\":500,\"quantity\":10000}," ++
  "{\"good\":\"tobaccoOther\",\"sub\":\"smokingTobacco\",\"amount\":400,\"quantity\":50}," ++
  "{\"good\":\"tobaccoOther\",\"sub\":\"waterPipeTobacco\",\"amount\":300,\"quantity\":200}," ++
  "{\"good\":\"tobaccoOther\",\"sub\":\"heatedTobacco\",\"amount\":150,\"quantity\":6}," ++
  "{\"good\":\"tobaccoOther\",\"sub\":\"smokingTobacco\",\"amount\":9000,\"quantity\":1000}," ++
  "{\"good\":\"tobaccoOther\",\"sub\":\"cigarillo\",\"amount\":100,\"quantity\":20000,\"czSampleTakenByTaxAuthority\":true}," ++
  "{\"good\":\"tobaccoOther\",\"sub\":\"cigar\",\"amount\":50,\"quantity\":1500}]}"
/- § 104 (1)-(2): 10 cigars x 2,78 = 27,80 -> 28; 0,050 kg smoking tobacco x 3 650 = 182,50 -> 183; 0,200 kg water-pipe
   tobacco x 654 = 130,80 -> 131; § 130c: 6 g filling x 4,57 = 27,42 -> 28; 1 kg smoking tobacco = 3 650;
   § 105 (2) (a): the sample is exempt; 1,5 cigars is not a whole piece (no duty, reported). -/
-- provenance: statute (zákon 353/2003 Sb. §§ 102 (3), 104 (1)-(2), 105 (2) (a), 130b-130c, daňový řád § 146, via anchors anchor_CzGlobal_Y2026_Consumption_tobaccoOtherRate2026_mq4 / _heated_mq4)
#guard (CzGlobal.Y2026.Consumption.tobaccoOtherCharges2026 (mq4g mq4Lines)).map (·.due) == [28, 183, 131, 28, 3650]
#guard (CzGlobal.Y2026.Consumption.tobaccoOtherUnsupported2026 (mq4g mq4Lines)).length == 2
end MQ4Tob
-- MQ4 statute tests: end
