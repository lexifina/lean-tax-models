import LvGlobal.Sub
import LvGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Latvia 2025: pievienotās vērtības nodoklis (5111) and akcīzes nodoklis (5121)

Sources: likumi.lv (official publisher Latvijas Vēstnesis), "Redakcija uz" 01.07.2025 (`lv/law/pvn_2025-07-01.html`,
`lv/law/akcizes_2025-07-01.html`; the current versions `pvn.html`, `akcizes.html` saved beside them show the later
rates, e.g. spirits 2276 instead of 2115 euro; sha256 in `law/SHA256SUMS`).
* **PVN likums 41. pants (1)**: "1) nodokļa standartlikmi 21 procenta apmērā ... 2) nodokļa samazināto likmi saskaņā ar
  šā likuma 42. pantu: a) 12 procentu apmērā, b) piecu procentu apmērā"; **42. pants**: 12 % (1) medicines, (4)
  "pasažieru un to bagāžas regulāro pārvadājumu pakalpojumiem iekšzemē", (10) "izmitināšanas pakalpojumiem tūristu
  mītnēs"; 5 % (5) books, (7) press. **59. pants (1)**: no registration while supplies in the calendar year have "nav
  pārsniegusi 50 000" euro.
* **Likums "Par akcīzes nodokli" 12. pants (1)** (2025-07-01): "1) alum (par 100 litriem) — 11,3 euro par katru
  absolūtā spirta tilpumprocentu ..., bet ne mazāk kā 22,5 euro par 100 litriem alus"; "3) raudzētajiem dzērieniem (par
  100 litriem): a) ... līdz 6 tilpumprocentiem (ieskaitot) — 89 euro, b) ... virs 6 tilpumprocentiem — 155 euro";
  "5) pārējiem alkoholiskajiem dzērieniem (par 100 litriem absolūtā spirta) — 2115 euro". **13. pants**: cigarettes
  "a) 159,3 euro par 1000 cigaretēm, b) 15 procenti no maksimālās mazumtirdzniecības cenas"; (1¹) not less than "208
  euro par 1000 cigaretēm". **14. pants (1)**: "1) svinu nesaturošam benzīnam ... (par 1000 litriem) — 555 euro";
  "4) dīzeļdegvielai (gāzeļļai) ... (par 1000 litriem) — 467 euro".

## FT review (2026-11-21, second pass): fuel rates for 2025 (pārejas noteikumi)
Same likumi.lv version at 2025-07-01 (`lv/law/akcizes_2025-07-01.txt`). The 14. pants (1) rates the model used (555,
467 euro) apply from 2026-01-01; for 2025 the transitional provisions set lower rates:
* **p. 174**: unleaded petrol "no 2025. gada 1. janvāra līdz 2025. gada 31. decembrim apliek ar nodokli — 532 euro par
  1000 litriem" (p. 173: the 14. pants (1) 1) rate applies from 2026-01-01).
* **p. 180**: diesel (gāzeļļa) "no 2025. gada 1. janvāra līdz 2025. gada 31. decembrim apliek ar nodokli — 440,5 euro"
  per 1000 litres (p. 179: the 467 euro of 14. pants (1) 4) and 6) from 2026-01-01).
* **14. pants (2³)** marked (iezīmēti) oil products of (1) 3), 4), 6): 324 euro per 1000 litres, applied from 2026-01-01
  (p. 168); **p. 169 2)**: "no 2025. gada 1. janvāra līdz 2025. gada 31. decembrim — 236 euro par 1000 litriem". The
  household's `heatingOil` is read as marked gas oil under (2³).
-/

namespace LvGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { proRataFullFromBp := 9501,  -- PVN likums 98. pants (6): darījumu vērtība "ir lielāka par 95 procentiem no kopējo darījumu vērtības, tam ir tiesības atskaitīt nodokli ... pilnā apmērā" (strictly above 95 %) (OWN1, 2026-11-29)
    proRataStepBp := 100,  -- PVN likums 98. pants (9): proporciju "nosaka katru gadu procentu veidā, to noapaļojot līdz skaitlim, kas nepārsniedz nākamo veselo skaitli" (the 2026 key uses this Vat) (OWN1, 2026-11-29)
    name := "Pievienotās vērtības nodoklis", standard := 2100, reduced := 1200, superReduced := 500, threshold := 50000,
    classOf := fun gd => match gd with
      | .medicines | .transport | .hotels => .reduced
      | .books | .newspapers => .superReduced
      | .health | .education | .insurance | .financial | .rent => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "PVN likums 41. pants (1) (21 %, 12 %, 5 %), 42. pants (1), (4), (5), (7), (10); 52. pants (exempt); 59. pants (1) (50 000 euro)"

def excise : Excise :=
  { rates := [
      { good := .petrol, name := "Akcīzes nodoklis (benzīns)", perUnitNum := 532, perUnitDen := 1000, statute := "Par akcīzes nodokli pārejas noteikumi 174. punkts (2025): 532 euro / 1000 l (14. pants (1) 1) 555 euro from 2026)" },
      { good := .diesel, name := "Akcīzes nodoklis (dīzeļdegviela)", perUnitNum := 4405, perUnitDen := 10000, statute := "Par akcīzes nodokli pārejas noteikumi 180. punkts (2025): 440,5 euro / 1000 l (14. pants (1) 4) 467 euro from 2026)" },
      { good := .cigarettes, name := "Akcīzes nodoklis (cigaretes)", perUnitNum := 1316, perUnitDen := 10000, adValoremBp := 1500, minNum := 1719, minDen := 10000, statute := "Par akcīzes nodokli pārejas noteikumi 159 2) (1. 1. - 31. 12. 2025): 131,6 euro / 1000 + 15 % of the maximum retail price, at least 171,9 euro / 1000 (13. pants (1) 2), (1¹) 159,3 / 208 euro from 2027, p. 158)" },
      { good := .beer, name := "Akcīzes nodoklis (alus)", perUnitNum := 98, perUnitDen := 10, onPureAlcohol := true, minNum := 181, minDen := 1000, statute := "Par akcīzes nodokli pārejas noteikumi 147 2) (1. 3. 2025 - 28. 2. 2026): 9,8 euro per % vol per 100 l, at least 18,1 euro / 100 l (12. pants (1) 1) 11,3 / 22,5 euro from 1. 3. 2027, p. 146)" },
      { good := .wine, name := "Akcīzes nodoklis (raudzētie dzērieni)", perUnitNum := 134, perUnitDen := 100, statute := "Par akcīzes nodokli pārejas noteikumi 149 2), 151 2) b) (1. 3. 2025 - 28. 2. 2026): 134 euro / 100 l (12. pants (1) 2), 3) b) 155 euro from 1. 3. 2027, p. 148, 150)" },
      { good := .spirits, name := "Akcīzes nodoklis (pārējie alkoholiskie dzērieni)", perUnitNum := 1955, perUnitDen := 100, onPureAlcohol := true, statute := "Par akcīzes nodokli pārejas noteikumi 155 2) (1. 3. 2025 - 28. 2. 2026): 1955 euro / 100 l absolūtā spirta (12. pants (1) 5) 2115 euro from 1. 3. 2027, p. 154)" },
      { good := .heatingOil, name := "Akcīzes nodoklis (iezīmēta gāzeļļa apkurei)", perUnitNum := 236, perUnitDen := 1000, statute := "Par akcīzes nodokli 14. pants (2³); pārejas noteikumi 169. punkts 2) (2025): 236 euro / 1000 l" }] }

-- provenance: property (well-formedness of the parameter record)
theorem excise_valid : TaxKernel.Global.Excise.wf excise = true := by decide

/-- 2025 fix (2026-11-22, found by the 2026 work, FIXES_2025.md lv): the alcohol rates to 28. 2. 2025, pārejas noteikumi
147 1) (beer 9 euro per % vol, at least 16,7 euro / 100 l), 149 1), 151 1) b) (wine 122 euro / 100 l), 155 1) (spirits
1862 euro / 100 l absolūtā spirta), periods "no 2024. gada 1. marta līdz 2025. gada 28. februārim"; cigarettes and fuels
as in `excise` (whole 2025). -/
def exciseJanFeb : Excise :=
  { rates := excise.rates.map fun r => match r.good with
      | .beer => { r with perUnitNum := 9, perUnitDen := 1, minNum := 167, minDen := 1000, statute := "Par akcīzes nodokli pārejas noteikumi 147 1) (1. 3. 2024 - 28. 2. 2025): 9 euro per % vol per 100 l, at least 16,7 euro / 100 l" }
      | .wine => { r with perUnitNum := 122, perUnitDen := 100, statute := "Par akcīzes nodokli pārejas noteikumi 149 1), 151 1) b) (1. 3. 2024 - 28. 2. 2025): 122 euro / 100 l" }
      | .spirits => { r with perUnitNum := 1862, perUnitDen := 100, statute := "Par akcīzes nodokli pārejas noteikumi 155 1) (1. 3. 2024 - 28. 2. 2025): 1862 euro / 100 l absolūtā spirta" }
      | _ => r }

-- provenance: property (well-formedness of the parameter record)
theorem exciseJanFeb_valid : TaxKernel.Global.Excise.wf exciseJanFeb = true := by decide

/-- Par akcizes nodokli transitionalprovision159(2),2025 wording: sum131.6EUR/1000 and15%maximumretail,minimum171.9EUR/1000; read officialLikumi text as at1July2025
https://likumi.lv/ta/id/81066-par-akcizes-nodokli
The specific and retail components are combined before final whole-currency reporting. -/
def cigaretteDue (specific minimum : Int) (s : Spend) : Int :=
  let ordinary := divR .down (pos s.quantity * specific + pos s.amount * 1500 * 1000) (10000 * 1000)
  max ordinary (divR .down (pos s.quantity * minimum) (10000 * 1000))

def cigaretteCharges (g : CanonGlobal) : List Charge :=
  let lines := g.consumption.filter (fun s => s.good == .cigarettes)
  if g.year != 2025 then excise.charges lines else
  lines.map fun s => charge .excise "Akcīzes nodoklis (cigaretes)" s.quantity id
    (fun _ => cigaretteDue 1316 1719 s) (event := "cigarettes") (bearer := .consumer)
    (statute := "Par akcizes nodokli transitionalprovision159(2),2025 wording: sum131.6EUR/1000 and15%maximumretail,minimum171.9EUR/1000; read officialLikumi text as at1July2025; https://likumi.lv/ta/id/81066-par-akcizes-nodokli")

/-- Par akcīzes nodokli 6. panta otrā daļa: alus is a drink whose alcohol "pārsniedz 0,5 tilpumprocentus"; 0,5 % vol = 50 bp. -/
def beerAbvThresholdBp : Int := 50

private def outsideAlcoholicBeer (g : CanonGlobal) (s : Spend) (index : Nat) : Bool :=
  if (g.year != 2025 && g.year != 2026) || s.good != .beer then false else
  match ((TaxKernel.K.«consumption».arr g.raw)[index]?.getD Lean.Json.null).getObjVal? TaxKernel.K.«abvBp».name with
  | .ok (.num strength) =>
    decide (0 ≤ strength.mantissa ∧ strength.mantissa ≤ beerAbvThresholdBp * (10 : Int) ^ strength.exponent)
  | _ => false

def exciseBasket (g : CanonGlobal) : List (Spend × SpendX) :=
  (consumptionX g).zipIdx.filterMap fun (line, index) =>
    if outsideAlcoholicBeer g line.1 index then none else some line

private def plainCoffee (s : Spend) (x : SpendX) : Bool :=
  s.good == .food && (LvGlobal.LvSub.ofText x.sub == LvGlobal.LvSub.«coffeeGreen» || LvGlobal.LvSub.ofText x.sub == LvGlobal.LvSub.«coffeeRoasted»)

private def coffeeYear (g : CanonGlobal) : Bool := g.year == 2025 || g.year == 2026

/-- Par akcīzes nodokli 15. pants (2): kafijai (par 100 kilogramiem) 142,29 euro, i.e. 14229 cents per 100 kg. -/
def coffeeRate : Int := 14229

def coffeeCharges (g : CanonGlobal) : List Charge :=
  if !coffeeYear g then [] else
  (consumptionX g).filterMap fun (s, x) =>
    if plainCoffee s x && decide (0 < x.massG) then
      some (charge .excise "Akcīzes nodoklis (kafija)" x.massG id
        (fun mass => divR .down (mass * coffeeRate) 10000000) (event := x.sub) (bearer := .consumer)
        (statute := "Par akcīzes nodokli 6. pants (2), 15. pants (2): kafijai (par 100 kilogramiem) 142,29 euro"))
    else none

private def coffeeNotes (g : CanonGlobal) : List String :=
  if !coffeeYear g then [] else
  let items := consumptionX g
  (if items.any (fun (s, x) => plainCoffee s x && decide (x.massG < 0)) then
    ["kafija: net mass (massG) missing or invalid"] else [])
  ++ (if items.any (fun (s, x) => s.good == .food &&
    [LvGlobal.LvSub.«coffeeHusks», LvGlobal.LvSub.«coffeeExtract», LvGlobal.LvSub.«coffeeProducts»].contains (LvGlobal.LvSub.ofText x.sub)) then
    ["kafija: scope or taxable mass of this subtype not determined"] else [])

def alcoholLineExcise (year : Nat) (early late fallback : Excise) (s : Spend) (x : SpendX) : Excise :=
  if s.good != .beer && s.good != .wine && s.good != .spirits then fallback else
  match dateKey? x.date.text with
  | none => fallback
  | some key =>
    let month := key / 100 % 100
    let day := key % 100
    let leap := isLeapYear year
    let endDay := if month == 12 then daysInYear year else daysBeforeMonth leap (month + 1)
    if key / 10000 == year && day ≤ endDay - daysBeforeMonth leap month then
      if month < 3 then early else late
    else fallback

set_option linter.unusedVariables false in
def fam (e : Excise) : Family :=
  { name := "5111 PVN, 5121 akcīzes nodoklis", covers := [.vat, .excise],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat.businessCharge g.company vatStatute] else [])
       ++ ((exciseBasket g).filter (fun (s, _) => s.good != .cigarettes)).flatMap (fun (s, x) =>
         let rate := if g.year == 2025 then alcoholLineExcise 2025 exciseJanFeb excise e s x else e
         rate.charges [s])
       ++ cigaretteCharges g
       ++ coffeeCharges g }

/-- 2025 fallback when a basket item has no usable date: use the case event date (default 1 July). -/
def exciseOn (d : String) : Excise :=
  if (dateKey? d).isSome && decide (d < "2025-03-01") then exciseJanFeb else excise

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 PVN, 5121 akcīzes nodoklis", covers := [.vat, .excise],
     run := fun args g prev => (fam (exciseOn (eventDate g))).run args g prev }]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseOn "2025-02-28").duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } == 744
#guard (exciseOn "2025-03-01").duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } == 782
#guard (exciseOn "2025-13-40").duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } == 782
#guard (exciseOn "garbage").duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } == 782

def absent : List Absent :=
  []

def notes : List String := ["LV 5111/5121: likumi.lv versions at 2025-07-01"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .food) then ["unclassified food at 21 %; qualifying fresh fruit, berries and vegetables and specialized infant food at 12 % (PVN likums 42. pants (16) and (3)) are not separated"] else [])
  ++ (if g.consumption.zipIdx.any (fun (s, index) => outsideAlcoholicBeer g s index) then
    ["beer at or below 0.5 % vol (Par akcīzes nodokli 3. pants (2)): nonalcoholic beverage excise not determined"] else [])
  ++ (if g.consumption.any (fun s => s.good == .wine) then ["wine taken as a fermented beverage over 6 % vol (≤ 6 % vol: the lower rate of 12. pants (1) 3) a), pārejas noteikumi 151 a))"] else [])
  ++ (if g.consumption.any (fun s => s.good == .health || s.good == .education || s.good == .rent || s.good == .financial || s.good == .insurance) then ["exempt supplies (52. pants) taken from the act's structure, not quoted item by item"] else [])
  ++ coffeeNotes g
  ++ (if g.consumption.any (fun s => s.good == .tobaccoOther) then
    ["other tobacco products: excise not calculated; product class and taxable unit are not determined"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 121 } == 21
#guard vat.embedded { good := .hotels, amount := 112 } == 12
#guard vat.embedded { good := .books, amount := 105 } == 5
#guard vat.net { turnover := 50000, sales := [{ good := .other, net := 50000 }] } == 0
-- 2025 fix (2026-11-22): pārejas noteikumi 2025 rates (were the 12., 13. pants main-text rates, in force from 2027)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard excise.duty { good := .cigarettes, amount := 200, quantity := 1000000 } == 171
#guard excise.duty { good := .cigarettes, amount := 400, quantity := 1000000 } == 131 + 60
#guard excise.duty { good := .beer, amount := 300, quantity := 100000, abvBp := 500 } == 49
#guard excise.duty { good := .beer, amount := 300, quantity := 100000, abvBp := 100 } == 18
#guard excise.duty { good := .wine, amount := 800, quantity := 100000, abvBp := 1200 } == 134
#guard excise.duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } == 782
#guard exciseJanFeb.duty { good := .beer, amount := 300, quantity := 100000, abvBp := 500 } == 45
#guard exciseJanFeb.duty { good := .beer, amount := 300, quantity := 100000, abvBp := 100 } == 16
#guard exciseJanFeb.duty { good := .wine, amount := 800, quantity := 100000, abvBp := 1200 } == 122
#guard exciseJanFeb.duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } == 744
#guard exciseJanFeb.duty { good := .cigarettes, amount := 400, quantity := 1000000 } == excise.duty { good := .cigarettes, amount := 400, quantity := 1000000 }
#guard exciseJanFeb.duty { good := .petrol, amount := 1700, quantity := 1000000 } == 532
#guard excise.duty { good := .petrol, amount := 1700, quantity := 1000000 } == 532
#guard excise.duty { good := .diesel, amount := 1600, quantity := 1000000 } == 440
#guard excise.duty { good := .heatingOil, amount := 1000, quantity := 1000000 } == 236

end LvGlobal.Consumption

-- B4 excise statute tests: begin (expected values: the specific rate printed in the saved official text x a round quantity, arithmetic only; not the model's output)
-- provenance: statute (law/akcizes_2025-07-01.txt: "odokli: 1) no 2024. gada 1. marta līdz 2025. gada 28. februārim — 122 euro par 100 litriem; 2) no 2025. gada 1. marta līdz 2026. gada 28. februārim — 134 euro par 100 litriem; 3) no 2026. gada", quoted; 134 euro par 100 litriem, 1 March 2025 to 28 February 2026, wine): 1,000 litres x 1.34 = 1,340.00
#guard (LvGlobal.Consumption.excise.rates[4]!).specific { good := .wine, amount := 0, quantity := 1000000 } == 1340
-- provenance: statute (law/akcizes_2025-07-01.txt: "4. gada 1. marta līdz 2025. gada 28. februārim — 1862 euro par 100 litriem absolūtā spirta; 2) no 2025. gada 1. marta līdz 2026. gada 28. februārim — 1955 euro par 100 litriem absolūtā spirta; 3", quoted; 1955 euro par 100 litriem absolūtā spirta, 1 March 2025 to 28 February 2026): 1,000 l at 40 % vol = 400 l of pure alcohol x 19.55 = 7,820.00
#guard (LvGlobal.Consumption.excise.rates[5]!).specific { good := .spirits, amount := 0, quantity := 1000000, abvBp := 4000 } == 7820
-- B4 excise statute tests: end
