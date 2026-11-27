import CzGlobal.Pit
import TaxKernel.Global2.Basket

/-!
# Czechia 2025: daň z přidané hodnoty (5111) and spotřební daně (5121)

Sources: zákon č. 235/2004 Sb. (DPH) and č. 353/2003 Sb. (spotřební daně) in the wording in force on 1 July 2025
("235/2004 verze 68", `spd_zneni-20250701.html`) from zakonyprolidi.cz, a private
publisher of the consolidated texts (the official e-Sbírka serves script-only pages): structure and figures from the
statute, publisher not official.
* **DPH § 47 (1)**: "a) základní sazba daně ve výši 21 %, nebo b) snížená sazba daně ve výši 12 %"; (3) goods in
  příloha č. 3 (food, water, medicines ...), (4) services in příloha č. 2 (accommodation, restaurants, passenger
  transport ...) at the reduced rate. **§ 6 (1)**: a taxable person becomes a payer after a year "ve kterém její obrat
  v tuzemsku překročil částku 2000000 Kč". Exempt without credit: §§ 54-58 (financial, insurance, letting, education,
  health).
* **Spotřební daně § 48**: "motorové benziny ... s obsahem olova do 0,013 g/l včetně 12840 Kč/1000 l"; "střední oleje a
  těžké plynové oleje ... 9950 Kč/1000 l". **§ 70**: líh "39 100 Kč/hl etanolu". **§ 96**: "Tichá vína ... 0 Kč/hl".
  **§ 104 (1)**: cigarety "30 %", "2,28 Kč/kus", "celkem nejméně však 4,44 Kč/kus".

## FT review (2026-11-21): heating oil
Same text. Gas oil (KN 2710 19 43 to 2710 19 48, 2710 20 11 to 2710 20 19) is a
"těžký plynový olej" of **§ 45 (1) b)** whatever its use; **§ 48 (1)**: "střední oleje a těžké plynové oleje podle § 45
odst. 1 písm. b) 9950 Kč/1000 l". There is no separate heating rate: **§ 56 (1), (6)** give a person who used such
marked and dyed oil "pro výrobu tepla" a refund ("Daň se vrací ve výši daně snížené o 660 Kč/1000 l"), claimed by a
quarterly return with records per heating device (§ 56 (7)-(10)). The household's `heatingOil` bears the § 48 rate in
its price; the § 56 refund is a claim the entity does not state (listed, not computed).
-/

namespace CzGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Daň z přidané hodnoty", standard := 2100, reduced := 1200, threshold := 2000000,
    classOf := fun gd => match gd with
      | .food | .nonAlcoholic | .water | .medicines | .hotels | .restaurants | .transport => .reduced
      | .health | .education | .financial | .insurance | .rent => .exempt
      | _ => .standard }

def vatStatute : String := "zákon 235/2004 Sb. § 47 (1), (3), (4), přílohy 2, 3; §§ 54-58; § 6 (1) (2 000 000 Kč)"

/-- Act 235/2004 § 47 (1), (3), Annexes 2-3, both 2025/2026.
"základní sazba daně ve výši 21 %"; Annex 3 food: "Mimo nápojů a vody; to neplatí pro vybrané nápoje."
Selected milk/substitute products need their stated classification; the ordinary beverage rule is general.
Official URLs, dates, original words and hashes: owners/CZ/BEVERAGE_LAW.md and BEVERAGE_QUOTES.md. -/
def beverageYear (g : CanonGlobal) : Bool := g.year == 2025 || g.year == 2026

def vatForYear (g : CanonGlobal) : Vat :=
  if beverageYear g then
    { vat with classOf := fun gd => if gd == .nonAlcoholic then .standard else vat.classOf gd }
  else vat

def statedBeverageClass (gd : Good) (j : Lean.Json) : Bool :=
  gd == .nonAlcoholic && strField j "sub" != ""

/-- Publication CN/content conditions are not represented by the generic product labels.
Act 235/2004 § 71i (1), (3): "Osvobození od daně s nárokem na odpočet daně" for qualifying books;
§ 47 (1), (3) and Annex 3: "Noviny, časopisy a periodika" with content restrictions.
Both 2025/2026 official texts and conditions: owners/CZ/VAT_SCOPE_REVIEW.md and VAT_SCOPE_QUOTES.md.
An unclassified publication receives no computed VAT amount, not a deemed exemption. -/
def publicationClassUnknown (gd : Good) : Bool := gd == .books || gd == .newspapers

def companyPublicationUnknown (g : CanonGlobal) : Bool :=
  beverageYear g && (g.company.sales.any (fun s => publicationClassUnknown s.good) ||
    g.company.inputs.any (fun s => publicationClassUnknown s.good))

def publicationUnsupported (g : CanonGlobal) : List String :=
  if !beverageYear g then [] else
  (if g.consumption.any (fun s => publicationClassUnknown s.good) then
    ["VAT: publication CN/content conditions under section 71i and Annex 3 are not modelled; no VAT computed for book/newspaper basket lines"] else []) ++
  (if g.entity == .company && companyPublicationUnknown g then
    ["VAT: publication sale/input classification is not modelled; company VAT is not computed, including input deduction"] else [])

def vatBasketLines (g : CanonGlobal) : List Spend :=
  if !beverageYear g then g.consumption else
  g.consumption.zipIdx.filterMap fun (s, i) =>
    if publicationClassUnknown s.good || statedBeverageClass s.good ((arrField g.raw "consumption").getD i Lean.Json.null) then none else some s

def companyBeverageUnknown (g : CanonGlobal) : Bool :=
  if !beverageYear g then false else
  let j := match g.raw.getObjVal? "company" with | .ok x => x | _ => Lean.Json.null
  (g.company.sales.zipIdx.any fun (s, i) => statedBeverageClass s.good ((arrField j "sales").getD i Lean.Json.null)) ||
  (g.company.inputs.zipIdx.any fun (s, i) => statedBeverageClass s.good ((arrField j "inputs").getD i Lean.Json.null))

def hasBeverage (g : CanonGlobal) : Bool :=
  g.consumption.any (·.good == .nonAlcoholic) || g.company.sales.any (·.good == .nonAlcoholic) ||
    g.company.inputs.any (·.good == .nonAlcoholic)

def beverageVatStatute (g : CanonGlobal) : String :=
  vatStatute ++ (if beverageYear g && hasBeverage g then
    "; zákon 235/2004 Sb. § 47 (1), (3), přílohy 2-3 (2025/2026): ordinary non-alcoholic beverages 21 %, selected drinks require their product classification; https://www.e-sbirka.cz/eli/cz/sb/2004/235" else "")

def vatCharges (g : CanonGlobal) : List Charge :=
  let v := vatForYear g
  let xs := vatBasketLines g
  (if xs.isEmpty then [] else [v.basketCharge xs (beverageVatStatute g)]) ++
  (if g.entity == .company && !g.company.sales.isEmpty && !companyBeverageUnknown g && !companyPublicationUnknown g then
    [v.businessCharge g.company (beverageVatStatute g)] else [])

def beverageUnsupported (g : CanonGlobal) : List String :=
  if !beverageYear g then [] else
  (if g.consumption.zipIdx.any (fun (s, i) => statedBeverageClass s.good ((arrField g.raw "consumption").getD i Lean.Json.null)) then
    ["VAT: stated non-alcoholic beverage subcategory is not modelled; no VAT computed for that basket line"] else []) ++
  (if g.entity == .company && companyBeverageUnknown g then
    ["VAT: stated non-alcoholic beverage sale/input subcategory is not modelled; company VAT is not computed"] else []) ++
  (if hasBeverage g then
    ["VAT: ordinary non-alcoholic beverages use 21%; Annexes 2-3 selected milk/substitute beverage exceptions require product facts and are not modelled"] else [])

def excise : Excise :=
  { rates := [
      { good := .petrol, name := "Spotřební daň z minerálních olejů (benzin)", perUnitNum := 12840, perUnitDen := 1000, statute := "zákon 353/2003 Sb. § 48: 12 840 Kč / 1 000 l" },
      { good := .diesel, name := "Spotřební daň z minerálních olejů (nafta)", perUnitNum := 9950, perUnitDen := 1000, statute := "zákon 353/2003 Sb. § 48: 9 950 Kč / 1 000 l" },
      { good := .cigarettes, name := "Spotřební daň z tabákových výrobků (cigarety)", perUnitNum := 228, perUnitDen := 100, adValoremBp := 3000, minNum := 444, minDen := 100, statute := "zákon 353/2003 Sb. § 104 (1): 30 % + 2,28 Kč/kus, nejméně 4,44 Kč/kus" },
      { good := .spirits, name := "Spotřební daň z lihu", perUnitNum := 391, onPureAlcohol := true, statute := "zákon 353/2003 Sb. § 70: 39 100 Kč/hl etanolu (2025)" },
      { good := .wine, name := "Spotřební daň z vína (tichá vína)", statute := "zákon 353/2003 Sb. § 96: tichá vína 0 Kč/hl" },
      { good := .heatingOil, name := "Spotřební daň z minerálních olejů (topný plynový olej)", perUnitNum := 9950, perUnitDen := 1000, statute := "zákon 353/2003 Sb. § 45 (1) b), § 48 (1): 9 950 Kč / 1 000 l (§ 56 refund to 660 Kč on a claim not applied)" }] }

/-- Act353/2003sections104(3),(4),(7): sum specific2.28CZK/stick and30percentretail, minimum4.44CZK/stick; Act349/2023ArtLIVpoint33 effective1January2025
https://www.e-sbirka.cz/eli/cz/sb/2003/353
The specific and retail components are combined before final whole-currency reporting. -/
def cigaretteDue2025 (s : Spend) : Int :=
  let ordinary := divR .up (pos s.quantity * 228 * 10000 + pos s.amount * 3000 * 100 * 1000) (100 * 1000 * 10000)
  let minimum := divR .up (pos s.quantity * 444) (100 * 1000)
  max ordinary minimum

def cigaretteCharges (g : CanonGlobal) : List Charge :=
  let lines := g.consumption.filter (fun s => s.good == .cigarettes)
  if g.year != 2025 then excise.charges lines else
  lines.map fun s => charge .excise "Spotřební daň z tabákových výrobků (cigarety)" s.quantity id
    (fun _ => cigaretteDue2025 s) (event := "cigarettes") (bearer := .consumer)
    (statute := "Act353/2003sections104(3),(4),(7): sum specific2.28CZK/stick and30percentretail, minimum4.44CZK/stick; Act349/2023ArtLIVpoint33 effective1January2025; https://www.e-sbirka.cz/eli/cz/sb/2003/353")

/-- Act353/2003sections69-70: ethanolquantity at100percentABV, measured in hectolitres.
Act349/2023ArtLIVpoint21: 39100CZK/hl from1January2025. Section69: below0.005hl roundto3decimalhl; otherwise retainvolume fractions. TaxCode280/2009section146(1) rounds finaltax towholeCZK upward;146(3) prohibits successive calculationrounding.
https://www.e-sbirka.cz/eli/cz/sb/2003/353 ; https://www.e-sbirka.cz/eli/cz/sb/2023/349 -/
def spiritsCharges2025 (g : CanonGlobal) : List Charge :=
  let lines := g.consumption.filter (fun s => s.good == .spirits)
  if g.year != 2025 then excise.charges lines else
  lines.map fun s => charge .excise "Spotřební daň z lihu" s.quantity id
    (fun _ =>
      -- § 67 (1): "více než 1,2 % objemových etanolu".
      if s.abvBp <= 120 then 0 else
      let volume := pos s.quantity * pos s.abvBp
      if volume < 5000000 then
        divR .up (((volume + 500000) / 1000000) * 391) 10
      else divR .up (volume * 391) 10000000)
    (event := "spirits") (bearer := .consumer)
    (statute := "Act353/2003sections69-70; Act349/2023ArtLIVpoint21 effective1January2025;39100CZK/hlpureethanol; below0.005hl roundedto3decimalhl;TaxCode146 finalwholeCZK upward; https://www.e-sbirka.cz/eli/cz/sb/2023/349")

/-- Act 353/2003 §§ 81, 84-85, both 2025 and 2026; official e-Sbírka.
§ 81 (1): "více než 0,5 % objemových alkoholu".
§ 85 (1): "za 1 hektolitr a každé celé hmotnostní procento"; "Základní sazba ... 32,00 Kč".
§ 85 (2): "Ke zlomkům procent (desetinným místům) extraktu původní mladiny se nepřihlíží."
Tax Code § 146 (1): "Daň se zaokrouhluje na celé koruny nahoru".
Ordinary commercial beer; nonempty subcategories remain unsupported. Evidence: owners/CZ/BEER_LAW.md. -/
def beerFacts (g : CanonGlobal) : List (Spend × Lean.Json) :=
  g.consumption.zipIdx.filterMap fun (s, i) =>
    if s.good == .beer then some (s, (arrField g.raw "consumption").getD i Lean.Json.null) else none

def beerComputable (j : Lean.Json) : Bool :=
  let abv := intField j "abvBp" (-1)
  strField j "sub" == "" && decide (0 <= abv) &&
    (decide (abv <= 50) || (decide (0 <= intField j "quantity" (-1)) && decide (0 <= intField j "platoBp" (-1))))

def beerCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2025 && g.year != 2026 then [] else
  (beerFacts g).filterMap fun (s, j) =>
    if !beerComputable j then none else
    some (charge .excise "Spotřební daň z piva" s.quantity id
      (fun _ => if s.abvBp <= 50 then 0 else
        divR .up (pos s.quantity * (pos (intField j "platoBp") / 100) * 32) 100000)
      (event := "beer") (bearer := .consumer)
      (statute := "zákon 353/2003 Sb. §§ 81, 84-85 (2025/2026): standard 32,00 Kč/hl per whole degree Plato, fractions disregarded; strength above 0.5%; daňový řád § 146 (1); https://www.e-sbirka.cz/eli/cz/sb/2003/353"))

def beerUnsupported (g : CanonGlobal) : List String :=
  if g.year != 2025 && g.year != 2026 then
    (if (beerFacts g).isEmpty then [] else ["beer duty: rule year not read"]) else
  (if (beerFacts g).any (fun (_, j) => !beerComputable j) then
     ["beer duty: missing alcohol strength, quantity or original-wort platoBp, or a stated subcategory outside the ordinary product; no duty computed for that line"] else [])
  ++ (if (beerFacts g).any (fun (s, j) => beerComputable j && decide (50 < s.abvBp)) then
     ["beer duty: ordinary commercial standard rate; small-independent-brewery rates, home production and other special exemptions are not modelled"] else [])

/-- Act 261/2007, Part 47 Article 74 §§ 2-7, both 2025/2026.
§ 6: "Základem daně je množství elektřiny v MWh"; "Sazba daně činí 28,30 Kč/MWh."
§ 7: multiply the base by the rate. Tax Code § 146 (1): "Daň se zaokrouhluje na celé koruny nahoru."
Ordinary retail consumption; special-generation/use classes are not inferred. Official evidence: owners/CZ/ENERGY_LAW.md. -/
def electricityFacts (g : CanonGlobal) : List (Spend × Lean.Json) :=
  g.consumption.zipIdx.filterMap fun (s, i) =>
    if s.good == .electricity then some (s, (arrField g.raw "consumption").getD i Lean.Json.null) else none

def electricityComputable (j : Lean.Json) : Bool :=
  strField j "sub" == "" && decide (0 <= intField j "quantity" (-1))

def electricityCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2025 && g.year != 2026 then [] else
  (electricityFacts g).filterMap fun (s, j) =>
    if !electricityComputable j then none else
    some (charge .excise "Daň z elektřiny" s.quantity id
      (fun _ => divR .up (pos s.quantity * 283) 10000000)
      (event := "electricity") (bearer := .consumer)
      (statute := "zákon 261/2007 Sb. část 47 článek 74 §§ 2-7 (2025/2026): ordinary electricity 28,30 Kč/MWh; daňový řád § 146 (1); https://www.e-sbirka.cz/eli/cz/sb/2007/261"))

def electricityUnsupported (g : CanonGlobal) : List String :=
  if g.year != 2025 && g.year != 2026 then [] else
  (if (electricityFacts g).any (fun (_, j) => !electricityComputable j) then
    ["electricity duty: missing/invalid quantity or stated subcategory outside ordinary retail supply; no duty computed for that line"] else []) ++
  (if (electricityFacts g).any (fun (_, j) => electricityComputable j) then
    ["electricity duty: ordinary domestic retail consumption; section 8 generation/use exemptions, onward supply and administrative return aggregation are not modelled"] else [])

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 DPH, 5121 spotřební daně", covers := [.vat, .excise],
     run := fun args g prev =>
       vatCharges g
       ++ excise.charges (g.consumption.filter (fun s => s.good != .cigarettes && s.good != .spirits))
       ++ spiritsCharges2025 g
       ++ cigaretteCharges g
       ++ beerCharges g ++ electricityCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["CZ 5111/5121: wording in force 2025-07-01 (zakonyprolidi.cz)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if !beverageYear g && g.consumption.any (fun s => s.good == .books || s.good == .newspapers) then ["books and press (§ 71i) not read: taken at 21 %"] else [])
  ++ publicationUnsupported g
  ++ (if g.consumption.any (fun s => s.good == .spirits) then ["spirits: ordinary commercial CN 2208 products; grower distillation (§ 70 (2)), special exemptions (§ 71), suspension and refunds are not modelled"] else [])
  ++ beerUnsupported g
  ++ beverageUnsupported g
  ++ electricityUnsupported g
  ++ (if g.consumption.any (fun s => s.good == .heatingOil) then ["heating oil at the § 48 (1) gas-oil rate (9 950 Kč / 1 000 l); the § 56 refund for oil used to produce heat (down to 660 Kč / 1 000 l, claimed by quarterly return) not applied"] else [])

#guard vat.embedded { good := .clothing, amount := 121 } == 21
#guard vat.embedded { good := .food, amount := 112 } == 12
#guard vat.net { turnover := 2000000, sales := [{ good := .other, net := 2000000 }] } == 0
#guard excise.duty { good := .petrol, amount := 40000, quantity := 1000000 } == 12840
#guard excise.duty { good := .diesel, amount := 40000, quantity := 1000000 } == 9950
-- 1 000 cigarettes at 5 000 Kč: 1 500 + 2 280 < 4 440 (the minimum binds); at 9 000 Kč: 2 700 + 2 280
#guard excise.duty { good := .cigarettes, amount := 5000, quantity := 1000000 } == 4440
#guard excise.duty { good := .cigarettes, amount := 9000, quantity := 1000000 } == 4980
#guard excise.duty { good := .spirits, amount := 30000, quantity := 100000, abvBp := 4000 } == 15640
#guard excise.duty { good := .heatingOil, amount := 30000, quantity := 1000000 } == 9950

end CzGlobal.Consumption
