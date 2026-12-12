import TaxKernel.Global2
import R5Common
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Georgia 2025: VAT (დღგ, 5111) and excise (აქციზი, 5121), Tax Code of Georgia (2010)

Source: Global law `georgia/national/acts/code/2010/3591`, as in force on 2025-07-01 (`law/gl_vat_excise_2025-07-01.txt`,
`law/gl_excise_alcohol_2025-07-01.txt`, `law/gl_vat_exempt_2025-07-01.txt`; official text matsne.gov.ge).
* art. 166 (last changed №7204-Iს, in force 2020-10-05): "დღგ-ის განაკვეთია 18 პროცენტი".
* art. 165(1) (in force 2023-04-18): registration when supplies in any continuous 12 calendar months exceed
  "100 000 ლარი".
* art. 170(1) & art. 171(1) exemptions without credit (verified in official Georgian consolidated Tax Code on
  matsne.gov.ge 1043717 of 28/10/2026, SHA256 bdefcf11..., and held 2025-12-21 consolidation; unchanged across 2025
  and 2026):
  - art. 170(1)(ა),(ბ): inpatient/outpatient medical services ("სტაციონარული/ამბულატორიული სამედიცინო მომსახურება/
    მკურნალობის მომსახურება ... სამედიცინო მომსახურების გაწევა") (`health`);
  - art. 170(1)(ე),(ვ): educational services ("საგანმანათლებლო დაწესებულების მიერ განათლების მომსახურების გაწევა")
    (`education`);
  - art. 171(1)(ღ) + art. 173(ბ),(ა.ბ): domestic supply of HS Group 30 pharmaceutical products / ministerial-list
    medicines ("ამ კოდექსის 173-ე მუხლის „ა“−„ო“ ქვეპუნქტებით გათვალისწინებული საქონლის მიწოდება"; "სეს ესნ-ის 30-ე
    ჯგუფით გათვალისწინებული საქონლის") (`medicines`);
  - art. 171(1)(ა) + art. 15(2)(თ): financial operations/services including insurance and reinsurance ("ფინანსური
    ოპერაციები/ფინანსური მომსახურება"; "დაზღვევა ან/და გადაზღვევა") (`financial`, `insurance`);
  - art. 171(1)(ვ): HS 4901, 4902, 4904 (`books`, `newspapers`); art. 171(1)(ლ): regulated urban/intra-district
    passenger transport (`transport`).
* art. 188(1) (last changed №134-Iმს-XIმპ, in force 2025-01-01): HS 2402 20 cigarettes 1.9 ლარი per 20 sticks;
  art. 188(1¹) ა): plus "საცალო სარეალიზაციო ფასის 30 პროცენტი" (30 % of the retail price).
  Petrol (2710 12) 500 and diesel 400 ლარი per tonne.
* art. 188¹(1) (last changed №1935-რს, 23.12.2017): beer 0.12 ლარი per litre per 1 % vol; other fermented drinks
  above 5 % vol 5 ლარი per litre; spirits (2208 with more than 1.2 % vol, except the codes of row 7) 22.5 ლარი per
  litre of pure alcohol. Grape wine (2204) is outside the article's definitions: no excise.
-/

namespace GeGlobal
open TaxKernel TaxKernel.Global R5Common

def vatStd : Int := 1800
def vatThreshold : Int := 100000

def dgg : Vat :=
  { name := "დამატებული ღირებულების გადასახადი (დღგ)", standard := vatStd, threshold := vatThreshold,
    classOf := fun g => match g with
      | .financial | .insurance | .health | .education | .medicines | .books | .newspapers | .transport => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem dgg_valid : TaxKernel.Global.Vat.wf dgg = true := by decide

def aqcizi : Excise :=
  { rates := [
      { good := .beer, name := "აქციზი", perUnitNum := 12, onPureAlcohol := true,
        statute := "Tax Code art. 188¹(1) row 1 (0.12 ლარი per litre per 1 % vol)" },
      { good := .spirits, name := "აქციზი", perUnitNum := 225, perUnitDen := 10, onPureAlcohol := true,
        statute := "Tax Code art. 188¹(1) row 5 (22.5 ლარი per litre of pure alcohol)" },
      { good := .cigarettes, name := "აქციზი", perUnitNum := 19, perUnitDen := 200, adValoremBp := 3000,
        statute := "Tax Code art. 188(1) HS 2402 20 (1.9 ლარი per 20) + art. 188(1¹) ა) (30 % of the retail price)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem aqcizi_valid : TaxKernel.Global.Excise.wf aqcizi = true := by decide

/-- art. 188(1): mass-based excise rules (`"massG"` in grams; the Code prints no fuel density):
petrol (HS 2710 12) 500 ლარი/t, diesel & gasoil/heating oil (HS 2710 19 43-48 / 2710 20) 400 ლარი/t,
smoking/other tobacco (HS 2403) 30 ლარი/kg (identical in 2025 and 2026). -/
def fuel : List ExciseRule :=
  [{ good := .petrol, name := "აქციზი", perKgNum := 500, perKgDen := 1000, statute := "Tax Code art. 188(1) (2710 12: 500 ლარი per tonne)" },
   { good := .diesel, name := "აქციზი", perKgNum := 400, perKgDen := 1000, statute := "Tax Code art. 188(1) (diesel: 400 ლარი per tonne)" },
   { good := .heatingOil, name := "აქციზი", perKgNum := 400, perKgDen := 1000, statute := "Tax Code art. 188(1) (HS 2710 19 43-48 / 2710 20 gasoil/heating oil: 400 ლარი per tonne)" },
   { good := .tobaccoOther, name := "აქციზი", perKgNum := 30, perKgDen := 1, statute := "Tax Code art. 188(1) (HS 2403 smoking/other tobacco: 30 ლარი per kg)" }]

/-- Strip spaces and dots from an HS code string. -/
def normHs (s : String) : String :=
  ((s.replace " " "").replace "." "").trimAscii.toString

/-- Tax Code art. 188¹(1) rows 5–7 (identical in 2025 and 2026):
* row 6: HS 2207 -> 7.5 ლარი per litre of pure alcohol;
* row 7: HS 2208 20 (grape brandy/cognac), 2208 60 (vodka), 2208 90 330 00, 2208 90 380 00, 2208 90 480 00,
  2208 90 710 00 -> 15 ლარი per litre of pure alcohol;
* row 5: other spirits (> 1.2 % vol) -> 22.5 ლარი per litre of pure alcohol. -/
def spiritsRateForHs (base : ExciseRate) (hsRaw : String) (evSuffix : String := "") : ExciseRate :=
  let hs := normHs hsRaw
  if hs.startsWith "2207" then
    { base with perUnitNum := 75, perUnitDen := 10, statute := "Tax Code art. 188¹(1) row 6 (HS 2207: 7.5 ლარი per litre of pure alcohol)" ++ evSuffix }
  else if hs.startsWith "220820" || hs.startsWith "220860" ||
      hs == "22089033000" || hs == "22089038000" || hs == "22089048000" || hs == "22089071000" then
    { base with perUnitNum := 15, perUnitDen := 1, statute := "Tax Code art. 188¹(1) row 7 (HS 2208 20 / 2208 60 / 2208 90 33-71: 15 ლარი per litre of pure alcohol)" ++ evSuffix }
  else base

/-- Tax Code art. 188¹(1) notes (ა) & (დ.ა): beer excise applies only above 0.5 % vol (`abvBp > 50`);
spirits excise applies only above 1.2 % vol (`abvBp > 120`); identical in 2025 and 2026. -/
def aqciziCharges (e : Excise) (xs : List Spend) : List Charge :=
  e.charges (xs.filter fun s =>
    if s.good == .beer then s.abvBp > 50
    else if s.good == .spirits then s.abvBp > 120
    else true)

/-- HS-aware excise charges for beer, spirits (rows 5–7 of art. 188¹(1)), and cigarettes (both 2025 and 2026). -/
def aqciziChargesFor (e : Excise) (g : CanonGlobal) (evSuffix : String := "") : List Charge :=
  let rawCs := (TaxKernel.K.«consumption».arr g.raw).toList
  g.consumption.zipIdx.filterMap fun (s, i) =>
    if s.good == .beer && !(s.abvBp > 50) then none
    else if s.good == .spirits && !(s.abvBp > 120) then none
    else match e.rateFor s.good with
      | none => none
      | some r0 =>
        let r := if s.good == .spirits then
            spiritsRateForHs r0 (TaxKernel.K.«hs».str (rawCs.getD i Lean.Json.null)) evSuffix
          else r0
        some (charge .excise r.name s.quantity id (fun _ => r.duty s) (event := s.good.name) (bearer := .consumer)
          (statute := r.statute))

/-- True when a `wine` line represents an other fermented beverage (HS 2206 or sub cider/perry/mead/fermented)
rather than natural grape wine (HS 2204, art. 188¹(2)). -/
def isOtherFermentedJson (j : Lean.Json) : Bool :=
  let hs := normHs (TaxKernel.K.«hs».str j)
  let sub := TaxKernel.K.«sub».str j
  hs.startsWith "2206" || sub == "cider" || sub == "perry" || sub == "mead" || sub == "fermented"

/-- True when a `tobaccoOther` line is cigars (HS 2402 10 000 01 / sub cigars) or cigarillos (HS 2402 10 000 02 / sub cigarillos). -/
def isCigarJson (j : Lean.Json) : Bool :=
  normHs (TaxKernel.K.«hs».str j) == "24021000001" || TaxKernel.K.«sub».str j == "cigars"

def isCigarilloJson (j : Lean.Json) : Bool :=
  normHs (TaxKernel.K.«hs».str j) == "24021000002" || TaxKernel.K.«sub».str j == "cigarillos"

/-- Tax Code art. 188¹(2) & art. 188¹(1) rows 4–5, notes (გ) & (დ.ბ) (unchanged in 2025 and 2026):
natural grape wine up to 18 % vol (`abvBp ≤ 1800`) has 0 excise; fortified/intermediate beverages
> 18 % to ≤ 22 % vol are 5 ლარი per litre; > 22 % vol are 22.5 ლარი per litre of pure alcohol. -/
def fortifiedWineCharges (evSuffix : String := "") (xs : List Spend) : List Charge :=
  (xs.filter fun s => s.good == .wine && s.abvBp > 1800 && s.quantity > 0).map fun s =>
    if s.abvBp ≤ 2200 then
      charge .excise "აქციზი" s.quantity id (fun q => divR .down (q * 5) 1000) (event := "wine") (bearer := .consumer)
        (statute := "Tax Code art. 188¹(1) row 4, note (გ), art. 188¹(2) (intermediate/fortified wine > 18 % to ≤ 22 % vol: 5 ლარი per litre)" ++ evSuffix)
    else
      let pureMl := divR .down (s.quantity * s.abvBp) BP
      charge .excise "აქციზი" s.quantity id (fun _ => divR .down (pureMl * 225) 10000) (event := "wine") (bearer := .consumer)
        (statute := "Tax Code art. 188¹(1) row 5, note (დ.ბ) (HS 2205/2206 > 22 % vol: 22.5 ლარი per litre of pure alcohol)" ++ evSuffix)

/-- Tax Code art. 188¹(1) rows 2–5, notes (ბ)–(დ.ბ) & art. 188¹(2) (identical in 2025 and 2026):
handles both natural grape wine (0 ≤ 18 %, 5 GEL/l 18–22 %, 22.5/l pure > 22 %) and other fermented beverages
(HS 2206 / cider / perry / mead: 0.6 GEL/l > 1.2 % to ≤ 5 %, 5 GEL/l > 5 % to ≤ 22 %, 22.5/l pure > 22 %). -/
def wineAndFermentedCharges (evSuffix : String := "") (g : CanonGlobal) : List Charge :=
  let rawCs := (TaxKernel.K.«consumption».arr g.raw).toList
  g.consumption.zipIdx.filterMap fun (s, i) =>
    if s.good != .wine || s.quantity ≤ 0 then none
    else if isOtherFermentedJson (rawCs.getD i Lean.Json.null) then
      if s.abvBp ≤ 120 then none
      else if s.abvBp ≤ 500 then
        some (charge .excise "აქციზი" s.quantity id (fun q => divR .down (q * 6) 10000) (event := "wine") (bearer := .consumer)
          (statute := "Tax Code art. 188¹(1) row 3, note (ბ) (other fermented beverage > 1.2 % to ≤ 5 % vol: 0.6 ლარი per litre)" ++ evSuffix))
      else if s.abvBp ≤ 2200 then
        some (charge .excise "აქციზი" s.quantity id (fun q => divR .down (q * 5) 1000) (event := "wine") (bearer := .consumer)
          (statute := "Tax Code art. 188¹(1) rows 2/4, notes (ბ)-(გ) (other fermented/intermediate beverage > 5 % to ≤ 22 % vol: 5 ლარი per litre)" ++ evSuffix))
      else
        let pureMl := divR .down (s.quantity * s.abvBp) BP
        some (charge .excise "აქციზი" s.quantity id (fun _ => divR .down (pureMl * 225) 10000) (event := "wine") (bearer := .consumer)
          (statute := "Tax Code art. 188¹(1) row 5, note (დ.ბ) (HS 2205/2206 > 22 % vol: 22.5 ლარი per litre of pure alcohol)" ++ evSuffix))
    else if s.abvBp ≤ 1800 then none
    else if s.abvBp ≤ 2200 then
      some (charge .excise "აქციზი" s.quantity id (fun q => divR .down (q * 5) 1000) (event := "wine") (bearer := .consumer)
        (statute := "Tax Code art. 188¹(1) row 4, note (გ), art. 188¹(2) (intermediate/fortified wine > 18 % to ≤ 22 % vol: 5 ლარი per litre)" ++ evSuffix))
    else
      let pureMl := divR .down (s.quantity * s.abvBp) BP
      some (charge .excise "აქციზი" s.quantity id (fun _ => divR .down (pureMl * 225) 10000) (event := "wine") (bearer := .consumer)
        (statute := "Tax Code art. 188¹(1) row 5, note (დ.ბ) (HS 2205/2206 > 22 % vol: 22.5 ლარი per litre of pure alcohol)" ++ evSuffix))

/-- Tax Code art. 188(1) row 3 & art. 188(1¹)(გ) (identical in 2025 and 2026):
cigars (HS 2402 10 000 01 / sub cigars: 2.1 ლარი per stick) and cigarillos (HS 2402 10 000 02 / sub cigarillos:
2.4 ლარი per 20 sticks + 30 % of retail price), with `quantity` in thousandths of sticks. -/
def cigarCharges (evSuffix : String := "") (g : CanonGlobal) : List Charge :=
  let rawCs := (TaxKernel.K.«consumption».arr g.raw).toList
  g.consumption.zipIdx.filterMap fun (s, i) =>
    if s.good != .tobaccoOther then none else
    let j := rawCs.getD i Lean.Json.null
    if isCigarJson j && s.quantity > 0 then
      let r : ExciseRate := { good := .tobaccoOther, name := "აქციზი", perUnitNum := 21, perUnitDen := 10, statute := "Tax Code art. 188(1) row 3 (HS 2402 10 000 01 cigars: 2.1 ლარი per stick)" ++ evSuffix }
      some (charge .excise r.name s.quantity id (fun _ => r.duty s) (event := "tobaccoOther") (bearer := .consumer) (statute := r.statute))
    else if isCigarilloJson j && (s.quantity > 0 || s.amount > 0) then
      let r : ExciseRate := { good := .tobaccoOther, name := "აქციზი", perUnitNum := 24, perUnitDen := 200, adValoremBp := 3000, statute := "Tax Code art. 188(1) row 3 (HS 2402 10 000 02 cigarillos: 2.4 ლარი per 20) + art. 188(1¹)(გ) (30 % of retail price)" ++ evSuffix }
      some (charge .excise r.name s.quantity id (fun _ => r.duty s) (event := "tobaccoOther") (bearer := .consumer) (statute := r.statute))
    else none

/-- Mass-based fuel & smoking-tobacco excise charges, skipping cigar/cigarillo lines handled by `cigarCharges`. -/
def massExciseCharges (rs : List ExciseRule) (g : CanonGlobal) : List Charge :=
  let rawCs := (TaxKernel.K.«consumption».arr g.raw).toList
  let filt := (consumptionX g).zipIdx.filter fun ((s, _), i) =>
    let j := rawCs.getD i Lean.Json.null
    !(s.good == .tobaccoOther && (isCigarJson j || isCigarilloJson j))
  filt.flatMap fun ((s, x), _) =>
    match rs.find? (·.good == s.good) with
    | none => []
    | some r =>
      let d := r.dutyOn s x
      if d == 0 then [] else
        [charge .excise r.name (max s.quantity x.massG) id (fun _ => d) (event := s.good.name) (bearer := .consumer) (statute := r.statute)]

/-- Tax Code art. 165(7): VAT-exempt domestic supplies are excluded from the GEL 100,000 VAT registration
threshold, except financial/insurance operations when they are the taxable person's main activity (art. 165(7)(ა))
and exports (art. 165(7)(ბ)). -/
def dggExemptThresholdExcl (g : CanonGlobal) : Int :=
  let co := g.company
  let totSales := isum (co.sales.map (fun s => pos s.net))
  let finSales := isum ((co.sales.filter fun s => !s.exported && (s.good == .financial || s.good == .insurance)).map (fun s => pos s.net))
  let sec := TaxKernel.K.«sector».str (g.raw.getObjValD TaxKernel.K.«company».name)
  let finIsMain := sec == "bank" || sec == "insurer" || co.flags.contains "bank" || (totSales > 0 && finSales * 2 > totSales)
  isum ((co.sales.filter fun s =>
    !s.exported && dgg.classOf s.good == .exempt &&
    !(finIsMain && (s.good == .financial || s.good == .insurance))).map (fun s => pos s.net))

/-- Tax Code art. 165(1) (100,000 GEL threshold), art. 165(6) (voluntary registration: `consumptionTaxRegistered`),
art. 165(7) (statutory threshold turnover excluding exempt supplies: `consumptionTaxThresholdTurnover` or derived
from `company.sales`). -/
def dggBusinessCharge (g : CanonGlobal) (st : String) : Charge :=
  let coJ := g.raw.getObjValD TaxKernel.K.«company».name
  if TaxKernel.K.«consumptionTaxRegistered».bool coJ false then
    { dgg with threshold := -1 }.businessCharge g.company (st ++ "; art. 165(6) voluntary VAT registration")
  else
    let thrTurn := TaxKernel.K.«consumptionTaxThresholdTurnover».int coJ 0
    if thrTurn > 0 then
      dgg.businessCharge { g.company with turnover := thrTurn } (st ++ "; art. 165(1), (7) statutory VAT threshold turnover")
    else
      let excl := dggExemptThresholdExcl g
      if excl > 0 && g.company.turnover > 0 then
        dgg.businessCharge { g.company with turnover := pos (g.company.turnover - excl) }
          (st ++ "; art. 165(7) VAT-exempt domestic supplies excluded from GEL 100,000 threshold")
      else
        dgg.businessCharge g.company st

def consumption : Family :=
  { name := "5111 დღგ, 5121 აქციზი", covers := [.vat, .excise],
    run := fun _ g _ =>
      (if g.consumption.isEmpty then [] else
        [dgg.basketCharge g.consumption "Tax Code art. 166 (18 %), art. 15(2)(თ), art. 170(1)(ა),(ბ),(ე),(ვ), art. 171(1)(ა),(ვ),(ლ),(ღ), art. 173(ბ)"])
      ++ (if g.entity == .company && !g.company.sales.isEmpty then
            [dggBusinessCharge g "Tax Code art. 165(1) (100 000 ლარი), art. 166, art. 177 (proportional credit)"] else [])
      ++ aqciziChargesFor aqcizi g
      ++ wineAndFermentedCharges "" g
      ++ cigarCharges "" g
      ++ massExciseCharges fuel g }

def consumptionUnsupported (g : CanonGlobal) : List String :=
  let rawCs := (TaxKernel.K.«consumption».arr g.raw).toList
  let isSmokingTob (s : Spend) (i : Nat) : Bool :=
    let j := rawCs.getD i Lean.Json.null
    s.good == .tobaccoOther && !isCigarJson j && !isCigarilloJson j
  (if (consumptionX g).zipIdx.any (fun ((s, x), i) => (s.good == .petrol || s.good == .diesel || s.good == .heatingOil || isSmokingTob s i) && x.massG < 0) then
    ["excise on petrol (500/t), diesel/heatingOil (400/t) and tobaccoOther (30/kg, art. 188(1)): give the line's massG; without it the duty is 0"] else [])
  ++ (if g.consumption.zipIdx.any (fun (s, i) => isSmokingTob s i) then
    ["excise on tobaccoOther (art. 188(1) row 3): HS 2403 smoking/other tobacco rate (30 ლარი/kg) applied; supply hs/sub for cigars (24021000001: 2.1/stick) or cigarillos (24021000002: 2.4/20 + 30 %); heated tobacco and e-liquids not separately computed"] else [])
  ++ (if g.consumption.any (fun s => s.good == .health || s.good == .education || s.good == .medicines) then
    ["VAT exemptions (art. 170(1)(ა),(ბ),(ე),(ვ), art. 171(1)(ღ) + art. 173(ბ)): licensed medical/educational providers and HS Group 30 / ministerial-list medicines assumed"] else [])
  ++ (let rawCs := (TaxKernel.K.«consumption».arr g.raw).toList
      if g.consumption.zipIdx.any (fun (s, i) => s.good == .spirits && normHs (TaxKernel.K.«hs».str (rawCs.getD i Lean.Json.null)) == "") then
        ["spirits without hs code taken at row-5 rate (22.5 ლარი per litre of pure alcohol); supply hs for row-7 (2208 20/60: 15) or row-6 (2207: 7.5)"]
      else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dgg.embedded { good := .food, amount := 11800 } == 1800
#guard dgg.embedded { good := .financial, amount := 11800 } == 0
#guard dgg.embedded { good := .insurance, amount := 11800 } == 0
#guard dgg.embedded { good := .health, amount := 11800 } == 0
#guard dgg.embedded { good := .education, amount := 11800 } == 0
#guard dgg.embedded { good := .medicines, amount := 11800 } == 0
#guard dgg.net { turnover := 100000, sales := [{ good := .other, net := 100000 }] } == 0
-- beer: 10 litres at 5 % = 0.5 l of pure alcohol × 12 = 6 ლარი
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard aqcizi.duty { good := .beer, amount := 30, quantity := 10000, abvBp := 500 } == 6
-- spirits: 2 litres at 40 % = 0.8 l pure × 22.5 = 18
#guard aqcizi.duty { good := .spirits, amount := 60, quantity := 2000, abvBp := 4000 } == 18
-- 200 cigarettes costing 80 ლარი: 10 × 1.9 + 30 % × 80 = 43
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard aqcizi.duty { good := .cigarettes, amount := 80, quantity := 200000 } == 43

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fuel.getD 1 default).dutyOn { good := .diesel, amount := 3000, quantity := 1190000 } { massG := 1000000 } == 400
#guard (fuel.getD 2 default).dutyOn { good := .heatingOil, amount := 3000, quantity := 1190000 } { massG := 1000000 } == 400
#guard (fuel.getD 3 default).dutyOn { good := .tobaccoOther, amount := 200, quantity := 0 } { massG := 1000 } == 30
#guard (aqciziCharges aqcizi [{ good := .beer, amount := 30, quantity := 10000, abvBp := 50 }]).isEmpty
#guard (aqciziCharges aqcizi [{ good := .spirits, amount := 60, quantity := 2000, abvBp := 120 }]).isEmpty
#guard (fortifiedWineCharges "" [{ good := .wine, amount := 40, quantity := 2000, abvBp := 1800 }]).isEmpty
#guard (fortifiedWineCharges "" [{ good := .wine, amount := 40, quantity := 2000, abvBp := 2000 }]).map (·.due) == [10]
#guard (fortifiedWineCharges "" [{ good := .wine, amount := 40, quantity := 2000, abvBp := 2500 }]).map (·.due) == [11]
#guard (spiritsRateForHs { good := .spirits, perUnitNum := 225, perUnitDen := 10, onPureAlcohol := true } "220860").duty { good := .spirits, amount := 60, quantity := 2000, abvBp := 4000 } == 12
#guard (spiritsRateForHs { good := .spirits, perUnitNum := 225, perUnitDen := 10, onPureAlcohol := true } "2208.20").duty { good := .spirits, amount := 60, quantity := 2000, abvBp := 4000 } == 12
#guard (spiritsRateForHs { good := .spirits, perUnitNum := 225, perUnitDen := 10, onPureAlcohol := true } "220710").duty { good := .spirits, amount := 60, quantity := 1000, abvBp := 8000 } == 6

end GeGlobal
