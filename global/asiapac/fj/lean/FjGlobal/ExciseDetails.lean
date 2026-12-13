import FjGlobal.Sub
import FjGlobal.Consumption
import TaxKernel.Global2

/-!
Fiji domestic excise product detail, both dated years. Official EXS23 and
Schedule1/2, Acts9/2024,13/2025,18/2026; original English, URLs, hashes,
commencements and conditions are in owners/FJ/EXCISE_REVIEW.md.
A product class not established by the input is unpriced. Imports require
CustomsTariffAct rules. Existing ordinary domestic-product assumptions remain.
-/
namespace FjGlobal.ExciseDetails
open TaxKernel TaxKernel.Global

structure Detail where
  price : Option (Int × String) := none
  why : String := ""

def unknown (why : String) : Detail := { why := why }
def priced (s : Spend) (cents divisor : Int) (item : String) : Detail :=
  { price := some (divR .down (s.quantity * cents) divisor,
      "ExciseAct1986 s23(1), Schedule2Part1 item " ++ item) }

def liqueurInForce (g : CanonGlobal) (x : SpendX) : Bool :=
  g.year == 2026 && match parseIsoDate x.date.text with
    | some (y, day) => y == 2026 && day >= startDay 2026 "2026-06-26"
    | none => false

/-- Schedule1wine definition: strength exceeding0.5%vol. Schedule2Part1
notes require specified-strength measurement and, for cigarettes, special
weight treatment above1135g per1000. Existing origin subtypes certify the
nominal-weight class when mass is absent; explicit total cigarette mass applies
the mandatory equivalent-count basis when above the statutory boundary. -/
def detail (g : CanonGlobal) (s : Spend) (x : SpendX) : Detail :=
  if s.amount == 0 && s.quantity == 0 then {} else
  if !([Good.beer, .wine, .spirits, .cigarettes, .tobaccoOther, .food, .nonAlcoholic].contains s.good) then {} else
  if x.imported then unknown "import excise regime not computed" else
  if s.amount < 0 || s.quantity < 0 then unknown "product adjustment not computed" else
  if s.good == .food || s.good == .nonAlcoholic || s.good == .tobaccoOther then
    unknown "generic product class, recipe, origin or statutory unit not computed" else
  if s.quantity == 0 then unknown "physical quantity not supplied" else
  if s.good == .cigarettes then
    if FjGlobal.FjSub.ofText x.sub != FjGlobal.FjSub.«fijiTobaccoOnly» && FjGlobal.FjSub.ofText x.sub != FjGlobal.FjSub.«foreignTobaccoOnly» then
      unknown "cigarette tobacco-origin class not computed" else
    -- Part1items1.02/1.01: "$2.55"/"$3.82 on every10cigarettes"; bothyears.
    let cents := if FjGlobal.FjSub.ofText x.sub == FjGlobal.FjSub.«fijiTobaccoOnly» then 255 else 382
    let item := if FjGlobal.FjSub.ofText x.sub == FjGlobal.FjSub.«fijiTobaccoOnly» then "1.02 ($2.55 on every10cigarettes)"
      else "1.01 ($3.82 on every10cigarettes)"
    -- Part1NOTES: above1135gper1000, "as if1135grams ... contain1000cigarettes".
    if x.massG >= 0 && x.massG * 1000000 > s.quantity * 1135 then
      { price := some (divR .down (x.massG * cents) 1135,
          "ExciseAct1986 s23(1), Schedule2Part1 NOTES, item " ++ item) }
    else priced s cents 1000000 item else
  if s.good == .spirits && FjGlobal.FjSub.ofText x.sub == FjGlobal.FjSub.«denatured» then
    -- Item4.02: denaturedspirits ofanystrength, $0.22/litre; bothyears.
    priced s 22 100000 "4.02 ($0.22/litre)" else
  if s.abvBp <= 0 || s.abvBp > 10000 then unknown "alcohol-strength fact not computed" else
  if s.good == .beer then
    if FjGlobal.FjSub.ofText x.sub != FjGlobal.FjSub.unstated && !([FjGlobal.FjSub.«standardMalt», FjGlobal.FjSub.«ale», FjGlobal.FjSub.«stout», FjGlobal.FjSub.«porter»].contains (FjGlobal.FjSub.ofText x.sub)) then unknown "fermented-product subtype not computed" else
    -- Items3.01/3.02:3.00%orless $1.90/L;3.01%ormore $2.21/L.
    if s.abvBp <= 300 then priced s 190 100000 "3.01 ($1.90/litre)"
    else priced s 221 100000 "3.02 ($2.21/litre)" else
  if s.good == .wine then
    -- Schedule1item6: "alcoholic strength by volume exceeding0.5%vol".
    -- Items5.01/5.02: "Sparkling wine" $3.35/L; "Still wine" $2.93/L.
    if s.abvBp <= 50 then unknown "product below wine-strength definition not computed" else
    if FjGlobal.FjSub.ofText x.sub == FjGlobal.FjSub.«sparkling» then priced s 335 100000 "5.01 ($3.35/litre)"
    else if FjGlobal.FjSub.ofText x.sub == FjGlobal.FjSub.«still» then priced s 293 100000 "5.02 ($2.93/litre)"
    else unknown "sparkling/still wine class not computed" else
  if s.good == .spirits then
    if FjGlobal.FjSub.ofText x.sub == FjGlobal.FjSub.«neutralSpirits» || FjGlobal.FjSub.ofText x.sub == FjGlobal.FjSub.«ethylAlcohol» then
      if s.abvBp < 8000 then unknown "neutral-spirit strength class not computed" else
      -- Item4.01: notless80GayLussac, $145.72/litreofalcohol.
      priced s (14572 * s.abvBp) 1000000000 "4.01 ($145.72/litreofalcohol)" else
    if FjGlobal.FjSub.ofText x.sub == FjGlobal.FjSub.«readyToDrink» then
      if s.abvBp <= 1149 then priced s 135 100000 "4.05 ($1.35/litre)"
      else unknown "ready-to-drink strength class not computed" else
    if FjGlobal.FjSub.ofText x.sub == FjGlobal.FjSub.«liqueur» && !(liqueurInForce g x) then
      unknown "pre-commencement or missing-date liqueur class not computed" else
    if FjGlobal.FjSub.ofText x.sub == FjGlobal.FjSub.«standardWhisky» || FjGlobal.FjSub.ofText x.sub == FjGlobal.FjSub.«otherSpirits» || FjGlobal.FjSub.ofText x.sub == FjGlobal.FjSub.«liqueur» then
      if s.abvBp <= 1149 then unknown "ordinary-spirit/liqueur class below tariff range not computed" else
      -- Items4.03/4.04 (liqueur4.06/4.07 from26June2026):
      -- exceeding11.49to57.12 $41.61/L;above57.12 $72.86/Lofalcohol.
      if s.abvBp <= 5712 then priced s 4161 100000 (if FjGlobal.FjSub.ofText x.sub == FjGlobal.FjSub.«liqueur» then "4.06 ($41.61/litre)" else "4.03 ($41.61/litre)")
      else priced s (7286 * s.abvBp) 1000000000 (if FjGlobal.FjSub.ofText x.sub == FjGlobal.FjSub.«liqueur» then "4.07 ($72.86/litreofalcohol)" else "4.04 ($72.86/litreofalcohol)")
    else unknown "neutral/denatured/ordinary/mixture spirit class not computed"
  else {}

def charges (g : CanonGlobal) : List Charge :=
  (consumptionX g).zipIdx.filterMap fun ((s, x), i) =>
    match (detail g s x).price with
    | none => none
    | some (d, st) => some (charge .excise "Excise duty" s.amount id (fun _ => d)
        (event := s!"line {i + 1} ({s.good.name})") (bearer := .consumer) (statute := st))

def scope (g : CanonGlobal) : List String :=
  (consumptionX g).filterMap fun (s, x) =>
    let why := (detail g s x).why
    if why == "" then none else some ("5121 excise detail: " ++ s.good.name ++ ": " ++ why)

def wrapFamily (f : Family) : Family :=
  if !f.covers.contains .excise then f else { f with run := fun _ g _ => charges g }

def wrap (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map wrapFamily,
    unsupported := fun args g =>
      ((m.unsupported args g).filter fun s =>
        !(s.startsWith "5121 excise" || s.startsWith "5121 ExciseAct")) ++ scope g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
/- Pins (O4B, 13 Dec 2026), law/excise_SCH2.PT1_20261126.txt (sha256 2093b371334948af), Excise Act 1986 Schedule 2
   Part 1 and NOTES, consolidation 21 Oct 2026, in force 2026; quantity in ml (cigarettes: thousandths of a cigarette), duty in dollars, down. -/
-- provenance: statute (Excise Act 1986 Schedule 2 Part 1 1.02 $2.55 on every 10 cigarettes: quantity in thousandths of a cigarette, 1,234.567 cigarettes / 10 x 2.55 = 314.8 -> 314)
#guard (detail (default : CanonGlobal) { good := .cigarettes, amount := 1, quantity := 1234567, abvBp := 0 } { sub := "fijiTobaccoOnly" }).price.map (·.1) == some 314
-- provenance: statute (Excise Act 1986 Schedule 2 Part 1 1.01 $3.82 on every 10 cigarettes: 1,234.567 cigarettes / 10 x 3.82 = 471.6 -> 471)
#guard (detail (default : CanonGlobal) { good := .cigarettes, amount := 1, quantity := 1234567, abvBp := 0 } { sub := "foreignTobaccoOnly" }).price.map (·.1) == some 471
-- provenance: statute (Excise Act 1986 Schedule 2 Part 1 NOTES as if 1,135 grams by weight of such cigarettes contain 1,000 cigarettes: quantity 1 cigarette of 2,000 g counts as 2,000/1,135 x 1,000 = 1,762.1 cigarettes / 10 x 3.82 = 673.1 -> 673)
#guard (detail (default : CanonGlobal) { good := .cigarettes, amount := 1, quantity := 1000, abvBp := 0 } { sub := "foreignTobaccoOnly", massG := 2000 }).price.map (·.1) == some 673
-- provenance: statute (Excise Act 1986 Schedule 2 Part 1 NOTES and 1.02: 2,000 g x 255 / 1,135 = 449.3 -> 449)
#guard (detail (default : CanonGlobal) { good := .cigarettes, amount := 1, quantity := 1000, abvBp := 0 } { sub := "fijiTobaccoOnly", massG := 2000 }).price.map (·.1) == some 449
-- provenance: statute (Excise Act 1986 Schedule 2 Part 1 4.02 denatured spirits of any strength $0.22 per litre: 1,234.567 x 0.22 = 271.6 -> 271)
#guard (detail (default : CanonGlobal) { good := .spirits, amount := 1, quantity := 1234567, abvBp := 4000 } { sub := "denatured" }).price.map (·.1) == some 271
-- provenance: statute (Excise Act 1986 Schedule 2 Part 1 3.01 $1.90 per litre, 3.00% or less: 2,345.68 -> 2,345)
#guard (detail (default : CanonGlobal) { good := .beer, amount := 1, quantity := 1234567, abvBp := 300 } { sub := "" }).price.map (·.1) == some 2345
-- provenance: statute (Excise Act 1986 Schedule 2 Part 1 3.02 $2.21 per litre, 3.01% or more: 2,728.39 -> 2,728)
#guard (detail (default : CanonGlobal) { good := .beer, amount := 1, quantity := 1234567, abvBp := 301 } { sub := "" }).price.map (·.1) == some 2728
-- provenance: statute (Excise Act 1986 Schedule 2 Part 1 Schedule 1 wine: exceeding 0.5%vol: 0.50 % is not wine)
#guard (detail (default : CanonGlobal) { good := .wine, amount := 1, quantity := 1234567, abvBp := 50 } { sub := "still" }).price.map (·.1) == none
-- provenance: statute (Excise Act 1986 Schedule 2 Part 1 5.02 still wine $2.93 per litre at 0.51 %: 3,617.28 -> 3,617)
#guard (detail (default : CanonGlobal) { good := .wine, amount := 1, quantity := 1234567, abvBp := 51 } { sub := "still" }).price.map (·.1) == some 3617
-- provenance: statute (Excise Act 1986 Schedule 2 Part 1 5.01 sparkling wine $3.35 per litre: 1,234.567 x 3.35 = 4,135.8 -> 4,135)
#guard (detail (default : CanonGlobal) { good := .wine, amount := 1, quantity := 1234567, abvBp := 1200 } { sub := "sparkling" }).price.map (·.1) == some 4135
-- provenance: statute (Excise Act 1986 Schedule 2 Part 1 4.01 not less than 80 Gay Lussac: 79.99 is outside 4.01)
#guard (detail (default : CanonGlobal) { good := .spirits, amount := 1, quantity := 1234567, abvBp := 7999 } { sub := "neutralSpirits" }).price.map (·.1) == none
-- provenance: statute (Excise Act 1986 Schedule 2 Part 1 4.01 $145.72 per litre of alcohol: 1,234.567 x 0.80 x 145.72 = 143,920.6 -> 143,920)
#guard (detail (default : CanonGlobal) { good := .spirits, amount := 1, quantity := 1234567, abvBp := 8000 } { sub := "neutralSpirits" }).price.map (·.1) == some 143920
-- provenance: statute (Excise Act 1986 Schedule 2 Part 1 4.05 $1.35 per litre, 11.49% vol or less: 1,666.66 -> 1,666)
#guard (detail (default : CanonGlobal) { good := .spirits, amount := 1, quantity := 1234567, abvBp := 1149 } { sub := "readyToDrink" }).price.map (·.1) == some 1666
-- provenance: statute (Excise Act 1986 Schedule 2 Part 1 4.05 covers 11.49% vol or less only)
#guard (detail (default : CanonGlobal) { good := .spirits, amount := 1, quantity := 1234567, abvBp := 1150 } { sub := "readyToDrink" }).price.map (·.1) == none
-- provenance: statute (Excise Act 1986 Schedule 2 Part 1 4.03 starts exceeding 11.49 Gay Lussac)
#guard (detail (default : CanonGlobal) { good := .spirits, amount := 1, quantity := 1234567, abvBp := 1149 } { sub := "standardWhisky" }).price.map (·.1) == none
-- provenance: statute (Excise Act 1986 Schedule 2 Part 1 4.03 $41.61 per litre: 51,370.33 -> 51,370)
#guard (detail (default : CanonGlobal) { good := .spirits, amount := 1, quantity := 1234567, abvBp := 1150 } { sub := "standardWhisky" }).price.map (·.1) == some 51370
-- provenance: statute (Excise Act 1986 Schedule 2 Part 1 4.03 not exceeding 57.12: 51,370)
#guard (detail (default : CanonGlobal) { good := .spirits, amount := 1, quantity := 1234567, abvBp := 5712 } { sub := "standardWhisky" }).price.map (·.1) == some 51370
-- provenance: statute (Excise Act 1986 Schedule 2 Part 1 4.04 $72.86 per litre of alcohol: 1,234.567 x 0.5713 x 72.86 = 51,388.7 -> 51,388)
#guard (detail (default : CanonGlobal) { good := .spirits, amount := 1, quantity := 1234567, abvBp := 5713 } { sub := "standardWhisky" }).price.map (·.1) == some 51388

end FjGlobal.ExciseDetails
