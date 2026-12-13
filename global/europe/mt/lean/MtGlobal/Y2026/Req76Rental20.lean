import MtTax.Model
import TaxKernel.Global.Master
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Malta 2026: Immovable Property Rental Income — Flat 20% Further Deduction (S.L. 123.26 r. 3)

Worker: 4 Neon (job mfx76). Tax year: 2026 (Year of Assessment 2027). Sub-national level: National (Malta).

## Official Statutory Sources (2026 Law)
1. **Deduction of Expenses in respect of Immovable Property Rules (S.L. 123.26)**, L.N. 100 of 1993,
   in force 1 January 1994, unamended in 2026:
   - English official PDF: `https://legislation.mt/eli/sl/123.26/eng/pdf`
     (fetched 2026-12-04T14:45Z; text sha256 `4e351bfe1549f8fcdfd40eee94e0512c86a052c5108cee8b9ef9574ffb23fd10`;
      held copy `global/gitlaw/git/malta-law.git` `HEAD:sl/123.26/{title,1,2,3}.md`)
   - Rule 3 (English):
     > "The deductions allowable annually under article 14(1) of the Act, in respect of income chargeable to tax
     > under article 4(1)(f) of the Act, where such income is income arising from immovable property, shall be
     > the total of -
     > (a) the amount of interest allowable under article 14(1)(a) of the Act;
     > (b) any rent, ground rent or similar burden payable;
     > (c) where applicable, the licence fee payable for the purpose of the Malta Travel and Tourism Services Act; and
     > (d) a further amount equivalent to twenty per cent of the income remaining after deducting from the total of
     > the income in question the expenditure referred to in paragraphs (b) and (c), so however that no such
     > deduction shall be allowed in respect of income arising from any emphyteutical concession."
   - Maltese official PDF: `https://legislation.mt/eli/sl/123.26/mlt/pdf`
     (fetched 2026-12-04T14:45Z; text sha256 `260bc3c2ba2996029f2d98f701053949edbca91cbba8c9e5ded0d61d75a1fee0`)
   - Rule 3 (Maltese):
     > "It-tnaqqis li jista' jingħata kull sena taħt l-artikolu 14(1) tal-Att, dwar income taxxabbli taħt
     > l-artikolu 4(1)(f) tal-Att, fejn dak l-income jkun income li jinqala' minn proprjetà immobbli, għandu
     > jkun it-total ta' - ... (d) ammont ieħor li jkun daqs għoxrin fil-mija tal-income nett li jibqa' wara
     > li jitnaqqsu mit-total ta' dak l-income l-ispejjeż imsemmija fil-paragrafi (b) u (ċ), hekk iżda li ebda
     > tnaqqis bħal dan ma jingħata dwar income li jinqala' minn xi għoti enfitewtiku."

2. **Income Tax Act (Cap. 123)**, consolidated through Act III of 2026 (income year 2026 / YA 2027):
   - Official PDF: `https://legislation.mt/eli/cap/123/eng/pdf`
     (held copy `global/gitlaw/git/malta-law.git` `HEAD:cap/123/{4,14,31D,56}.md`)
   - Art. 4(1)(e): "rents, royalties, premiums and any other profits arising from property;"
   - Art. 4(1)(f): "Repealed by Act XX of 1996;"
   - Art. 14(1): general deductions wholly and exclusively incurred in the production of the income, including
     `(a)` interest on borrowed capital and `(b)` rent payable; `(g)` loss carry-forward applies only to trade,
     business, profession or vocation (passive rental net income is floored at 0).
   - Art. 31D: optional 15% final tax on gross rental income from letting a tenement (no S.L. 123.26 deductions).
   - Art. 56(1)(a)-(c): 2026 / YA 2027 progressive rates (single, married, parent, non-resident) as implemented
     in `MtTax.Model` (`year := 2026`).

## Conditions Matrix (S.L. 123.26 r. 3 & Cap. 123 arts. 4(1)(e)-(f), 14(1), 31D, 56(1))
| Statutory condition | Status |
|---|---|
| Income arising from immovable property taxed at marginal rates (not art. 31D 15% final) | Modelled (`mtRentFinal = false`, default) |
| Art. 31D 15% final tax election (gross base, no r. 3 deductions) | Input flag (`mtRentFinal = true`) |
| r. 3(a) interest allowable under art. 14(1)(a) — deductible, NOT deducted before 20% base | Modelled (`rental_interest` / `rentalInterest` / `mtRentalInterest`) |
| r. 3(b) rent, ground rent or similar burden payable — deducted before 20% base | Modelled (`ground_rent` / `groundRent` / `mtRentalGroundRent`) |
| r. 3(c) MTTSA licence fee payable — deducted before 20% base | Modelled (`licence_fee` / `licenceFee` / `mttsaLicenceFee` / `mtRentalLicenceFee`) |
| r. 3(d) flat 20% further deduction on `max(0, gross - (b) - (c))` | Modelled (20%, half-up rounding to euro) |
| r. 3(d) proviso: excluded for income from an emphyteutical concession | Input flag (`emphyteutical_concession` / `emphyteuticalConcession` / `mtRentalEmphyteutical`) |
| Repealed art. 4(1)(f) cross-reference vs purposive art. 4(1)(e) application | Input flag (`mtRentalReading`: `"purposive"` default / `"literal"`; or `strictArt4f` / `mtRentalStrictArt4f: true`) |
| Passive rental net chargeable income floored at 0 (art. 14(1)(g) excludes passive rent) | Modelled (`pos (gross - totalDed)`) |
| Documentary proof / Commissioner verification of interest, ground rent and licence fee | Not modelled (assumed substantiated when provided) |
| Multi-property loss ring-fencing across distinct immovable properties | Modelled per adult item (each adult item floored at 0 before summing) |

## Input Keys Read (2026 households only; lines without these keys are completely unchanged)
- **Adult-level** (inside `household.adults[i]`):
  - `rental_income` or `rentalIncome` (Int, EUR): gross immovable property rental income
  - `rental_interest` / `rentalInterest` / `mtRentalInterest` (Int, EUR): r. 3(a) interest
  - `ground_rent` / `groundRent` / `mtRentalGroundRent` (Int, EUR): r. 3(b) ground rent / burden
  - `licence_fee` / `licenceFee` / `mttsaLicenceFee` / `mtRentalLicenceFee` (Int, EUR): r. 3(c) MTTSA licence fee
  - `emphyteutical_concession` / `emphyteuticalConcession` / `mtRentalEmphyteutical` (Bool): r. 3(d) exclusion
  - `mtRentFinal` / `rent_final` (Bool): art. 31D 15% final tax election (inherits household `mtRentFinal`)
  - `mtRentalReading` / `rental_reading` (String: `"purposive"` | `"literal"`), `strictArt4f` / `mtRentalStrictArt4f` (Bool)
- **Household-level / top-level optional flags** (applies S.L. 123.26 r. 3 to `household.rentalIncome` / `incomes[rent]`
  ONLY when at least one S.L. 123.26 key is explicitly supplied, preserving 100% compatibility with existing lines):
  - `mtRentalRule3` (Bool), `mtRentalReading`, `mtRentalStrictArt4f`, `strictArt4f`,
    `mtRentalInterest`, `mtRentalGroundRent`, `mtRentalLicenceFee`, `mtRentalEmphyteutical`
    (or snake_case equivalents `rental_interest`, `ground_rent`, `licence_fee`, `emphyteutical_concession`).
-/

namespace MtGlobal.Y2026.Req76Rental20
open TaxKernel TaxKernel.Global Lean

/-- Statutory reading of the unamended `article 4(1)(f)` cross-reference in S.L. 123.26 r. 3
(Cap. 123 art. 4(1)(f) was repealed by Act XX of 1996; rental income is charged under art. 4(1)(e)). -/
inductive Rule3Reading where
  /-- Purposive / administrative reading: applies the r. 3(d) 20% further deduction to art. 4(1)(e) rental income. -/
  | purposive
  /-- Strict textual reading: r. 3 cites repealed art. 4(1)(f), so r. 3(d) 20% further deduction is unavailable;
      items (a)-(c) remain deductible under Cap. 123 art. 14(1). -/
  | literal
  deriving Repr, DecidableEq, Inhabited, BEq

/-- One immovable-property rental income entry for S.L. 123.26 r. 3 evaluation. -/
structure RentalItem where
  gross : Int := 0
  /-- S.L. 123.26 r. 3(a): interest allowable under Cap. 123 art. 14(1)(a). -/
  interest : Int := 0
  /-- S.L. 123.26 r. 3(b): rent, ground rent or similar burden payable. -/
  groundRent : Int := 0
  /-- S.L. 123.26 r. 3(c): MTTSA licence fee payable. -/
  licenceFee : Int := 0
  /-- S.L. 123.26 r. 3(d) proviso: true if income arises from an emphyteutical concession. -/
  emphyteutical : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Result of applying S.L. 123.26 r. 3 to a `RentalItem`. -/
structure RentalEval where
  gross : Int := 0
  remAfterBC : Int := 0
  ded20 : Int := 0
  totalDed : Int := 0
  net : Int := 0
  deriving Repr, DecidableEq, Inhabited

/-- Flat 20% further deduction rate under S.L. 123.26 r. 3(d). -/
def furtherDedRatePct : Int := 20

/-- Art. 31D optional final tax rate on gross tenement rental income (15%). -/
def art31DRatePct : Int := 15

/-- Evaluate S.L. 123.26 r. 3 deductions for one immovable property rental item. -/
def evalRentalItem (reading : Rule3Reading) (it : RentalItem) : RentalEval :=
  let g := pos it.gross
  if g == 0 then {} else
  let intr := pos it.interest
  let gr := pos it.groundRent
  let lic := pos it.licenceFee
  -- S.L. 123.26 r. 3(d): 20% of income remaining after (b) and (c) only (not (a) interest)
  let rem := pos (g - gr - lic)
  let d20 :=
    if it.emphyteutical || reading == .literal then 0
    else divR .halfUp (rem * furtherDedRatePct) 100
  let totDed := intr + gr + lic + d20
  let net := pos (g - totDed)
  { gross := g, remAfterBC := rem, ded20 := d20, totalDed := totDed, net := net }

private def hasKey (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

private def hasAnyKey (j : Json) (ks : List String) : Bool :=
  ks.any (hasKey j)

private def intFieldAny (j : Json) (ks : List String) : Int :=
  match ks.find? (hasKey j) with
  | some k => intField j k
  | none => 0

private def boolFieldAny? (j : Json) (ks : List String) : Option Bool :=
  match ks.find? (hasKey j) with
  | some k => (j.getObjVal? k).toOption.bind fun v => v.getBool?.toOption
  | none => none

private def strFieldAny? (j : Json) (ks : List String) : Option String :=
  match ks.find? (hasKey j) with
  | some k => (j.getObjVal? k).toOption.bind fun v => v.getStr?.toOption
  | none => none

private def parseReadingStr (s : String) : Option Rule3Reading :=
  match s.trimAscii.toString.toLower with
  | "literal" | "strict" | "repealed_4_1_f" | "strict_art_4_1_f" => some .literal
  | "purposive" | "practice" | "default" | "art_4_1_e" => some .purposive
  | _ => none

private def readingFromObj? (j : Json) : Option Rule3Reading :=
  match strFieldAny? j ["mtRentalReading", "rental_reading", "mt_rental_reading"] with
  | some s => parseReadingStr s
  | none =>
    match boolFieldAny? j ["mtRentalStrictArt4f", "strictArt4f", "strict_art_4_1_f"] with
    | some true => some .literal
    | some false => some .purposive
    | none => none

private def resolveReading (objs : List Json) : Rule3Reading :=
  (objs.findSome? readingFromObj?).getD .purposive

private def rentFinalFromObj? (j : Json) : Option Bool :=
  boolFieldAny? j ["mtRentFinal", "rent_final", "mt_rent_final"]

private def resolveRentFinal (objs : List Json) : Bool :=
  (objs.findSome? rentFinalFromObj?).getD false

private def interestKeys : List String := ["rental_interest", "rentalInterest", "mtRentalInterest"]
private def groundRentKeys : List String := ["ground_rent", "groundRent", "mtRentalGroundRent"]
private def licenceKeys : List String := ["licence_fee", "licenceFee", "mttsaLicenceFee", "mtRentalLicenceFee"]
private def emphKeys : List String := ["emphyteutical_concession", "emphyteuticalConcession", "mtRentalEmphyteutical"]

private def explicitHouseholdRule3Keys : List String :=
  ["mtRentalRule3", "mtRentalReading", "rental_reading", "mt_rental_reading",
   "mtRentalStrictArt4f", "strictArt4f", "strict_art_4_1_f"] ++
  interestKeys ++ groundRentKeys ++ licenceKeys ++ emphKeys

private def parseAdultItem (aj : Json) (hhFallback : Option Json) : RentalItem :=
  let gross := pos (intFieldAny aj ["rental_income", "rentalIncome"])
  let pickInt (ks : List String) : Int :=
    if hasAnyKey aj ks then pos (intFieldAny aj ks)
    else match hhFallback with | some hj => pos (intFieldAny hj ks) | none => 0
  let pickBool (ks : List String) : Bool :=
    match boolFieldAny? aj ks with
    | some b => b
    | none => match hhFallback with | some hj => (boolFieldAny? hj ks).getD false | none => false
  { gross := gross,
    interest := pickInt interestKeys,
    groundRent := pickInt groundRentKeys,
    licenceFee := pickInt licenceKeys,
    emphyteutical := pickBool emphKeys }

/-- Align the baseline `HouseholdLine` with `MtGlobal.MF.foldRecords [.interest, .rent]` and tax year 2026. -/
private def baseCanon2026 (g : CanonGlobal) : HouseholdLine :=
  let c0 := g.household
  let s (k : IncomeKind) : Int := isum ((g.incomes.filter (·.kind == k)).map (·.amount))
  let i := s .interest
  let r := s .rent
  let c1 :=
    if i == 0 && r == 0 then c0
    else { c0 with
      interest := c0.interest + i,
      rentalIncome := c0.rentalIncome + r,
      raw := ((c0.raw.setObjVal! TaxKernel.K.«interest».name (toJson (c0.interest + i))).setObjVal! TaxKernel.K.«rentalIncome».name (toJson (c0.rentalIncome + r))) }
  { c1 with year := 2026 }

private def statuteNote (reading : Rule3Reading) (rentFinal : Bool) : String :=
  if rentFinal then
    "Cap. 123 art. 31D: optional 15% final tax on gross immovable property rental income (no S.L. 123.26 r. 3 deductions)"
  else match reading with
  | .purposive =>
    "S.L. 123.26 r. 3 (a)-(d) & Cap. 123 arts. 4(1)(e), 14(1), 56(1) (2026): deductions for interest (a), ground rent (b), MTTSA licence fee (c), and flat 20% further deduction (d) on income after (b) and (c) (excluded for emphyteutical concessions); purposive application to art. 4(1)(e) despite unamended art. 4(1)(f) reference"
  | .literal =>
    "S.L. 123.26 r. 3 literal reading & Cap. 123 arts. 4(1)(e)-(f), 14(1), 56(1) (2026): r. 3 cites repealed art. 4(1)(f) (Act XX of 1996), so the r. 3(d) 20% further deduction is not applied; art. 14(1) expenses (a)-(c) remain deductible"

/-- Compute S.L. 123.26 r. 3 immovable property rental income PIT charges for Malta 2026 households. -/
def run (args : List String) (g : CanonGlobal) (_prior : List Charge) : List Charge :=
  if g.companyOnly then [] else
  let cBase := baseCanon2026 g
  let hhJson := g.household.raw
  let adultsArr := (TaxKernel.K.«adults».arr hhJson).toList
  let adultsWithRent := adultsArr.filter (fun aj => pos (intFieldAny aj ["rental_income", "rentalIncome"]) > 0)
  if !adultsWithRent.isEmpty then
    -- Path 1: Adult-level `rental_income` / `rentalIncome` (not read by 1.x `MtTax.Model`).
    let singleRentalAdult := adultsWithRent.length == 1
    let fallbackObj := if singleRentalAdult then some hhJson else none
    let rentFinal := resolveRentFinal (adultsWithRent ++ [hhJson, g.raw])
    if rentFinal then
      let totalGross := isum (adultsWithRent.map fun aj => pos (intFieldAny aj ["rental_income", "rentalIncome"]))
      let finalDue := divR .halfUp (totalGross * art31DRatePct) 100
      [charge .pit "Income tax on immovable property rental income (Cap. 123 art. 31D)"
        totalGross (fun _ => totalGross) (fun _ => finalDue)
        (statute := statuteNote .purposive true)]
    else
      let evals := adultsWithRent.map fun aj =>
        let r := resolveReading [aj, hhJson, g.raw]
        evalRentalItem r (parseAdultItem aj fallbackObj)
      let totalGross := isum (evals.map (·.gross))
      let totalNet := isum (evals.map (·.net))
      let readingUsed := resolveReading (adultsWithRent ++ [hhJson, g.raw])
      -- Stack net rental income onto cBase under 2026 art. 56(1) marginal rates.
      let cWith := { cBase with rentalIncome := cBase.rentalIncome + totalNet }
      let pitBase := (MtTax.outWith args cBase).incomeTax
      let pitWith := (MtTax.outWith args cWith).incomeTax
      let delta := pitWith - pitBase
      [charge .pit "Income tax on immovable property rental income (S.L. 123.26 r. 3)"
        totalGross (fun _ => totalNet) (fun _ => delta)
        (statute := statuteNote readingUsed false)]
  else
    -- Path 2: Household-level `rentalIncome` / `incomes[rent]` ONLY when an explicit S.L. 123.26 key is given.
    let explicitOff := boolFieldAny? hhJson ["mtRentalRule3"] == some false ||
                       boolFieldAny? g.raw ["mtRentalRule3"] == some false
    let explicitOn := hasAnyKey hhJson explicitHouseholdRule3Keys || hasAnyKey g.raw explicitHouseholdRule3Keys
    let rentFinal := resolveRentFinal [hhJson, g.raw]
    if cBase.rentalIncome ≤ 0 || explicitOff || !explicitOn || rentFinal then [] else
    let reading := resolveReading [hhJson, g.raw]
    let pickInt (ks : List String) : Int :=
      if hasAnyKey hhJson ks then pos (intFieldAny hhJson ks) else pos (intFieldAny g.raw ks)
    let pickBool (ks : List String) : Bool :=
      (boolFieldAny? hhJson ks).getD ((boolFieldAny? g.raw ks).getD false)
    let item : RentalItem :=
      { gross := cBase.rentalIncome,
        interest := pickInt interestKeys,
        groundRent := pickInt groundRentKeys,
        licenceFee := pickInt licenceKeys,
        emphyteutical := pickBool emphKeys }
    let ev := evalRentalItem reading item
    let cAdj := { cBase with rentalIncome := ev.net }
    let pitGross := (MtTax.outWith args cBase).incomeTax
    let pitNet := (MtTax.outWith args cAdj).incomeTax
    let delta := pitNet - pitGross
    if delta < 0 then
      [charge .pit "Immovable property rental income deduction adjustment (S.L. 123.26 r. 3)"
        ev.gross (fun _ => ev.net) (fun _ => 0) (credit := -delta) (refundable := true)
        (statute := statuteNote reading false)]
    else if delta > 0 then
      [charge .pit "Immovable property rental income deduction adjustment (S.L. 123.26 r. 3)"
        ev.gross (fun _ => ev.net) (fun _ => delta)
        (statute := statuteNote reading false)]
    else []

/-- Malta 2026 S.L. 123.26 r. 3 immovable property rental income deduction charge family. -/
def family : Family :=
  { name := "1100 Immovable property rental income (S.L. 123.26 r. 3)",
    covers := [.pit],
    run := run }

-- ============================================================================
-- Statutory unit tests (`#guard`)
-- ============================================================================

-- 1. MT_rent3 core case: €15,000 gross rent, no (a)-(c) expenses
--    Purposive: 20% further deduction = €3,000, net chargeable = €12,000
--    Literal (repealed art. 4(1)(f)): 20% disallowed = €0, net chargeable = €15,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evalRentalItem .purposive { gross := 15000 }).ded20 == 3000
#guard (evalRentalItem .purposive { gross := 15000 }).net == 12000
#guard (evalRentalItem .literal { gross := 15000 }).ded20 == 0
#guard (evalRentalItem .literal { gross := 15000 }).net == 15000

-- 2. Interaction of r. 3(a) interest, (b) ground rent, (c) MTTSA licence fee, and (d) 20% further deduction:
--    r. 3(d) base is gross - (b) - (c) ONLY (interest (a) is NOT deducted before computing 20%).
--    gross=15,000, interest=2,000, groundRent=1,000, licenceFee=500 -> rem=13,500, ded20=2,700, totalDed=6,200, net=8,800
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evalRentalItem .purposive { gross := 15000, interest := 2000, groundRent := 1000, licenceFee := 500 }).remAfterBC == 13500
#guard (evalRentalItem .purposive { gross := 15000, interest := 2000, groundRent := 1000, licenceFee := 500 }).ded20 == 2700
#guard (evalRentalItem .purposive { gross := 15000, interest := 2000, groundRent := 1000, licenceFee := 500 }).totalDed == 6200
#guard (evalRentalItem .purposive { gross := 15000, interest := 2000, groundRent := 1000, licenceFee := 500 }).net == 8800
--    Literal reading: (a)-(c) remain deductible under art. 14(1), ded20 = 0, net = 11,500
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evalRentalItem .literal { gross := 15000, interest := 2000, groundRent := 1000, licenceFee := 500 }).ded20 == 0
#guard (evalRentalItem .literal { gross := 15000, interest := 2000, groundRent := 1000, licenceFee := 500 }).net == 11500

-- 3. Emphyteutical concession proviso (r. 3(d)): no 20% further deduction even under purposive reading
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evalRentalItem .purposive { gross := 15000, emphyteutical := true }).ded20 == 0
#guard (evalRentalItem .purposive { gross := 15000, emphyteutical := true }).net == 15000

-- 4. Excess deductions floor net chargeable income at 0 (no passive rental loss under art. 14(1)(g))
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evalRentalItem .purposive { gross := 10000, interest := 12000 }).net == 0
#guard (evalRentalItem .purposive { gross := 10000, groundRent := 12000 }).remAfterBC == 0
#guard (evalRentalItem .purposive { gross := 10000, groundRent := 12000 }).ded20 == 0
#guard (evalRentalItem .purposive { gross := 10000, groundRent := 12000 }).net == 0

-- 5. Zero or negative gross rent -> zero evaluation
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evalRentalItem .purposive { gross := 0 }).net == 0
#guard (evalRentalItem .purposive { gross := -500 }).net == 0

-- 6. Exact 2026 marginal PIT check for MT_rent3: single adult, wages €30,000 + rent €15,000
--    Base PIT on €30,000 = 25% * 30,000 - 3,400 = €4,100
--    Purposive net rent €12,000 -> TI €42,000 -> PIT = 25% * 42,000 - 3,400 = €7,100 (+€3,000)
--    Literal net rent €15,000 -> TI €45,000 -> PIT = 25% * 45,000 - 3,400 = €7,850 (+€3,750; delta = €750)
private def mtRent3Base : HouseholdLine :=
  { id := "MT_rent3", year := 2026, adults := [{ age := 45, wages := 30000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (MtTax.outWith [] mtRent3Base).incomeTax == 4100
#guard (MtTax.outWith [] { mtRent3Base with rentalIncome := 12000 }).incomeTax == 7100
#guard (MtTax.outWith [] { mtRent3Base with rentalIncome := 15000 }).incomeTax == 7850

end MtGlobal.Y2026.Req76Rental20
