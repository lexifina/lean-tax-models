import ByGlobal.Model
import ByGlobal.CxxConcepts
import ByGlobal.Y2026.Model
import ByGlobal.HouseholdConcepts
import ByGlobal.CxeConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# BY: statutory corrections to the household and company lines, 2025 and 2026 (`ByGlobal.MF`)

Official sources:
* 2025: Tax Code of the Republic of Belarus, Special Part, 29.12.2009 No. 71-З, archived 2025-06-14 (`europe/by/law/pravo_tc_sp_wb20250614.txt`, SHA256 `422106e8c25bb21884c65bd4d2c53c17381f745ba519398a878393ba5e801ed7`).
* 2026: Tax Code of the Republic of Belarus, Special Part, 29.12.2009 No. 71-З, incorporating Law No. 127-З of 30.12.2025, saved 2026-11-20 (`world/B05-former-ussr/by/law/pravo_tc_sp_20261120.txt`, SHA256 `ec31dbe3f0f35eb1df4e56ec03951982ff1470afef672dc9b8924de6d212799f`); General Part, 19.12.2002 No. 166-З (`world/B05-former-ussr/by/law/eta_hk0200166.txt`, SHA256 `aaa99d4363d2e9a9b3337a8da4f73cd2df69ac7c22897b0eec0d0db4d9bbab86`).

Rules implemented on both 2025 and 2026 keys:
1. Domestic `incomes[]` of kinds `.dividend`, `.wages`, `.selfEmployment` (`!foreign`) route into the household's domestic fields; foreign dividends (`foreign == true`) are NOT folded into the domestic 25 % band, since both 2025 art. 214(8) and 2026 art. 199(8³) / art. 214(1.2) apply the 25 % dividend rate solely to «начисленных доходов от источников в Республике Беларусь».
2. Individual entrepreneurs (`adult.selfEmployment` after domestic routing): art. 214(3) para 2 sets the PIT rate to 30 % («в размере тридцати (30) процентов: в течение всего текущего налогового периода») when entrepreneurial income exceeds 500 000 BYN in the calendar year (gross revenue under art. 205(2) ≥ net `selfEmployment`, so `selfEmployment > 500 000` guarantees the threshold is exceeded; HTP token operations under art. 214(3¹) excluded by optional flag `htpTokenOperations`).
3. Ordinary interest from a resident Belarusian company on a loan (`incomePayers.interest.payer == "company"`, `payerResident == true`, `instrument` `""` or `"loan"`):
   - 2025: 13 % flat on `gross - ded` (arts. 197(1.1), 199(1),(3), 208(36), 214(1), 216(1); loan interest is not in 2025 art. 214(8)).
   - 2026: Law No. 127-З added «проценты по займу, предоставленному плательщиком налоговому агенту» to art. 199(8²), so resident-company loan interest enters the art. 199(8²) / art. 214(1.1)–(1.3) aggregate with domestic wages, services and royalties (13 % up to 350 000 BYN, 25 % on 350 000–600 000 BYN, 30 % above 600 000 BYN; arts. 208–212 deductions apply only within the ≤ 350 000 BYN slice per art. 199(8²) final para).
4. Domestic `incomes[]` records of `.services` (art. 197(1.6)) and `.royalty` (art. 197(1.3), with optional `documentedExpenses` or `isAuthor` + `authorNormBp` under art. 212(1)): stacked on the adult's art. 214(8) aggregate in 2025 (13 %; 25 % above 220 000 BYN) and art. 199(8²) / art. 214(1.1)–(1.3) aggregate in 2026 (13 %; 25 % on 350 000–600 000 BYN; 30 % above 600 000 BYN). Domestic `.other` (art. 197(1.10)) is taxed at 13 % (art. 214(1) / 214(1.1)).
5. Foreign-source `incomes[]` (`foreign == true`: `.dividend`, `.interest`, `.royalty`, `.rent`, `.services`, `.other`, `.wages`) of a Belarusian tax resident (`art. 196(1.1)`, `art. 198`, General Part `art. 13(3.2)` defining «банк» as Belarusian banks so art. 208(36) does not exempt foreign bank interest): taxed at 13 % (art. 214(1) / 214(1.1)), with per-item foreign tax credit up to 13 % under art. 224(1) (excluding `offshoreZone == true`).
-/

namespace ByGlobal.MF
open TaxKernel TaxKernel.Global Lean

def roundPct (bp x : Int) : Int := divR .halfUp (bp * x) BP

def addAdultField (c : HouseholdLine) (i : Nat) (fld : String) (d : Int) : HouseholdLine :=
  if d == 0 then c else
  let cAdults := c.adults.zipIdx.map fun (a, k) =>
    if k == i then
      if fld == "selfEmployment" then { a with selfEmployment := a.selfEmployment + d }
      else { a with wages := a.wages + d }
    else a
  let rawAdults := TaxKernel.K.«adults».arr c.raw
  let raw' :=
    if i < rawAdults.size then
      c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (rawAdults.modify i fun a => a.setObjVal! fld (toJson (intField a fld + d))))
    else
      let hh := c.raw.getObjValD TaxKernel.K.«household».name
      let hhAs := TaxKernel.K.«adults».arr hh
      if i < hhAs.size then
        c.raw.setObjVal! TaxKernel.K.«household».name (hh.setObjVal! TaxKernel.K.«adults».name (Json.arr (hhAs.modify i fun a => a.setObjVal! fld (toJson (intField a fld + d)))))
      else c.raw
  { c with adults := cAdults, raw := raw' }

/-- Fold domestic (`!foreign`) `.dividend`, `.wages`, and `.selfEmployment` records from `incomes[]` into `HouseholdLine`. -/
def foldDomesticRecords (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  let dom := g.incomes.filter (fun inc => !inc.foreign && inc.amount > 0)
  if dom.isEmpty then c else
  let dSum := isum ((dom.filter (·.kind == .dividend)).map (·.amount))
  let c1 :=
    if dSum == 0 then c
    else { c with dividends := c.dividends + dSum,
                  raw := c.raw.setObjVal! TaxKernel.K.«dividends».name (toJson (c.dividends + dSum)) }
  let n := max 1 c1.adults.length
  dom.foldl (fun acc inc =>
    let idx := if inc.person < n then inc.person else 0
    if inc.kind == .wages then addAdultField acc idx "wages" inc.amount
    else if inc.kind == .selfEmployment then addAdultField acc idx "selfEmployment" inc.amount
    else acc) c1

/-- Marginal PIT on an item entering the art. 214(8) [2025] or art. 199(8²) / art. 214(1.1)–(1.3) [2026] aggregate
at prior aggregate `prev`, gross `gross`, and eligible deduction `ded` (arts. 208–212 deductions apply only within the
13 % threshold per art. 199(8²) final paragraph in both years). -/
def scaleStep (yr : Int) (prev gross ded : Int) : Int :=
  if gross ≤ 0 then 0 else
  let d := min gross (pos ded)
  if yr == 2026 then
    let b25 (x : Int) : Int := pos (min x 600000 - 350000)
    let b30 (x : Int) : Int := pos (x - 600000)
    let ex25 := b25 (prev + gross) - b25 prev
    let ex30 := b30 (prev + gross) - b30 prev
    let low := pos (gross - ex25 - ex30 - d)
    divR .halfUp (1300 * low + 2500 * ex25 + 3000 * ex30) BP
  else
    let b25 (x : Int) : Int := pos (x - 220000)
    let ex25 := b25 (prev + gross) - b25 prev
    let low := pos (gross - ex25 - d)
    divR .halfUp (1300 * low + 2500 * ex25) BP

def shareFor (n : Nat) (x : Int) (i : Nat) : Int :=
  if n ≤ 1 then (if i == 0 then x else 0)
  else if i == 0 then half1 x
  else if i == 1 then half2 x
  else 0

def rawHousehold (g : CanonGlobal) : Json :=
  match g.raw.getObjVal? TaxKernel.K.«household».name with
  | .ok (.obj kvs) => Json.obj kvs
  | _ => g.raw

def isResidentAdult (g : CanonGlobal) (idx : Nat) : Bool :=
  let hh := rawHousehold g
  let as := TaxKernel.K.«adults».arr hh
  let ra := as.getD idx Json.null
  TaxKernel.K.«resident».bool g.raw true && TaxKernel.K.«taxResident».bool hh true && TaxKernel.K.«taxResident».bool ra true

/-- Art. 214(3): 30 % rate (instead of 20 %) on the entire current period's entrepreneurial base when > 500 000 BYN. -/
def seHighRateCharges (g : CanonGlobal) (c : HouseholdLine) : List Charge :=
  let hh := rawHousehold g
  let as := TaxKernel.K.«adults».arr hh
  c.adults.zipIdx.flatMap fun (a, i) =>
    let ra := as.getD i Json.null
    let se := pos a.selfEmployment
    if TaxKernel.K.«htpTokenOperations».bool ra false || se ≤ 500000 then [] else
    let delta := roundPct 3000 se - roundPct 2000 se
    if delta ≤ 0 then [] else
    [flatCharge .pit "Подоходный налог с физических лиц (индивидуальный предприниматель: ставка 30 % свыше 500 000 BYN)"
      delta (event := s!"adult {i + 1}") (base := se)
      (statute := if g.year == 2026 then
        "Налоговый кодекс Республики Беларусь (Особенная часть) ст. 214 п. 3 ч. 2 (2026): ставка 30 % при доходах индивидуального предпринимателя свыше 500 000 BYN"
      else
        "Налоговый кодекс Республики Беларусь (Особенная часть) ст. 214 п. 3 ч. 2 (2025): ставка 30 % при доходах индивидуального предпринимателя свыше 500 000 BYN")]

/-- Resident-company ordinary loan interest + domestic `.services`, `.royalty`, `.other` + foreign `incomes[]` with FTC. -/
def householdCorrectionCharges (g : CanonGlobal) (c : HouseholdLine) : List Charge :=
  let n := max 1 c.adults.length
  let initAgg : List Int := (List.range n).map fun i =>
    let w := match c.adults[i]? with | some a => pos a.wages | none => 0
    if g.year == 2026 then w else w + shareFor n (pos c.dividends) i
  -- 1. Ordinary interest on a loan to a resident Belarusian company
  let pInt := (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«interest».name
  let instrument := TaxKernel.K.«instrument».str pInt
  let intGross := pos g.household.interest
  let intDed := min intGross (pos (TaxKernel.K.«eligibleDeductionApplied».int pInt))
  let intActive := intGross > 0 && (intGross - intDed) > 0 &&
    TaxKernel.K.«payer».str pInt == "company" && TaxKernel.K.«payerResident».bool pInt false &&
    (instrument == "" || instrument == "loan")
  let (aggAfterInt, intCharges) : List Int × List Charge :=
    if !intActive then (initAgg, [])
    else if g.year == 2026 then
      let perAdult := (List.range n).map fun i =>
        let gi := shareFor n intGross i
        let di := shareFor n intDed i
        let prev := initAgg.getD i 0
        (prev + gi, scaleStep 2026 prev gi di)
      let due := isum (perAdult.map (·.2))
      (perAdult.map (·.1),
       if due == 0 then [] else
       [flatCharge .pit "Income tax on ordinary interest paid by a Belarusian company"
         due (base := intGross - intDed)
         (statute := "Belarus Tax Code, Special Part arts. 197(1.1), 199(1),(3),(8²), 208(36), 209-212, 214(1.1)-(1.3), 216(1): ordinary resident-company loan interest in art. 199(8²) aggregate (13 % / 25 % above 350 000 / 30 % above 600 000 BYN), 2026")])
    else
      let taxable := intGross - intDed
      let due := roundPct 1300 taxable
      (initAgg,
       if due == 0 then [] else
       [flatCharge .pit "Income tax on ordinary interest paid by a Belarusian company"
         due (base := taxable)
         (statute := "Belarus Tax Code, Special Part arts. 197(1.1), 199(1),(3), 208(36), 209-212, 214(1), 216(1): ordinary resident-company interest at 13% on taxable amount, 2025")])
  -- 2. `incomes[]` records (domestic services/royalty/other and resident foreign incomes with art. 224(1) FTC)
  let rawIncs := TaxKernel.K.«incomes».arr g.raw
  let (_, incCharges) := g.incomes.zipIdx.foldl (fun (acc : List Int × List Charge) (inc, idx) =>
    let agg := acc.1
    let out := acc.2
    if inc.amount ≤ 0 then acc else
    let ri := rawIncs.getD idx Json.null
    let ai := if inc.person < n then inc.person else 0
    if !inc.foreign then
      if inc.kind == .services || inc.kind == .royalty then
        let docExp := pos (TaxKernel.K.«documentedExpenses».int ri)
        let normBp := if inc.kind == .royalty && TaxKernel.K.«isAuthor».bool ri false then clamp 0 4000 (TaxKernel.K.«authorNormBp».int ri) else 0
        let profDed := if docExp > 0 then docExp else roundPct normBp inc.amount
        let eligDed := pos (TaxKernel.K.«eligibleDeductionApplied».int ri)
        let ded := min inc.amount (profDed + eligDed)
        let prev := agg.getD ai 0
        let due := scaleStep g.year prev inc.amount ded
        let agg' := agg.zipIdx.map fun (v, k) => if k == ai then v + inc.amount else v
        let st := if g.year == 2026 then
            "Налоговый кодекс Республики Беларусь (Особенная часть) ст. 197 п. 1 пп. 1.3, 1.6, ст. 199 п. 3, 8², ст. 212 п. 1, ст. 214 п. 1.1–1.3 (2026: 13 % / 25 % свыше 350 000 / 30 % свыше 600 000 BYN)"
          else
            "Налоговый кодекс Республики Беларусь (Особенная часть) ст. 197 п. 1 пп. 1.3, 1.6, ст. 199 п. 3, 8², ст. 212 п. 1, ст. 214 п. 1, 8 (2025: 13 % / 25 % свыше 220 000 BYN)"
        let chs := if due == 0 then [] else
          [flatCharge .pit "Подоходный налог с физических лиц (доходы по гражданско-правовым договорам и роялти)"
            due (event := s!"income {idx + 1}") (base := pos (inc.amount - ded)) (statute := st)]
        (agg', out ++ chs)
      else if inc.kind == .other then
        let ded := min inc.amount (pos (TaxKernel.K.«eligibleDeductionApplied».int ri))
        let taxable := inc.amount - ded
        let due := roundPct 1300 taxable
        let st := if g.year == 2026 then
            "Налоговый кодекс Республики Беларусь (Особенная часть) ст. 197 п. 1 пп. 1.10, ст. 199 п. 3, ст. 214 п. 1.1 (2026: 13 %)"
          else
            "Налоговый кодекс Республики Беларусь (Особенная часть) ст. 197 п. 1 пп. 1.10, ст. 199 п. 3, ст. 214 п. 1 (2025: 13 %)"
        (agg, if due == 0 then out else out ++ [flatCharge .pit "Подоходный налог с физических лиц (иные доходы)"
          due (event := s!"income {idx + 1}") (base := taxable) (statute := st)])
      else acc
    else
      -- Foreign-source income of a resident individual: art. 196(1.1), art. 198, art. 214(1)/(1.1) (13 %), art. 224(1) FTC
      if !isResidentAdult g ai || inc.kind == .pension || inc.kind == .selfEmployment then acc else
      let ded := min inc.amount (pos (TaxKernel.K.«eligibleDeductionApplied».int ri))
      let taxable := inc.amount - ded
      let grossTax := roundPct 1300 taxable
      let ftc := if TaxKernel.K.«offshoreZone».bool ri false then 0 else min grossTax (pos inc.withheld)
      let st := if g.year == 2026 then
          "Налоговый кодекс Республики Беларусь: Общая часть ст. 13 п. 3.2; Особенная часть ст. 196 п. 1.1, ст. 198, ст. 199 п. 5, ст. 214 п. 1.1 (13 %), ст. 224 п. 1 (зачет иностранного налога по каждому доходу, 2026)"
        else
          "Налоговый кодекс Республики Беларусь: Общая часть ст. 13 п. 3.2; Особенная часть ст. 196 п. 1.1, ст. 198, ст. 199 п. 5, ст. 214 п. 1 (13 %), ст. 224 п. 1 (зачет иностранного налога по каждому доходу, 2025)"
      let chs := if grossTax == 0 then [] else
        [charge .pit "Подоходный налог с физических лиц (доходы от источников за пределами Республики Беларусь)"
          inc.amount (fun _ => taxable) (fun _ => grossTax) ftc
          (event := s!"income {idx + 1}") (statute := st)]
      (agg, out ++ chs)) (aggAfterInt, [])
  -- 3. Rent paid by an organisation: Tax Code (Special Part) art. 214 (1): 13 %, withheld by the tax agent
  -- (art. 214 (2) and art. 221 fixed monthly sums apply only to letting to individuals). household.rentalIncome
  -- with incomePayers.rentalIncome payer company; 2026. Rent let to individuals (fixed sums by region) is not computed.
  let pRent := (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«rentalIncome».name
  let rentGross := pos g.household.rentalIncome
  let rentCharges : List Charge :=
    if g.year != 2026 || rentGross == 0 || TaxKernel.K.«payer».str pRent != "company" then [] else
    let due := roundPct 1300 rentGross
    if due == 0 then [] else
    [flatCharge .pit "Подоходный налог с физических лиц (арендная плата от организации, 13 %)" due (base := rentGross)
      (statute := "Налоговый кодекс Республики Беларусь (Особенная часть) ст. 214 п. 1 (2026): 13 % on rent paid by an organisation, withheld by the tax agent")]
  intCharges ++ incCharges ++ rentCharges

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly || g.entity == .company then [] else
  let c := foldDomesticRecords g (m.route g)
  seHighRateCharges g c ++ householdCorrectionCharges g c

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
    run := fun args g _ => charges m args g }

def withMF (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++ [family m], route := fun g => foldDomesticRecords g (m.route g) }

def before : DatedModel := ByGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

-- Compile-time statutory boundary guards on both 2025 and 2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard scaleStep 2025 0 100000 0 == 13000
#guard scaleStep 2025 0 400000 0 == 73600
#guard scaleStep 2026 0 100000 0 == 13000
#guard scaleStep 2026 0 400000 0 == 58000
#guard scaleStep 2026 0 700000 0 == 138000
#guard scaleStep 2026 350000 100000 0 == 25000

end ByGlobal.MF
