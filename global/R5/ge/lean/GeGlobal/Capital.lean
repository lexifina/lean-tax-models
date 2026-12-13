import TaxKernel.Global
import R5Common
import GeTax
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Georgia 2025–2026: individuals' capital income, gains and other global incomes (1100)

Held official Georgian Tax Code (`georgia-law.git`, verified identical for 2025-07-01 `adffe0193d6a` and 2026
`04466700`, extracts in `owners/GE/sources/`):
* art. 81(1): "ფიზიკური პირის დასაბეგრი შემოსავალი იბეგრება 20 პროცენტით, თუ ამ კოდექსით სხვა რამ არ არის
  გათვალისწინებული." (20 % general rate: Georgian-source royalty, services, other income, and non-exempt asset gains).
* art. 81(2): residential letting without deductions 5 %.
* art. 81(3): "ფიზიკური პირის მიერ საცხოვრებელი ბინის (სახლის) და მასზე დამაგრებული მიწის ნაკვეთის, აგრეთვე
  ავტოსატრანსპორტო საშუალების მიწოდებით მიღებული ნამეტი შემოსავალი 5 პროცენტით იბეგრება." (5 % on gain from sale
  of a residential dwelling or motor vehicle).
* art. 82(1)(ვ): exempt from PIT:
  - (ვ.ა) residential dwelling owned > 2 years (`heldMonths > 24`);
  - (ვ.ბ) motor vehicle owned > 6 months (`heldMonths > 6`);
  - (ვ.გ) any other asset owned > 2 years (`heldMonths > 24`), except an asset used in economic activity (Note: mere
    holding of shares/securities to receive dividends/interest is not economic activity).
* art. 82(1)(ფ): "რეზიდენტი ფიზიკური პირის მიერ მიღებული შემოსავალი (მათ შორის, სარგებელი), რომელიც არ განეკუთვნება
  საქართველოში არსებული წყაროდან მიღებულ შემოსავალს;" (non-Georgian-source income of a resident natural person exempt).
* art. 130(1), (3): dividends paid by a resident enterprise to a natural person 5 % at source, final.
* art. 131(1), (3), (5), (8), (9): interest paid by a resident company to a natural person 5 % at source, final,
  excluding licensed financial institutions, qualifying listed debt and FIZ enterprises.
-/

namespace GeGlobal
open TaxKernel TaxKernel.Global R5Common

def pitOf (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (GeTax.country.computeWith args c).toJson

/-- True when ISO date `b` (`YYYY-MM-DD`) is strictly more than `limitMonths` after ISO date `a`. -/
def heldOverMonthsDate (a b : String) (limitMonths : Nat) : Bool :=
  if a.length < 10 || b.length < 10 then false else
  let p (s : String) (i n : Nat) : Int := (((s.drop i).take n).toString.toInt?).getD 0
  let ay := p a 0 4; let am := p a 5 2; let ad := p a 8 2
  let sy := p b 0 4; let sm := p b 5 2; let sd := p b 8 2
  if ay ≤ 0 || sy ≤ 0 || am ≤ 0 || sm ≤ 0 then false else
  let tot := ay * 12 + (am - 1) + (limitMonths : Int)
  let ty := tot / 12
  let tm := tot % 12 + 1
  sy > ty || (sy == ty && (sm > tm || (sm == tm && sd > ad)))

/-- Whether disposal `idx` has been held strictly longer than `limitMonths`, using explicit `heldMonths` if provided
and otherwise deriving the holding period from `acquisitionDate` to `date`/`saleDate` (defaulting to `{year}-07-01`). -/
def disposalHeldOver (g : CanonGlobal) (d : Disposal) (idx : Nat) (limitMonths : Nat) : Bool :=
  let dispJ := (TaxKernel.K.«disposals».arr g.raw).toList.getD idx Lean.Json.null
  let hasExplicit := match dispJ.getObjVal? TaxKernel.K.«heldMonths».name with | .ok _ => true | _ => false
  if hasExplicit || d.heldMonths > 0 then d.heldMonths > limitMonths else
  let acq0 := TaxKernel.K.«acquisitionDate».str dispJ
  let acq := if acq0 != "" then acq0 else TaxKernel.K.«acquired».str dispJ
  if acq == "" then false else
  let d1 := TaxKernel.K.«date».str dispJ
  let d2 := if d1 != "" then d1 else TaxKernel.K.«saleDate».str dispJ
  let d3 := if d2 != "" then d2 else TaxKernel.K.«date».str g.raw
  let d4 := if d3 != "" then d3 else TaxKernel.K.«eventDate».str g.raw
  let sold := if d4 != "" then d4 else s!"{if g.year ≥ 2000 then g.year else 2025}-07-01"
  heldOverMonthsDate acq sold limitMonths

/-- Tax Code arts. 81(1), 81(3), 82(1)(ვ),(უ),(უ¹),(უ³),(ფ),(ნ),(ჩ), 82(4)(ბ): individual capital gains per disposal. -/
def disposalCharge (d : Disposal) (idx : Nat) (over24 : Bool := d.heldMonths > 24) (over6 : Bool := d.heldMonths > 6)
    (isForeign : Bool := false) (isExempt : Bool := false) : List Charge :=
  let gain := pos d.gain
  if gain == 0 then [] else
  let ev := s!"disposal {idx + 1}"
  if isForeign then
    [charge .pit "Income tax on foreign-source capital gain (exempt: territorial PIT)" gain (fun _ => 0) (fun _ => 0)
      (event := ev) (onDisposal := true) (statute := "Tax Code of Georgia art. 82(1)(ფ): non-Georgian-source income of resident natural person exempt; 2025 and 2026")]
  else if isExempt then
    [charge .pit "Income tax on exempt capital gain (0 %)" gain (fun _ => 0) (fun _ => 0)
      (event := ev) (onDisposal := true) (statute := "Tax Code of Georgia art. 82(1)(უ),(უ¹),(უ³),(ნ),(ჩ): qualifying exempt asset/security disposal; 2025 and 2026")]
  else
  if d.kind == .home || d.mainHome then
    if over24 then
      [charge .pit "Income tax on capital gain (dwelling, held > 2 years, exempt)" gain (fun _ => 0) (fun _ => 0)
        (event := ev) (onDisposal := true) (statute := "Tax Code of Georgia art. 82(1)(ვ.ა): residential dwelling owned > 2 years exempt; 2025 and 2026")]
    else
      [charge .pit "Income tax on capital gain (dwelling, 5 %)" gain id (fun b => divR .halfUp (500 * b) BP)
        (event := ev) (onDisposal := true) (statute := "Tax Code of Georgia art. 81(3): residential dwelling gain 5 %; 2025 and 2026")]
  else if d.kind == .vehicle then
    if over6 then
      [charge .pit "Income tax on capital gain (vehicle, held > 6 months, exempt)" gain (fun _ => 0) (fun _ => 0)
        (event := ev) (onDisposal := true) (statute := "Tax Code of Georgia art. 82(1)(ვ.ბ): motor vehicle owned > 6 months exempt; 2025 and 2026")]
    else
      [charge .pit "Income tax on capital gain (vehicle, 5 %)" gain id (fun b => divR .halfUp (500 * b) BP)
        (event := ev) (onDisposal := true) (statute := "Tax Code of Georgia art. 81(3): motor vehicle gain 5 %; 2025 and 2026")]
  else if d.kind == .business then
    [charge .pit "Income tax on capital gain (business asset, 20 %)" gain id (fun b => divR .halfUp (2000 * b) BP)
      (event := ev) (onDisposal := true) (statute := "Tax Code of Georgia art. 81(1), 82(1)(ვ.გ): asset used in economic activity 20 %; 2025 and 2026")]
  else
    if over24 then
      [charge .pit "Income tax on capital gain (asset held > 2 years, exempt)" gain (fun _ => 0) (fun _ => 0)
        (event := ev) (onDisposal := true) (statute := "Tax Code of Georgia art. 82(1)(ვ.გ): non-business asset (incl. shares/securities) owned > 2 years exempt; 2025 and 2026")]
    else
      [charge .pit "Income tax on capital gain (20 %)" gain id (fun b => divR .halfUp (2000 * b) BP)
        (event := ev) (onDisposal := true) (statute := "Tax Code of Georgia art. 81(1): asset gain 20 %; 2025 and 2026")]

/-- Tax Code arts. 80(1), 81(1)-(2), 82(1)(ფ), 130(1), 131: extra `incomes[]` records of a resident natural person. -/
def extraIncomeCharges (args : List String) (g : CanonGlobal) : List Charge :=
  g.incomes.zipIdx.flatMap fun (inc, idx) =>
    let amt := pos inc.amount
    if amt == 0 then [] else
    if inc.foreign then
      [charge .pit s!"Income tax on foreign-source {inc.kind.name} (exempt: territorial PIT)" amt (fun _ => 0) (fun _ => 0)
        (event := s!"income {idx + 1} (foreign)")
        (statute := "Tax Code of Georgia art. 82(1)(ფ): non-Georgian-source income of resident natural person exempt; 2025 and 2026")]
    else
      match inc.kind with
      | .dividend =>
        let incJ := (TaxKernel.K.«incomes».arr g.raw).toList.getD idx Lean.Json.null
        if TaxKernel.K.«licensedFinancialInstitution».bool incJ false then
          [charge .pit "Income tax on bank/financial-institution dividends (exempt)" amt (fun _ => 0) (fun _ => 0)
            (event := s!"income {idx + 1} (dividend)")
            (statute := "Tax Code of Georgia art. 130(8): dividends from bank/credit union/MFI/loan provider 2023+ profits exempt; 2025 and 2026")]
        else if TaxKernel.K.«fizEnterprise».bool incJ false then
          [charge .pit "Income tax on FIZ enterprise dividends (exempt)" amt (fun _ => 0) (fun _ => 0)
            (event := s!"income {idx + 1} (dividend)")
            (statute := "Tax Code of Georgia art. 130(7): dividends from Free Industrial Zone enterprise exempt; 2025 and 2026")]
        else
          [charge .pit "Income tax on dividends (5 %)" amt id (fun b => divR .halfUp (500 * b) BP)
            (event := s!"income {idx + 1} (dividend)")
            (statute := "Tax Code of Georgia art. 130(1), (3): dividends from resident enterprise 5 % at source, final; 2025 and 2026")]
      | .rent =>
        [charge .pit "Income tax on residential rent (5 %)" amt id (fun b => divR .halfUp (500 * b) BP)
          (event := s!"income {idx + 1} (rent)")
          (statute := "Tax Code of Georgia art. 81(2): residential letting without deductions 5 %; 2025 and 2026")]
      | .interest =>
        let incJ := (TaxKernel.K.«incomes».arr g.raw).toList.getD idx Lean.Json.null
        let py := TaxKernel.K.«payer».str incJ
        if py == "government" then
          [charge .pit "Income tax on government/NBG/IFI debt interest (exempt)" amt (fun _ => 0) (fun _ => 0)
            (event := s!"income {idx + 1} (interest)")
            (statute := "Tax Code of Georgia art. 82(1)(ტ): interest on State/NBG/Deposit Insurance Agency/IFI debt securities exempt; 2025 and 2026")]
        else if py == "bank" || TaxKernel.K.«licensedFinancialInstitution».bool incJ false then
          [charge .pit "Income tax on bank/financial-institution interest (exempt)" amt (fun _ => 0) (fun _ => 0)
            (event := s!"income {idx + 1} (interest)")
            (statute := "Tax Code of Georgia art. 131(5): interest from licensed financial institution exempt; 2025 and 2026")]
        else if TaxKernel.K.«listedDebt».bool incJ false then
          [charge .pit "Income tax on qualifying listed debt interest (exempt)" amt (fun _ => 0) (fun _ => 0)
            (event := s!"income {idx + 1} (interest)")
            (statute := "Tax Code of Georgia art. 131(8), 82(1)(უ²): qualifying listed debt interest exempt; 2025 and 2026")]
        else if TaxKernel.K.«fizEnterprise».bool incJ false then
          [charge .pit "Income tax on FIZ enterprise interest (exempt)" amt (fun _ => 0) (fun _ => 0)
            (event := s!"income {idx + 1} (interest)")
            (statute := "Tax Code of Georgia art. 131(9): interest from Free Industrial Zone enterprise exempt; 2025 and 2026")]
        else if (py == "company" || py == "individual" || py == "fund" || py == "other") && TaxKernel.K.«payerResident».bool incJ false then
          [charge .pit "Income tax on interest paid by a resident (5 %)" amt id (fun b => divR .halfUp (500 * b) BP)
            (event := s!"income {idx + 1} (interest)")
            (statute := "Tax Code of Georgia art. 131(1), (3), (5), (8), (9): 5 % at source, final; 2025 and 2026")]
        else
          let due := stackedTax (pitOf args) g.household { interest := amt }
          [charge .pit "Income tax on interest (routed)" amt id (fun _ => due)
            (event := s!"income {idx + 1} (interest)")
            (statute := "Tax Code of Georgia art. 131(1), (5) as applied by the 1.x model; 2025 and 2026")]
      | .wages =>
        let age := (g.household.adults.getD inc.person { age := 35 }).age
        if GeTax.participantFor g.year age then
          let penW := divR .halfUp (GeTax.penEmployee * amt) BP
          [charge .sscEmployee "საპენსიო შენატანი (დასაქმებული)" amt id (fun _ => penW)
            (event := s!"income {idx + 1} (wages)") (level := .social)
            (statute := "Law on Funded Pensions art. 3(6)(ბ) (2 %); 2025 and 2026"),
           charge .pit "Income tax on wages (20 %)" amt (fun b => pos (b - penW)) (fun b => divR .halfUp (2000 * b) BP)
            (event := s!"income {idx + 1} (wages)")
            (statute := "Tax Code of Georgia art. 80(1), 81(1) (20 %), 82(1)(ბ³) (funded pension exempt); 2025 and 2026")]
        else
          [charge .pit "Income tax on wages (20 %)" amt id (fun b => divR .halfUp (2000 * b) BP)
            (event := s!"income {idx + 1} (wages)")
            (statute := "Tax Code of Georgia art. 80(1), 81(1) (20 %); Law 3303 art. 3(2) non-participant; 2025 and 2026")]
      | .selfEmployment =>
        [charge .pit "Income tax on self-employment income (20 %)" amt id (fun b => divR .halfUp (2000 * b) BP)
          (event := s!"income {idx + 1} (selfEmployment)")
          (statute := "Tax Code of Georgia art. 80(1), 81(1) (20 %); Law 3303 art. 3(3) voluntary pension; 2025 and 2026")]
      | .pension =>
        [charge .pit "Income tax on state pension (exempt)" amt (fun _ => 0) (fun _ => 0)
          (event := s!"income {idx + 1} (pension)")
          (statute := "Tax Code of Georgia art. 82(1)(ბ): state pension exempt; 2025 and 2026")]
      | .royalty | .services | .other =>
        [charge .pit s!"Income tax on {inc.kind.name} (20 %)" amt id (fun b => divR .halfUp (2000 * b) BP)
          (event := s!"income {idx + 1} ({inc.kind.name})")
          (statute := "Tax Code of Georgia art. 80(1), 81(1): Georgian-source income 20 %; 2025 and 2026")]

/-- Tax Code art. 131(1), 2025 and 2026: ordinary interest paid by a resident company to a natural person.
The exclusions in art. 131(5), (8), (9) are explicit payer facts; an explicit `interestSource`
is left to the 1.x PIT calculation. -/
def companyInterest (g : CanonGlobal) : List Charge :=
  let p := (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«interest».name
  let py := TaxKernel.K.«payer».str p
  if g.entity == .company || g.household.interest ≤ 0 ||
      !(py == "company" || py == "individual" || py == "fund" || py == "other") || !TaxKernel.K.«payerResident».bool p false ||
      TaxKernel.K.«interestSource».str g.household.raw != "" ||
      TaxKernel.K.«licensedFinancialInstitution».bool p false || TaxKernel.K.«listedDebt».bool p false ||
      TaxKernel.K.«fizEnterprise».bool p false then [] else
    [flatCharge .pit "Income tax on interest paid by a resident" (divR .halfUp (500 * pos g.household.interest) BP)
      (base := pos g.household.interest) (statute := "Tax Code of Georgia art. 131(1), (3), (5), (8), (9): 5% at source, final; 2025 and 2026")]

/-- True when the household/primary adult is explicitly a foreign citizen (`nationality` ≠ `"GE"` or `national: false`). -/
def isForeignCitizen (g : CanonGlobal) : Bool :=
  let hJ := g.household.raw
  let a0 := (TaxKernel.K.«adults».arr hJ).toList.getD 0 Lean.Json.null
  let nH := TaxKernel.K.«nationality».str hJ
  let nA := TaxKernel.K.«nationality».str a0
  (nH != "" && nH != "GE") || (nA != "" && nA != "GE") ||
    !TaxKernel.K.«national».bool hJ true || !TaxKernel.K.«national».bool a0 true

/-- Tax Code arts. 80(7)-(8), 81(1), 81(3¹)-(3³), 82(1)(ღ),(ძ¹) (verified identical in 2025 and 2026):
natural-person gambling winnings and slot-machine/systemic-electronic operator GGR (`gambling[]`, absent -> []). -/
def gamblingPitCharges (g : CanonGlobal) : List Charge :=
  let foreignCit := isForeignCitizen g
  (TaxKernel.K.«gambling».arr g.raw).toList.zipIdx.flatMap fun (j, idx) =>
    let kind := TaxKernel.K.«kind».str j
    let role := TaxKernel.K.«role».str j
    let stakes := pos (TaxKernel.K.«stakes».int j)
    let win := pos (TaxKernel.K.«winnings».int j)
    let ev := s!"gambling {idx + 1} ({kind})"
    if role == "operator" then
      if kind == "gamingMachine" || kind == "online" then
        let ggr := pos (stakes - win)
        if ggr == 0 then [] else
        if kind == "online" && TaxKernel.K.«foreign».bool j false then
          [charge .pit "Income tax on online gambling operator GGR (foreign-citizen players, 5 %)" ggr id (fun b => divR .halfUp (500 * b) BP)
            (event := ev)
            (statute := "Tax Code of Georgia art. 81(3³): systemic-electronic gambling operator GGR from foreign citizens 5 %; 2025 and 2026")]
        else
          [charge .pit s!"Income tax on {kind} gambling operator GGR (20 %)" ggr id (fun b => divR .halfUp (2000 * b) BP)
            (event := ev)
            (statute := "Tax Code of Georgia art. 80(7), 81(3¹): slot-machine/systemic-electronic gambling operator GGR 20 %; 2025 and 2026")]
      else []
    else
      if win == 0 then [] else
      if kind == "lottery" then
        if win ≤ 1000 then
          [charge .pit "Income tax on lottery winnings ≤ GEL 1,000 (exempt)" win (fun _ => 0) (fun _ => 0)
            (event := ev)
            (statute := "Tax Code of Georgia art. 82(1)(ღ): lottery winnings ≤ GEL 1,000 exempt; 2025 and 2026")]
        else
          [charge .pit "Income tax on lottery winnings > GEL 1,000 (20 %)" win id (fun b => divR .halfUp (2000 * b) BP)
            (event := ev)
            (statute := "Tax Code of Georgia art. 81(1), 82(1)(ღ): lottery winnings > GEL 1,000 taxed at 20 %; 2025 and 2026")]
      else if kind == "online" && foreignCit then
        [charge .pit "Income tax on online gambling winnings (foreign citizen, exempt)" win (fun _ => 0) (fun _ => 0)
          (event := ev)
          (statute := "Tax Code of Georgia art. 82(1)(ძ¹): foreign citizen systemic-electronic gambling winnings/withdrawal exempt; 2025 and 2026")]
      else if kind == "online" || kind == "gamingMachine" then
        [charge .pit s!"Income tax on {kind} gambling withdrawal (5 %)" win id (fun b => divR .halfUp (500 * b) BP)
          (event := ev)
          (statute := "Tax Code of Georgia art. 80(8), 81(3²): slot-machine/systemic-electronic gambling withdrawal 5 %; 2025 and 2026")]
      else if kind == "bingo" || kind == "promotion" || kind == "raffle" then
        [charge .pit s!"Income tax on {kind} winnings (20 %)" win id (fun b => divR .halfUp (2000 * b) BP)
          (event := ev)
          (statute := "Tax Code of Georgia art. 81(1), 154(1)(e): gambling/promotional winnings 20 %; 2025 and 2026")]
      else []

def capital : Family :=
  { name := "Income tax on capital income and gains (routed)", covers := [],
    run := fun args g _ =>
      if g.entity == .company then [] else
      (g.disposals.zipIdx.flatMap fun (d, i) =>
        let dispJ := (TaxKernel.K.«disposals».arr g.raw).toList.getD i Lean.Json.null
        disposalCharge d i (disposalHeldOver g d i 24) (disposalHeldOver g d i 6)
          (TaxKernel.K.«foreign».bool dispJ false) (TaxKernel.K.«incomeTaxExempt».bool dispJ false))
      ++ extraIncomeCharges args g
      ++ companyInterest g
      ++ gamblingPitCharges g }

def capitalUnsupported (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  (if g.disposals.isEmpty then [] else
    ["capital gains: art. 82(1)(უ³) NBG-recognized organized-market share exemption and 2-year post-economic-activity-use test (art. 82(1)(ვ.გ) note) not modelled"])
  ++ (let gs := (TaxKernel.K.«gambling».arr g.raw).toList
      if gs.any fun j =>
        let k := TaxKernel.K.«kind».str j; let r := TaxKernel.K.«role».str j
        if r == "operator" then !(k == "gamingMachine" || k == "online")
        else !(k == "lottery" || k == "online" || k == "gamingMachine" || k == "bingo" || k == "promotion" || k == "raffle")
      then ["gambling: physical casino/betting/other winnings or non-slot/non-online operator gambling not computed (rate depends on systemic-electronic vs physical tournament rules, arts. 80-82)"]
      else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (disposalCharge { kind := .home, proceeds := 200000, cost := 100000, heldMonths := 12 } 0).map (·.due) == [5000]
#guard (disposalCharge { kind := .home, proceeds := 200000, cost := 100000, heldMonths := 25 } 0).map (·.due) == [0]
#guard (disposalCharge { kind := .vehicle, proceeds := 50000, cost := 30000, heldMonths := 6 } 0).map (·.due) == [1000]
#guard (disposalCharge { kind := .vehicle, proceeds := 50000, cost := 30000, heldMonths := 7 } 0).map (·.due) == [0]
#guard (disposalCharge { kind := .listedShares, proceeds := 200000, cost := 100000, heldMonths := 12 } 0).map (·.due) == [20000]
#guard (disposalCharge { kind := .listedShares, proceeds := 200000, cost := 100000, heldMonths := 25 } 0).map (·.due) == [0]
#guard (disposalCharge { kind := .business, proceeds := 200000, cost := 100000, heldMonths := 36 } 0).map (·.due) == [20000]
#guard (extraIncomeCharges [] { id := "t", household := { id := "t" }, incomes := [{ kind := .royalty, amount := 10000, foreign := false }] }).map (·.due) == [2000]
#guard (extraIncomeCharges [] { id := "t", household := { id := "t" }, incomes := [{ kind := .dividend, amount := 10000, foreign := true }] }).map (·.due) == [0]
#guard (extraIncomeCharges [] { id := "t", year := 2025, household := { id := "t", adults := [{ age := 35 }] }, incomes := [{ kind := .wages, amount := 10000, foreign := false }] }).map (·.due) == [200, 1960]
#guard (extraIncomeCharges [] { id := "t", year := 2025, household := { id := "t", adults := [{ age := 67 }] }, incomes := [{ kind := .wages, amount := 10000, foreign := false }] }).map (·.due) == [2000]
#guard (extraIncomeCharges [] { id := "t", year := 2026, household := { id := "t", adults := [{ age := 67 }] }, incomes := [{ kind := .wages, amount := 10000, foreign := false }] }).map (·.due) == [200, 1960]
#guard (extraIncomeCharges [] { id := "t", household := { id := "t" }, incomes := [{ kind := .selfEmployment, amount := 10000, foreign := false }] }).map (·.due) == [2000]
#guard (extraIncomeCharges [] { id := "t", household := { id := "t" }, incomes := [{ kind := .pension, amount := 10000, foreign := false }] }).map (·.due) == [0]
#guard heldOverMonthsDate "2023-07-01" "2025-07-01" 24 == false
#guard heldOverMonthsDate "2023-06-30" "2025-07-01" 24 == true
#guard heldOverMonthsDate "2025-01-01" "2025-07-01" 6 == false
#guard heldOverMonthsDate "2024-12-31" "2025-07-01" 6 == true

/-! O2B probe pins (Tax Code arts. 80-82, 130-131; law/ge_gitlaw_tc81_82_2025.txt, law/me1_tc131_2026_11_22.txt). -/
private def o2bT (s : String) : CanonGlobal := match Lean.Json.parse s with | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default) | .error _ => default
-- provenance: statute (art. 130(1),(3): dividends 5 %, final; 5 % of 123457 = 6172.85 -> half-up 6173)
#guard (extraIncomeCharges [] { id := "t", year := 2026, household := { id := "t", year := 2026, adults := [{ age := 40 }] }, incomes := [{ kind := .dividend, amount := 123457 }] }).map (·.due) == [6173]
-- provenance: statute (art. 81(2): residential rent 5 %; 6172.85 -> 6173)
#guard (extraIncomeCharges [] { id := "t", year := 2026, household := { id := "t", year := 2026, adults := [{ age := 40 }] }, incomes := [{ kind := .rent, amount := 123457 }] }).map (·.due) == [6173]
-- provenance: statute (art. 131(1),(3): interest paid by a resident company 5 %; 6173)
#guard (extraIncomeCharges [] (o2bT "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"incomes\":[{\"kind\":\"interest\",\"amount\":123457,\"payer\":\"company\",\"payerResident\":true}]}")).map (·.due) == [6173]
-- provenance: statute (art. 82(1)(ღ): lottery winnings up to GEL 1,000 exempt; above, art. 81(1) 20 %: 20 % of 1001 = 200.2 -> 200)
#guard (gamblingPitCharges (o2bT "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"gambling\":[{\"kind\":\"lottery\",\"winnings\":1000}]}")).map (·.due) == [0]
#guard (gamblingPitCharges (o2bT "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"gambling\":[{\"kind\":\"lottery\",\"winnings\":1001}]}")).map (·.due) == [200]
-- provenance: statute (art. 80(8), 81(3²): systemic-electronic gambling withdrawal 5 %; 6173)
#guard (gamblingPitCharges (o2bT "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"gambling\":[{\"kind\":\"online\",\"winnings\":123457}]}")).map (·.due) == [6173]
-- provenance: statute (art. 81(3³): online operator GGR from foreign-citizen players 5 %; art. 81(3¹) slot-machine GGR 20 %: 24691.4 -> 24691)
#guard (gamblingPitCharges (o2bT "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"gambling\":[{\"role\":\"operator\",\"kind\":\"online\",\"foreign\":true,\"stakes\":223457,\"winnings\":100000}]}")).map (·.due) == [6173]
#guard (gamblingPitCharges (o2bT "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"gambling\":[{\"role\":\"operator\",\"kind\":\"gamingMachine\",\"stakes\":223457,\"winnings\":100000}]}")).map (·.due) == [24691]

end GeGlobal
