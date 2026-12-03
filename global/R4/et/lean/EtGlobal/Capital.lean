import R4Common
import R4Common.Dated
import EtTax.Basic

/-! # ET 2025: Capital (P3-P7; generated from specs/pkgs/et.json)

Schedule D dividend income tax (10 % to 6 August 2025, 15 % from 7 August) (Federal Income Tax Proclamation 979/2016 art. 57 as replaced by Income Tax (Amendment) Proclamation 1395/2025 (Negarit Gazette No. 64, 1 September 2025), Schedule D effective 7 August 2025 (art. 4(2)) [text version: Proclamation No. 1395/2025 as published (Federal Negarit Gazette No. 64, 1 September 2025); to 6 August 2025 the Proclamation No. 979/2016 rate (10 %); split by the income record's date]): art. 57(1) (new): a resident deriving a dividend is liable at 15 % of the gross dividend, for Schedule D tax collected from 7 August 2025 (art. 4 (2)); before, the Proclamation 979/2016 rate of 10 %. The rate is read from the dividend's date; an undated dividend is not computed (incomplete).

Schedule D interest income tax (10 % from 7 August 2025) (Proclamation 979/2016 art. 56, renumbered art. 58 and replaced by Proclamation 1395/2025, effective 7 August 2025 [text version: Proclamation No. 1395/2025 as published (Federal Negarit Gazette No. 64, 1 September 2025); interest dated before 7 August 2025 (Proclamation No. 979/2016 art. 56) not computed]): art. 58(1) (new): a resident deriving interest is liable at 10 % of the gross interest. -/

namespace EtGlobal
open TaxKernel TaxKernel.Global

def divTaxPeriods : List R4.DatedRate := [{ rateBp := 1000, validFrom := "", validTo := "2025-08-07", statute := "Proclamation 979/2016 (dividends 10 %), to 6 August 2025" }, { rateBp := 1500, validFrom := "2025-08-07", validTo := "", statute := "Proclamation 979/2016 art. 57 as replaced by Proclamation 1395/2025 (15 %), Schedule D tax collected from 7 August 2025 (art. 4 (2))" }]

/-- Raw `incomes` array from either top-level `g.raw` or nested `g.household.raw`
    (top-level takes precedence when non-empty). -/
def rawIncomes (g : CanonGlobal) : List Lean.Json :=
  let top := (arrField g.raw "incomes").toList
  if !top.isEmpty then top else (arrField g.household.raw "incomes").toList

/-- Parsed `incomes` list from either top-level `g.incomes` or nested `g.household.raw`. -/
def allIncomes (g : CanonGlobal) : List Income :=
  if !g.incomes.isEmpty then g.incomes
  else (arrField g.household.raw "incomes").toList.map parseIncome

def datedRateOfRaw (ps : List R4.DatedRate) (g : CanonGlobal) (j : Lean.Json) : Option R4.DatedRate :=
  match R4.recordDayOr g j with
  | some d => R4.DatedRate.at ps d
  | none => R4.DatedRate.undated ps g.year

def divTax : Family :=
  let base := R4.datedFinalWhtFamily .dividend "Schedule D dividend income tax (10 % to 6 August 2025, 15 % from 7 August)" divTaxPeriods
  { base with
    run := fun args g previous =>
      if !g.incomes.isEmpty then base.run args g previous
      else if g.entity == .company then []
      else
        let raws := rawIncomes g
        ((allIncomes g).zipIdx.filter (fun (x, _) => x.kind == .dividend && !x.foreign)).filterMap (fun (x, i) =>
          (datedRateOfRaw divTaxPeriods g (raws.getD i Lean.Json.null)).map (fun p =>
            charge .pit "Schedule D dividend income tax (10 % to 6 August 2025, 15 % from 7 August)" x.amount id
              (fun y => divR .down (p.rateBp * pos y) BP) (event := s!"income {i + 1} (dividend)")
              (statute := p.statute))) }

def divTaxNotes (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  let raws := rawIncomes g
  ((allIncomes g).zipIdx.filter (fun (x, _) => x.kind == .dividend && !x.foreign)).filterMap fun (_, i) =>
    if (datedRateOfRaw divTaxPeriods g (raws.getD i Lean.Json.null)).isSome then none else
    some s!"1100 Schedule D dividend income tax (10 % to 6 August 2025, 15 % from 7 August): income {i + 1} (dividend): no date given and the rate changed on 7 August 2025 (10 -> 15 %, Proclamation 1395/2025 art. 4 (2)) (incomplete)" 

def divTaxT (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- dated 2025-01-01: 10 %
#guard ((divTax.run [] (divTaxT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"incomes\":[{\"kind\":\"dividend\",\"amount\":1000000,\"date\":\"2025-01-01\"}]}") []).map (·.due)) == [100000]
-- dated 2025-08-07: 15 %
#guard ((divTax.run [] (divTaxT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"incomes\":[{\"kind\":\"dividend\",\"amount\":1000000,\"date\":\"2025-08-07\"}]}") []).map (·.due)) == [150000]

def intTaxPeriods : List R4.DatedRate := [{ rateBp := 1000, validFrom := "2025-08-07", validTo := "", statute := "Proclamation 979/2016 art. 58 (renumbered) as replaced by Proclamation 1395/2025 (10 %), Schedule D tax collected from 7 August 2025 (art. 4 (2))" }]

/-- Proclamation 979/2016 art. 56(1)(a): "በገንዘብ ተቋማት ገንዘቡን በቁጠባ
    አስቀምጦ ... 5% (አምስት በመቶ)" on gross interest from savings deposits.
    Official Federal Negarit Gazette 18 August 2016,
    SHA-256 29e01d8decc53e3938c71070835c1a94b8abf53ebfff0995ffa839525b90e981,
    https://www.mor.gov.et/domestic-proclamations. This pre-amendment rule is scoped to
    key 2025 from 8 July through 6 August, an explicit bank payer (`payer = "bank"`), and
    either `instrument = "savingsDeposit"` or omitted `instrument` (standard bank deposit
    interest record; explicit non-savings instruments remain excluded). Reads both top-level
    `incomes` and nested `household.incomes`. From 7 August 2025 and in key 2026,
    Proclamation 1395/2025 arts. 2(21),4(2) apply "የወለድ ገቢ ላይ 10% (አስር በመቶ)" instead. -/
def earlySavingsTyped (g : CanonGlobal) (i : Nat) : Bool :=
  let j := (rawIncomes g).getD i Lean.Json.null
  let validDay := match R4.recordDayOr g j with
    | some d => R4.inWin "2025-07-08" "2025-08-07" d
    | none => false
  let instrument := strField j "instrument"
  g.year == 2025 && strField j "payer" == "bank" && validDay &&
    (instrument == "savingsDeposit" || instrument == "")

def intTax : Family :=
  let base := R4.datedFinalWhtFamily .interest "Schedule D interest income tax (10 % from 7 August 2025)" intTaxPeriods
  { base with run := fun args g previous =>
      let raws := rawIncomes g
      let incs := allIncomes g
      let ordinary :=
        if !g.incomes.isEmpty then base.run args g previous
        else if g.entity == .company then []
        else
          (incs.zipIdx.filter (fun (x, _) => x.kind == .interest && !x.foreign)).filterMap fun (x, i) =>
            (datedRateOfRaw intTaxPeriods g (raws.getD i Lean.Json.null)).map fun p =>
              charge .pit "Schedule D interest income tax (10 % from 7 August 2025)" x.amount id
                (fun y => divR .down (p.rateBp * pos y) BP) (event := s!"income {i + 1} (interest)")
                (statute := p.statute)
      if g.companyOnly || g.entity == .company then ordinary else
        ordinary ++ ((incs.zipIdx.filter (fun (x, i) =>
          x.kind == .interest && !x.foreign && earlySavingsTyped g i)).map fun (x, i) =>
            charge .pit "Schedule D savings-deposit interest (5 %)" x.amount id
              (fun y => divR .down (500 * pos y) BP) (event := s!"income {i + 1} (interest)")
              (statute := "Proclamation 979/2016 art. 56(1)(a), applicable before 7 August 2025 under 1395/2025 art. 4(2)")) }

def intTaxNotes (g : CanonGlobal) : List String :=
  if g.companyOnly || g.entity == .company then [] else
  let raws := rawIncomes g
  ((allIncomes g).zipIdx.filter (fun (x, _) => x.kind == .interest && !x.foreign)).filterMap fun (_, i) =>
    if (datedRateOfRaw intTaxPeriods g (raws.getD i Lean.Json.null)).isSome || earlySavingsTyped g i then none else
    some s!"1100 Schedule D interest income tax: income {i + 1} (interest): date or savings-deposit facts not established (incomplete)"

def intTaxT (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- dated 2025-08-07: 10 %
#guard ((intTax.run [] (intTaxT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"incomes\":[{\"kind\":\"interest\",\"amount\":1000000,\"date\":\"2025-08-07\"}]}") []).map (·.due)) == [100000]
-- nested household.incomes bank interest: 5 % on 2025-08-06, 10 % on 2025-08-07 and in 2026; non-savings instrument excluded pre-7 Aug
#guard ((intTax.run [] (intTaxT "{\"id\":\"t\",\"year\":2025,\"date\":\"2025-08-06\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}],\"incomes\":[{\"kind\":\"interest\",\"payer\":\"bank\",\"person\":0,\"amount\":1008000,\"date\":\"2025-08-06\"}]}}") []).map (·.due)) == [50400]
#guard ((intTax.run [] (intTaxT "{\"id\":\"t\",\"year\":2025,\"date\":\"2025-08-07\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}],\"incomes\":[{\"kind\":\"interest\",\"payer\":\"bank\",\"person\":0,\"amount\":1008000,\"date\":\"2025-08-07\"}]}}") []).map (·.due)) == [100800]
#guard ((intTax.run [] (intTaxT "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}],\"incomes\":[{\"kind\":\"interest\",\"payer\":\"bank\",\"person\":0,\"amount\":1008000}]}}") []).map (·.due)) == [100800]
#guard ((intTax.run [] (intTaxT "{\"id\":\"t\",\"year\":2025,\"date\":\"2025-08-06\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}],\"incomes\":[{\"kind\":\"interest\",\"payer\":\"bank\",\"instrument\":\"bond\",\"person\":0,\"amount\":1008000,\"date\":\"2025-08-06\"}]}}") []).map (·.due)) == []

/-- Raw `disposals` array from either top-level `g.raw` or nested `g.household.raw`
    (top-level takes precedence when non-empty). -/
def rawDisposals (g : CanonGlobal) : List Lean.Json :=
  let top := (arrField g.raw "disposals").toList
  if !top.isEmpty then top else (arrField g.household.raw "disposals").toList

/-- Parsed `disposals` list from either top-level `g.disposals` or nested `g.household.raw`. -/
def allDisposals (g : CanonGlobal) : List Disposal :=
  if !g.disposals.isEmpty then g.disposals
  else (arrField g.household.raw "disposals").toList.map parseDisposal

/-- Federal Income Tax Proclamation 979/2016 art. 59(1),(4),(6), as amended by
    Proclamation 1395/2025 art. 2(23), renumbered art. 61(2),(3),(7): an individual
    taxable share gain is taxed at "15% (አስራ አምስት በመቶ)"; the gain includes
    "የዋጋ ንረት ማስተካከያ 30% (ሠሊሳ በመቶ)". From 7 August 2025 per art. 4(2).
    Held official Gazettes 18 August 2016,
    SHA-256 29e01d8decc53e3938c71070835c1a94b8abf53ebfff0995ffa839525b90e981,
    and 1 September 2025,
    SHA-256 aab1118b602dc387fa5aecdf53d9f48bc4d4d604c11050fb031383504dc214f5,
    https://www.mor.gov.et/domestic-proclamations. The Ministry income-tax register archived
    22 October 2026 lists both in force; 1434/2026 amends tax administration.
    Before 7 August 2025 Proclamation 979/2016 art. 59(2)(b),(3),(7)(c) taxes
    shares as class B at “፴% (ሠላሳ በመቶ)” on gains over their unindexed cost.
    Scope: one individual and one listed-share disposal, unindexed cost from
    8 July to 6 August 2025 and explicitly supplied 130% basis from 7 August.
    A two-adult household must name the disposal's valid adult person index;
    no incidental costs. A household capital-gain aggregate equal to the positive
    typed gain does not prevent that disposal being charged once; the aggregate's
    composition remains explicitly unpriced. Unequal aggregates, company reorganizations,
    other assets, unconfirmed basis, multiple disposals and losses are not computed.
    The ordinary household input is an individual's own listed shares. -/
def shareGainEarly (g : CanonGlobal) : Bool :=
  let rawDisposal := (rawDisposals g).headD Lean.Json.null
  g.year == 2025 && match R4.recordDayOr g rawDisposal with
    | some d => R4.inWin "2025-07-08" "2025-08-07" d
    | none => false

def shareGainEligible (g : CanonGlobal) : Bool :=
  let rawDisposal := (rawDisposals g).headD Lean.Json.null
  let basisSupplied := match rawDisposal.getObjVal? "indexBp" with | .ok _ => true | _ => false
  -- fixer 3, 2 Dec: on the 2026 key (EFY 2019, from 8 July 2026) every disposal is after 7 August 2025, dated or not
  let afterChange := match R4.recordDayOr g rawDisposal with
    | some d => R4.inWin "2025-08-07" "" d
    | none => decide (g.year ≥ 2026)
  match allDisposals g with
  | [d] =>
    let early := shareGainEarly g
    let factor : Int := if early then 10000 else 13000
    let adjusted := divR .down (factor * d.cost) BP
    let gain := pos (d.proceeds - adjusted)
    -- 979/2016 art. 59(1) and 1395/2025 art. 2(23), new 61(2)-(3):
    -- one individual's own disposal, with explicit person for two adults.
    let explicitPerson := match rawDisposal.getObjVal? "person" with
      | .ok p => p == Lean.toJson d.person
      | _ => false
    let owner := (g.household.adults.length == 1 && d.person == 0) ||
      (g.household.adults.length == 2 && explicitPerson && decide (d.person < g.household.adults.length))
    !g.companyOnly && g.entity != .company && (g.year == 2025 || g.year == 2026) &&
      -- 2026-11-30: 1395/2025 art. 2(23), new art. 61(7): "“taxable asset” means shares, bonds and buildings" (any
      -- shares, listed or not), and new art. 61(3) fixes the "30% (Thrity percent) inflation adjustment" itself, so from
      -- 7 August 2025 an unstated basis is the statutory 130 % (an explicit `indexBp` must still be 13000).
      owner && (d.kind == .listedShares || d.kind == .unlistedShares || d.kind == .bonds) &&
      (g.household.capitalGains == 0 || (decide (0 < gain) && g.household.capitalGains == gain)) &&
      ((early && d.indexBp == 10000) || (afterChange && (!basisSupplied || d.indexBp == 13000))) &&
      decide (0 < d.cost) && d.costs == 0 && decide (adjusted ≤ d.proceeds)
  | _ => false

def shareGainFamily : Family :=
  { name := "1100 Schedule D individual listed-share gain", covers := [],
    run := fun _ g _ =>
      if shareGainEligible g then
        let d := (allDisposals g).headD default
        let early := shareGainEarly g
        let basisBp : Int := if early then 10000 else 13000
        let rateBp : Int := if early then 3000 else 1500
        let gain := pos (d.proceeds - divR .down (basisBp * d.cost) BP)
        [charge .pit (if d.kind == .listedShares then "Schedule D individual listed-share gain" else "Schedule D individual share or bond gain") gain id
          (fun x => divR .down (rateBp * pos x) BP)
          (event := if d.kind == .listedShares then "disposal 1 (listedShares)" else if d.kind == .bonds then "disposal 1 (bonds)" else "disposal 1 (unlistedShares)")
          (statute := if early then "Proclamation 979/2016 art. 59(2)(b),(3),(7)(c); 30% before 7 August 2025 under 1395/2025 art. 4(2)" else "Proclamation 979/2016 art. 59 as amended by 1395/2025 art. 2(23), new art. 61(2)-(3),(7); from 7 August 2025 under art. 4(2)")]
      else [] }

def shareGainNotes (g : CanonGlobal) : List String :=
  if !g.companyOnly && g.entity != .company &&
      (allDisposals g).any (fun d => d.kind == .listedShares || d.kind == .unlistedShares || d.kind == .bonds) then
    if !shareGainEligible g then
      ["1100 Schedule D share or bond disposal: date, adjusted basis, individual ownership, loss or multiple-disposal facts outside modelled scope (incomplete)"]
    else if g.household.capitalGains != 0 then
      ["1100 Schedule D household capital-gain aggregate: composition and any other gains or losses not established; only identified listed-share disposal computed (incomplete)"]
    else []
  else []

/-- Federal Proclamation 979/2016 art. 15(1),(5)-(7): individual building rent
    less permitted expenses; for a taxpayer not required to keep and not keeping
    books, “ከመሳሪያ ኪራይ ከሚገኘው ጠቅላላ ገንዘብ ላይ ሃምሳ በመቶ” and qualifying
    fees. The annual individual schedule in 1395/2025 art. 2(8), new art. 14(2),
    applies from 8 July 2025 under art. 4(3) and in 2026. Held official Gazettes:
    mor_proc_979.pdf SHA-256 29e01d8decc53e3938c71070835c1a94b8abf53ebfff0995ffa839525b90e981;
    et_proc1395_2025.pdf SHA-256 aab1118b602dc387fa5aecdf53d9f48bc4d4d604c11050fb031383504dc214f5;
    https://www.mor.gov.et/domestic-proclamations. 2026 Ministry income-tax register
    archived 22 October 2026 lists both in force. The building and net or books
    facts are explicit household input flags. One domestic typed rent item with an
    explicit valid adult person index identifies its taxpayer; no household rent
    aggregate or additional typed rent is accepted, to prevent double counting or
    applying the progressive schedule to incomplete annual income. -/
def typedRentEligible (g : CanonGlobal) : Bool :=
  let rs := (allIncomes g).zipIdx.filter (fun (i, _) => i.kind == .rent)
  match rs with
  | [(i, n)] =>
    let raw := (rawIncomes g).getD n Lean.Json.null
    let explicitPerson := match raw.getObjVal? "person" with
      | .ok p => p == Lean.toJson i.person
      | _ => false
    !g.companyOnly && g.entity != .company && (g.year == 2025 || g.year == 2026) &&
      !i.foreign && explicitPerson && decide (i.person < g.household.adults.length) &&
      decide (0 < i.amount) && g.household.rentalIncome == 0 &&
      (g.household.bool? "etRentalBuilding").getD false &&
      ((g.household.bool? "etRentalIncomeIsNet").getD false ||
       (g.household.bool? "etRentalNotRequiredAndNoBooks").getD false)
  | _ => false

def typedRentFamily : Family :=
  { name := "1100 Schedule B individual typed building rent", covers := [],
    run := fun _ g _ =>
      if typedRentEligible g then
        let i := ((allIncomes g).filter (fun x => x.kind == .rent)).headD default
        let net := (g.household.bool? "etRentalIncomeIsNet").getD false
        let fees := pos ((g.household.int? "etRentalGovernmentFees").getD 0)
        [charge .pit "Schedule B individual typed building rent" i.amount
          (fun x => if net then pos x else pos (divR .down (pos x) 2 - fees))
          EtTax.taxAnnual (event := "typed building rent")
          (statute := "Proclamation 979/2016 arts. 13,15(1),(5)-(7); 1395/2025 art. 2(8), new art. 14(2); from 8 July 2025 under art. 4(3)")]
      else [] }

/-- Rental coverage under Proclamation 979/2016 art. 13(1), art. 15(1),(5)-(7),
and 1395/2025 art. 2(8), new art. 14(2). Held Federal Negarit Gazettes 18 August
2016 and 1 September 2025: see EtTax.Basic for source URLs, hashes and rates.
Unqualified typed rental records do not enter the household calculation. An unqualified household
rental amount inherits the household model's existing warning at the global level.
The same coverage limit applies to 2025 and 2026. -/
def rentalCoverageNotes (g : CanonGlobal) : List String :=
  let typed := if (allIncomes g).any (fun i => i.kind == .rent && i.amount != 0) && !typedRentEligible g then
    ["1100 Schedule B typed rental income: not modelled (incomplete)"] else []
  let missing := (EtTax.out g.household).unsupported.any (fun s => s.startsWith "Schedule B rental:")
  let household := if !g.companyOnly && g.entity != .company && missing then
    ["1100 Schedule B household rental: required building, net or books, and ownership facts are not established (incomplete)"] else []
  typed ++ household

def capitalNotes (g : CanonGlobal) : List String :=
  rentalCoverageNotes g ++ shareGainNotes g ++ divTaxNotes g ++ intTaxNotes g

end EtGlobal
