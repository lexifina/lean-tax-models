import PeGlobal.Pit
import PeGlobal.Shared.LegalFacts
import TaxKernel.Keys
import TaxKernel.KeyRead
import PeGlobal.FamilyIds

/-!
# PE 2025: capital income and gains of households (1100), stacked on the 1.x model

The 1.x model (vendored unchanged; its statute sources and grades are in its own `results/summary.json`) taxes the
household's `interest`, `dividends`, `rentalIncome` and `capitalGains` (the contract: gains on long-held listed
shares). A global line's **additional** items of exactly those kinds (income items `interest`, `dividend`, `rent`;
disposals of listed shares held over 12 months) are routed into those fields and charged as the 1.x income tax with
them less the 1.x income tax without them (kernel `stackedTax`, DESIGN §6). Gains on real estate, unlisted shares and
short holdings, and other income kinds, need the country's own gains rules: listed as unsupported (not computed).

## Pass 11 (2026-11-21): second-category capital gains (LIR arts. 2, 21, 36, 52-A)

Source: LIR TUO (D.S. 179-2004-EF), SUNAT consolidated text, chapters I, IV, V, VI, VII (`pe/law/lir_cap*.txt`,
fetched 2026-11-21). The 1.x model ignores `capitalGains` (its own note), so the stacked route charged 0 for gains.
Now: an individual's gain on shares, bonds and other securities (art. 2 a), DL 1120) and on real estate other than
the casa habitación (art. 2, DL 945, "No constituye ganancia de capital gravable ... i) Inmuebles ocupados como
casa habitación"; movables excluded, ii)) is renta de segunda categoría: **art. 36** "se deducirá por todo
concepto el veinte por ciento (20%) del total de la renta bruta" (dividends excepted), securities losses offset in
the year only; **art. 52-A** "seis coma veinticinco por ciento (6,25%)" on the renta neta, i.e. 5 % of the gain.
Real-estate cost: **art. 21.1 a.1)** reajustado by the MEF index (`indexBp`). The art. 19 p) 5 UIT exemption was
repealed by DL 1120 (from 2013) and the Ley 30341 listed-share exemption was last extended to 31.12.2023 (Ley 31662):
neither applies in 2025. Per person (each seller's disposals). Listed (grade C or flagged): real estate acquired
before 2004 (DL 945 transitional rule, not held), habitualidad (art. 4), business sales.
-/

namespace PeGlobal.Capital
open TaxKernel TaxKernel.Global AmerCommon PeGlobal

def capF : Family := stackFamily pitOf "1.x model income tax on household interest, dividends, rentalIncome, capitalGains (stackedTax)"

/-- LIR art. 2 a): shares, participations, bonds and other securities (an individual's gain on them is always second
category: DL 1112, tercera disposición complementaria final). -/
def isSec (d : Disposal) : Bool := d.kind == .listedShares || d.kind == .unlistedShares || d.kind == .bonds
/-- Real estate, not the casa habitación (art. 2 i)); acquired before 2004: not charged here (listed, grade C). -/
def isRe (d : Disposal) : Bool :=
  (d.kind == .realEstate || d.kind == .land || (d.kind == .home && !d.mainHome)) && (d.acquiredYear == 0 || decide (d.acquiredYear ≥ 2004))
/-- Explicit flags must have the stated boolean value; absent uses the
existing ordinary-personal profile, malformed values remain uncomputed. -/
def acquisitionFlagOk (raw : Lean.Json) (key : String) (expected : Bool) : Bool :=
  match raw.getObjValD key with
  | .null => true
  | .bool b => b == expected
  | _ => false

def acquisitionTextOk (raw : Lean.Json) (key : String) : Bool :=
  match raw.getObjValD key with
  | .null => true
  | .str _ => true
  | _ => false

/-- D.L.945 first transitional provision: the existing acquisition date can
establish the same year boundary as acquiredYear. Both2025/26; a dated personal
domestic record needs valid, consistent acquisition/sale dates and a valid adult.
Numeric-year-only conventions are retained. Date-bearing profiles must validate;
source/conditions/hashes in owners/PE/acquisition_dates/LAW.json. -/
def acquisitionDisposals (g : CanonGlobal) : List Disposal :=
  if g.entity == .company || (g.year != 2025 && g.year != 2026) then g.disposals else
  g.disposals.zipIdx.map fun (d,n) =>
    if !(d.kind == .realEstate || d.kind == .land || (d.kind == .home && !d.mainHome)) then d else
    let raw := ((TaxKernel.K.«disposals».arr g.raw)[n]?).getD Lean.Json.null
    let adult := ((TaxKernel.K.«adults».arr g.household.raw)[d.person]?).getD Lean.Json.null
    let declared := raw.getObjValD TaxKernel.K.«acquiredYear».name
    let person := raw.getObjValD TaxKernel.K.«person».name
    let a := TaxKernel.K.«acquired».str raw
    let otherDate := TaxKernel.K.«acquisitionDate».str raw
    let s := if a == "" then otherDate else a
    let sold := TaxKernel.K.«date».str raw
    let unknown := { d with acquiredYear := 0 }
    if raw.getObjValD TaxKernel.K.«acquired».name == Lean.Json.null && raw.getObjValD TaxKernel.K.«acquisitionDate».name == Lean.Json.null then d else
    if (person != Lean.Json.null && SharedFacts.getInteger person != some (Int.ofNat d.person)) ||
        d.person >= g.household.adults.length || !acquisitionFlagOk raw "foreign" false ||
        !acquisitionFlagOk g.raw "resident" true || !acquisitionFlagOk g.household.raw "resident" true ||
        !acquisitionFlagOk adult "resident" true || !acquisitionFlagOk adult "taxResident" true ||
        !acquisitionTextOk raw "acquired" || !acquisitionTextOk raw "acquisitionDate" ||
        !acquisitionTextOk raw "date" || !SharedFacts.validDate s ||
        (a != "" && otherDate != "" && a != otherDate) ||
        (sold != "" && (!SharedFacts.validDate sold || !sold.startsWith s!"{g.year}-" || decide (sold < s))) then unknown else
    match ((s.splitOn "-").headD "").toNat? with
    | some y =>
      if y > g.year || (declared != Lean.Json.null &&
          SharedFacts.getInteger declared != some 0 && SharedFacts.getInteger declared != some (Int.ofNat y)) then unknown
      else { d with acquiredYear := y }
    | none => unknown

/-- National Peru income tax, 2025/2026, SUNAT TUO LIR arts. 6, 9(a), 51, 51-A.
Art. 9(a): "cuando los predios estén situados en el territorio de la República".
Art. 51: "la misma se sumará a la renta neta del trabajo o a la renta
neta empresarial de fuente peruana". An explicitly foreign immovable does not
use this domestic second-category schedule. Foreign net tax remains uncomputed.
Official URLs, version dates, hashes and conditions: owners/PE/foreign_immovable/LAW.json.
The existing raw source flag is retained by the input and composer; no new field. -/
def foreignImmovable (g : CanonGlobal) (d : Disposal) (n : Nat) : Bool :=
  (d.kind == .realEstate || d.kind == .land || d.kind == .home) &&
    (((TaxKernel.K.«disposals».arr g.raw)[n]?).getD Lean.Json.null).getObjValD TaxKernel.K.«foreign».name == Lean.Json.bool true

/-- Peru2025/26, LIR arts. 9(h), 10(e), 51 and 51-A. The existing raw
foreign assertion does not establish the registration/market/integration
conditions of the foreign-securities exception. Foreign net classification,
expenses and tax remain uncomputed, not exempt. Source dates/hashes/conditions:
owners/PE/foreign_securities/LAW.json. -/
def foreignSecurityDisposal (g : CanonGlobal) (d : Disposal) (n : Nat) : Bool :=
  isSec d && (((TaxKernel.K.«disposals».arr g.raw)[n]?).getD Lean.Json.null).getObjValD TaxKernel.K.«foreign».name == Lean.Json.bool true

def foreignSecurityDisposalUnresolved (g : CanonGlobal) : Bool :=
  g.entity != .company && (g.year == 2025 || g.year == 2026) &&
    g.disposals.zipIdx.any (fun (d,n) => foreignSecurityDisposal g d n &&
      (d.proceeds != 0 || d.cost != 0 || d.costs != 0))

def domesticDisposals (g : CanonGlobal) : List Disposal :=
  if g.entity == .company || (g.year != 2025 && g.year != 2026) then g.disposals else
  g.disposals.zipIdx.filterMap fun (d,n) =>
    if foreignImmovable g d n || foreignSecurityDisposal g d n then none else some d

def foreignDisposalUnresolved (g : CanonGlobal) : Bool :=
  g.entity != .company && (g.year == 2025 || g.year == 2026) &&
    g.disposals.zipIdx.any (fun (d,n) => foreignImmovable g d n &&
      (d.proceeds != 0 || d.cost != 0 || d.costs != 0))

/-- Peru, both 2025 and 2026. Reglamento LIR art. 1-A requires
"por lo menos dos (2) años" and qualifying use, with multiple-property and
co-owner rules. Existing mainHome reports a home fact, not every condition.
Full qualification is uncomputed; no exemption is inferred. Official sources,
versions, hashes and conditions: owners/PE/main_home_classification/LAW.json. -/
def mainHomeDisposal (d : Disposal) : Bool :=
  d.mainHome && (d.kind == .home || d.kind == .realEstate || d.kind == .land)

def mainHomeDisposalUnresolved (g : CanonGlobal) : Bool :=
  g.entity != .company && (g.year == 2025 || g.year == 2026) &&
    g.disposals.any (fun d => mainHomeDisposal d &&
      (d.proceeds != 0 || d.cost != 0 || d.costs != 0))

/-- Art. 21.1 a.1): real estate cost reajustado by the MEF index (`indexBp`). -/
def reGain (d : Disposal) : Int := d.proceeds - divR .down (d.cost * d.indexBp) BP - d.costs
/-- Renta bruta of one person: securities gains net of securities losses (art. 36, second paragraph: the same year
only), plus real-estate gains (a real-estate loss is not offset). -/
def brutaOf (ds : List Disposal) : Int :=
  pos (isum ((ds.filter isSec).map (·.gain))) + isum ((ds.filter isRe).map fun d => pos (reGain d))
/-- Art. 36: renta neta = renta bruta less 20 %. -/
def netaOf (b : Int) : Int := b - divR .down (2000 * b) BP
def cgTax (b : Int) : Int := divR .down (625 * netaOf b) BP

/-- Peru 2025/2026, Reglamento LIR art. 28-A(2):
"Se deducirá de la renta bruta por todo concepto el 20%" and
"Contra la renta neta del ejercicio ... se compensarán las pérdidas".
Losses affect only annual securities net income, never immovable income.
Sources, conditions and both-year review: owners/PE/securities_loss_review/LAW.json. -/
def securitiesGrossOf (ds : List Disposal) : Int :=
  isum ((ds.filter isSec).map fun d => pos d.gain)

def securitiesLossOf (ds : List Disposal) : Int :=
  isum ((ds.filter isSec).map fun d => pos (-d.gain))

def immovableGrossOf (ds : List Disposal) : Int :=
  isum ((ds.filter isRe).map fun d => pos (reGain d))

def capitalGrossOf (ds : List Disposal) : Int :=
  securitiesGrossOf ds + immovableGrossOf ds

def capitalNetOf (ds : List Disposal) : Int :=
  let losses := securitiesLossOf ds
  if losses == 0 then netaOf (capitalGrossOf ds) else
    pos (netaOf (securitiesGrossOf ds) - losses) + netaOf (immovableGrossOf ds)

def cgF : Family :=
  { name := "1100 rentas de segunda categoría: ganancias de capital (LIR arts. 2, 36, 52-A)", id := some PeGlobal.FamilyIds.fam1100RentasDeSegundaCategoriaGanancias, covers := [.pit],
    run := fun _ g _ =>
      let g := { g with disposals := acquisitionDisposals g }
      let g := { g with disposals := domesticDisposals g }
      if g.entity == .company then [] else
      -- D.L.945 first transitional provision (official23December2003, page257985):
      -- "siempre que la adquisición y enajenación ... se produzca a partir del 1.1.2004".
      -- On both read years, acquiredYear0 cannot establish that condition. It is
      -- an uncomputed fact, not an exemption; ordinary known acquisitions remain taxed.
      let ds0 := if g.year == 2025 || g.year == 2026 then
        g.disposals.filter fun d =>
          !mainHomeDisposal d &&
          !((d.kind == .realEstate || d.kind == .land || (d.kind == .home && !d.mainHome)) && d.acquiredYear == 0)
        else g.disposals
      ((ds0.map (·.person)).eraseDups.filterMap fun p =>
        let ds := ds0.filter (·.person == p)
        if ds.any (fun d => isSec d || isRe d) then some (p, ds) else none).map fun (p, ds) =>
        let currentYear := g.year == 2025 || g.year == 2026
        let b := if currentYear then capitalGrossOf ds else brutaOf ds
        charge .pit "Impuesto a la renta de segunda categoría: ganancias de capital (6,25 % de la renta neta)" b
          (if currentYear then fun _ => capitalNetOf ds else netaOf)
          (fun r => divR .down (625 * r) BP) (event := s!"person {p + 1} disposals") (statute := "LIR (TUO D.S. 179-2004-EF, SUNAT consolidated text) art. 2 a) (DL 1120: acciones, bonos y otros valores mobiliarios) and art. 2 (DL 945: inmuebles; \"No constituye ganancia de capital gravable ... i) Inmuebles ocupados como casa habitación del enajenante\"); art. 21.1 a.1) (costo computable reajustado por los índices de corrección monetaria); art. 36 (\"se deducirá por todo concepto el veinte por ciento (20%) del total de la renta bruta\"; losses on art. 2 a) assets offset in the year only); art. 52-A (\"seis coma veinticinco por ciento (6,25%)\")") }

def families : List Family := [capF, cgF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  let foreignUnresolved := foreignDisposalUnresolved g
  let foreignSecurityUnresolved := foreignSecurityDisposalUnresolved g
  let g := { g with disposals := acquisitionDisposals g }
  let g := { g with disposals := domesticDisposals g }
  (if g.entity == .company then [] else
  when foreignUnresolved "Foreign immovable disposal income unresolved: excluded from the domestic second-category capital-gains schedule. LIR arts. 6, 9(a), 51, 51-A and 53 require domicile, foreign net results, attributable expenses, annual aggregation and applicable tax settlement. No foreign tax or exemption computed; business classification, timing and credits remain unresolved. Official SUNAT texts read for 2025 and 2026."
  ++ when foreignSecurityUnresolved "Foreign securities disposal classification unresolved: excluded from the ordinary domestic second-category gross/loss pools. LIR arts. 9(h), 10(e), 51 and 51-A require actual source, domicile, annual foreign net results and expenses; the securities exception additionally requires qualifying registration and central-market or integration-agreement facts. Foreign net loss is not a direct domestic loss offset. No foreign tax, exemption or final liability computed; source/timing/credits remain unresolved. Official provisions read for 2025 and 2026."
  ++
  when (mainHomeDisposalUnresolved g) "Main-home immovable disposal classification unresolved: domestic second-category gain not computed. LIR art. 2 and Reglamento art. 1-A require seller category, at least two-year ownership, qualifying use, complete property ownership and applicable spouse, estate or co-owner shares. mainHome supplies only the existing home fact. No exemption or final liability inferred; other eligible disposals remain priced. Official provisions read for 2025 and 2026."
  ++ when (g.disposals.any fun d => d.kind == .business || d.kind == .pensionFund || d.kind == .deposits) "disposals of a business (negocios o empresas: third category, art. 2 b) 5)), pension-fund or deposit rights: not modelled (grade C); movables (vehicles, other) are outside the gain (art. 2 ii))"
  ++ when (g.disposals.any fun d => (d.kind == .realEstate || d.kind == .land || (d.kind == .home && !d.mainHome)) && d.acquiredYear != 0 && decide (d.acquiredYear < 2004)) (if g.year == 2025 || g.year == 2026 then
      "Real estate acquired before1January2004: outside this ordinary second-category computation under D.L.945 first transitional provision; original official publication23December2003 read26November2026. Business/habitual classifications require separate treatment."
    else "real estate acquired before 1.1.2004: outside the second-category gain (DL 945 transitional rule, text not held): not charged (grade C)")
  ++ when (g.disposals.any fun d => (d.kind == .realEstate || d.kind == .land || d.kind == .home) && d.acquiredYear == 0) (if g.year == 2025 || g.year == 2026 then
      "Real estate acquisition facts unresolved: second-category gain not computed. D.L.945 first transitional provision requires acquisition and disposal from1January2004; original official publication read26November2026. Numeric acquiredYear or a valid existing acquired/acquisitionDate is needed; missing/invalid/contradictory/future dates and foreign/nonresident/unplaced date-only profiles are not certified. No exemption inferred."
    else "real estate without an acquisition year: read as acquired from 2004")
  ++ when (decide ((g.disposals.filter isRe).length ≥ 3)) (if g.year == 2025 || g.year == 2026 then
      "Multiple declared immovable disposals: global record count does not establish statutory habituality. LIR art. 4 requires an eligible per-seller yearly count, prior-year status and the specified home, inherited-property, fiduciary, fund and parking/storage exclusions. Third-category assessment is not computed by this family."
    else "three or more real-estate sales in the year: habitualidad (LIR art. 4, third category) not modelled; taxed here as second category")
  ++ when ((g.year == 2025 || g.year == 2026) && g.disposals.any (fun d => isSec d && decide (d.gain < 0))) "Securities capital losses: ordinary reported losses are compensated after the gross-income deduction under Reglamento LIR art. 28-A and LIR art. 36; no property offset or later-year carry computed. Repurchase eligibility, matching issuer/rights/quantities, exempt transactions, fund attribution and foreign-source classification require additional facts and remain uncomputed."
  ++ when (g.disposals.any isSec) "securities: historical cost (DCT 3 of DL 972 valuation of pre-2009 shares not applied); art. 36 wash-sale rule not modelled; listed shares are also routed (1.x capitalGains, which the 1.x model ignores: 0)")
  ++ when (g.entity != .company && g.incomes.any fun i => i.kind != .interest && i.kind != .dividend && i.kind != .rent) "additional income items other than interest, dividends and rent: not taxed by this family"
  ++ when (g.entity != .company && (g.disposals.any isLongListed || g.incomes.any fun i => i.kind == .interest || i.kind == .dividend || i.kind == .rent)) "additional capital income is routed into the 1.x household totals and taxed as the 1.x model taxes them (its conventions: split between adults, long-held listed shares)"
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

example (args : List String) (c : HouseholdLine) : capF.run args (CanonGlobal.ofCanon c) [] = [] := stackFamily_legacy _ _ args c []
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (capF.run [] { id := "g", household := { id := "g" } } []).length == 0
-- 500,000 - 300,000 = 200,000; less 20 % = 160,000; x 6.25 % = 10,000 (5 % of the gain)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cgTax (brutaOf [{ kind := .realEstate, proceeds := 500000, cost := 300000, acquiredYear := 2010 }]) == 10000
-- securities: 40,000 gain - 20,000 loss = 20,000 -> 16,000 -> 1,000
#guard cgTax (brutaOf [{ kind := .listedShares, proceeds := 100000, cost := 60000 }, { kind := .unlistedShares, proceeds := 50000, cost := 70000 }]) == 1000
-- a real-estate loss does not offset a share gain: 50,000 -> 40,000 -> 2,500
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cgTax (brutaOf [{ kind := .realEstate, proceeds := 100000, cost := 150000 }, { kind := .listedShares, proceeds := 100000, cost := 50000 }]) == 2500
-- MEF index 1.25: 400,000 - 250,000 = 150,000 -> 120,000 -> 7,500
#guard cgTax (brutaOf [{ kind := .land, proceeds := 400000, cost := 200000, indexBp := 12500, acquiredYear := 2015 }]) == 7500
#guard isRe { kind := .home, proceeds := 10, cost := 5, mainHome := true } == false
#guard isRe { kind := .realEstate, proceeds := 10, cost := 5, acquiredYear := 2003 } == false
#guard ((cgF.run [] { id := "g", household := { id := "g" }, disposals := [{ kind := .realEstate, proceeds := 500000, cost := 300000, acquiredYear := 2010 }, { kind := .listedShares, proceeds := 10, cost := 5, person := 1 }] } []).map (·.due)) == [10000, 0]

end PeGlobal.Capital
