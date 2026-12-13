import MeGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# ME 2025 and 2026: gains of individuals on shares and property (1100), reviewer G1 (2026-11-23)

Poreska uprava, Zakon o porezu na dohodak fizičkih lica (published 12.1.2026, consolidated through 160/25), čl. 37f(1): „akcije i druge vlasničke hartije od vrijednosti”; ordinary debt securities are not equity securities. Čl. 50a: „godišnje po stopi od 15%”. Scope unchanged by the May 2026 amendment (čl. 1–2). Both tax years.
For ordinary priced domestic listed-share sales the annual return offsets losses of the same individual in the same tax period. ZPDFL čl. 37h: „u istom poreskom periodu”; GPP-FL Dodatak C, red 9: „Ako je iznos ukupnog kapitalnog gubitka ... veći ... upisuje se nula”. Mixed or unclassified portfolios with a listed-share loss are not valued. Other in-scope asset classes retain their previous positive-gain estimate without indexation or personal exemptions.
-/

namespace MeGlobal.Capital
open TaxKernel TaxKernel.Global

def name : String := "Porez na kapitalni dobitak (15 %)"
def statute : String := "Zakon o porezu na dohodak fizičkih lica čl. 37a(1), 37f(1), 50a: real estate and equity gains; 15 % annually"

/-- The disposals the tax reaches. -/
def inScope (d : Disposal) : Bool := d.kind.isShares || d.kind.isRealEstate

/-- Each positive gain of an in-scope disposal (losses are not offset: the rule was not read). -/
def gains (ds : List Disposal) : Int := isum ((ds.filter inScope).map fun d => pos d.gain)

def tax (x : Int) : Int := divR .down (1500 * pos x) BP

def priorCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company || (g.disposals.filter inScope).isEmpty then [] else
  [charge .pit name (isum ((g.disposals.filter inScope).map (·.gain))) (fun _ => gains g.disposals) tax
     (event := "disposals") (onDisposal := true) (statute := statute)]

abbrev SaleRecord := Disposal × Lean.Json

def usesAnnualShares (g : CanonGlobal) : Bool :=
  g.entity == .household && g.disposals.any (fun item => item.kind == .listedShares && item.proceeds < item.cost)

def specialSaleFacts (record : Lean.Json) : Bool :=
  match record.getObj? with
  | .error _ => true
  | .ok fields => fields.toList.any fun (key, value) =>
    !["id", "kind", "proceeds", "cost", "costs", "heldMonths", "acquiredYear", "person", "listed", "stakeBp",
      "acquired", "acquisitionDate", "date", "issuer"].contains key &&
    !(key == "indexBp" && value == Lean.toJson (10000 : Nat)) &&
    ![Lean.Json.null, .bool false, Lean.toJson (0 : Nat), .str "", .arr #[], Lean.Json.mkObj []].contains value

def saleDateYear (year : Nat) (record : Lean.Json) : Option Nat :=
  match (record.getObjVal? TaxKernel.K.«date».name).toOption with
  | none => some year
  | some (.str value) => if validDate value then dateYear? value else none
  | _ => none

def annualResults (g : CanonGlobal) : List (List Charge × List String) :=
  let raw := TaxKernel.K.«disposals».arr g.raw
  let sales : List SaleRecord := g.disposals.zipIdx.filterMap fun (item, index) =>
    if inScope item then some (item, raw[index]?.getD Lean.Json.null) else none
  if sales.any (fun row => row.1.person >= g.household.adults.length ||
      ((row.2.getObjVal? TaxKernel.K.«person».name).toOption.any fun value => value.getNat?.toOption != some row.1.person)) then
    [([], ["1100 disposals: seller not identified for the annual capital loss calculation"])] else
  let sellers := (sales.map (fun row => row.1.person)).eraseDups
  sellers.map fun seller => Id.run do
    let owned := sales.filter (fun row => row.1.person == seller)
    let note := s!"1100 disposals, adult {seller + 1}: same-period taxable gains and losses not determined for this seller"
    if owned.any (fun row => (saleDateYear g.year row.2).isNone) then return ([], [note])
    let records := owned.filter (fun row => saleDateYear g.year row.2 == some g.year)
    if records.isEmpty then return ([], [])
    let event := if sellers.length == 1 then "disposals" else s!"disposals (adult {seller + 1})"
    if records.any (fun row => specialSaleFacts row.2) then return ([], [note])
    let items := records.map (·.1)
    if !(items.any (fun item => item.kind == .listedShares && item.proceeds < item.cost)) then
      let result := (priorCharges { g with disposals := items }).map (fun line => { line with event := event, onDisposal := true })
      let warnings := if items.any (fun item => !item.kind.isShares || item.gain < 0) then
        [s!"1100 disposals, adult {seller + 1}: other asset basis, personal exemptions and other losses not fully modelled"] else []
      return (result, warnings)
    if records.any (fun row => row.1.kind != .listedShares || row.1.cost <= 0 || row.1.proceeds <= 0 || row.1.costs != 0) then
      return ([], [note])
    let net := pos (isum (items.map (·.gain)))
    return ([charge .pit name (gains items) (fun _ => net) tax (event := event)
      (statute := "Zakon o porezu na dohodak fizičkih lica čl. 2, 7, 37a, 37f, 37h, 50a: kapitalni gubitak ... u istom poreskom periodu; GPP-FL dodatak C red 9; godišnje po stopi od 15%")], [])

def charges (g : CanonGlobal) : List Charge :=
  if usesAnnualShares g then (annualResults g).flatMap (·.1) else priorCharges g

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1100 Gains of individuals on shares and property (reviewer G1)", covers := [],
     run := fun args g prev => charges g }]

def absent : List Absent :=
  []

def notes : List String := []

set_option linter.unusedVariables false in
def priorUnsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .household && !(g.disposals.filter inScope).isEmpty then
    ["1100 Porez na kapitalni dobitak (15 %): personal exceptions, special basis rules and losses outside the reviewed listed-share case are not applied in this estimate"] else [])
  ++ (if g.entity == .household && g.disposals.any (fun d => !inScope d && d.kind != .bonds) then
    ["1100 Porez na kapitalni dobitak (15 %): disposals of other assets not taxed by this family (not read)"] else [])

def unsupported (args : List String) (g : CanonGlobal) : List String :=
  if !usesAnnualShares g then priorUnsupported args g else
  (annualResults g).flatMap (·.2) ++
  (if g.disposals.any (fun item => !inScope item && item.kind != .bonds) then
    ["1100 non-equity, non-property asset outside the assessed personal disposal categories"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard tax 100000 == 15000
#guard gains [{ kind := .listedShares, proceeds := 300000, cost := 200000 }, { kind := .home, proceeds := 500000, cost := 400000, costs := 10000 }] == 190000
#guard tax (gains [{ kind := .listedShares, proceeds := 300000, cost := 200000 }, { kind := .home, proceeds := 500000, cost := 400000, costs := 10000 }]) == 28500
-- a loss is not offset; out-of-scope disposals are not taxed
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard gains [{ kind := .unlistedShares, proceeds := 100000, cost := 150000 }, { kind := .land, proceeds := 200000, cost := 100000 }] == 100000
#guard gains [{ kind := .deposits, proceeds := 100000, cost := 50000 }, { kind := .pensionFund, proceeds := 100000, cost := 50000 }] == 0
#guard (charges { id := "h", household := { id := "h" }, disposals := [{ kind := .realEstate, proceeds := 1000000, cost := 600000 }] }).map (·.due) == [60000]
#guard (charges { id := "h", household := { id := "h" } }).length == 0

end MeGlobal.Capital
