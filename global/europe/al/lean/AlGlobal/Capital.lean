import AlGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import AlGlobal.FamilyIds

/-!
# AL 2025 and 2026: individual financial-instrument gains

Ligji nr.29/2023, neni16(1): "diferenca midis çmimit në shitje dhe çmimit në blerje";
"Çdo shpenzim ... përfshihet në çmimin e blerjes dhe në çmimin e shitjes dhe nuk
shtohet apo zbritet përkatësisht." Inputs are the statutory prices, including
direct costs; the separate costs field is not deducted again for securities.
Neni16(2): "një humbje e tillë mund të kompensohet ... instrumenteve financiare
të tjera në të njëjtin vit tatimor." The pool is per person and input tax year;
property and crypto are outside it. No loss carryforward is introduced.
Neni24(3)(b): "çdo zë tjetër i të ardhurave nga investimi 15%."
Both year keys use this family: held official dated versions 2025-03-13 and
2026-01-30 of tatimi-mbi-te-ardhurat/neni-016.md, SHA256 respectively
in albania-law.git; official act https://qbz.gov.al/eli/ligj/2023/03/30/29,
9d1f3594b10c4c21ab5e3ab7969f0faadefa7e260adece8b56c767b06a7cc6da and
aa2fceb172eda6c162680fbd3b7155b7033412000174f796578c7d15bfdf1549.
Neni24 dated versions have SHA256
e201cf7954ea97800efbbbad518afbee1531cf8f6bbe87f6923971dfe47a2e4d.
Official Instruction26 of8Sep2023, consolidated through Instruction9 of12Mar2026,
16.1/16.3: share loss10000 plus bond gain15000 gives base5000 and tax750;
purchase10000/sale12000 gives base2000/tax300 without a separate broker adjustment.
https://tatime.gov.al/wp-content/uploads/2026/09/Udhezimi-nr-26-date-8.9.2023-Per-tatimin-mbi-te-ardhuart.pdf
SHA256908874e6fdeea0aafc8e7cdd4d905784040360c74d35be2d87d16068aaf527a4.
Declared sale prices and acquisition bases must already satisfy article16(4)/(5),
including trading documents and gift/inheritance receipt valuation; documents are
not checked here. Explicit foreign/nonresident/exceptional transactions and date
conflicts retain previous arithmetic pending source and input classification.
The inherited property calculation and its unread exemptions are preserved.
-/

namespace AlGlobal.Capital
open TaxKernel TaxKernel.Global

def name : String := "Tatimi mbi fitimin kapital (15 %)"
def statute : String := "Ligji nr.29/2023, neni16(1)-(2),24(3)(b); official dated texts2025-03-13/2026-01-30; Udhëzim26/8.9.2023 §16.1,16.3 (updated through9/12.3.2026). Property: inherited calculation, annual exemption review pending."

/-- Declared financial instruments covered by the read securities rule. -/
def financial (d : Disposal) : Bool := d.kind.isShares || d.kind == .bonds
def inScope (d : Disposal) : Bool := financial d || d.kind.isRealEstate
def priceGain (d : Disposal) : Int := d.proceeds - d.cost

/-- Article16(2): financial losses stay with the person; property stays separate. -/
def gains (ds : List Disposal) : Int :=
  let fs := ds.filter financial
  let owners := (fs.map (·.person)).eraseDups
  isum (owners.map fun p => pos (isum ((fs.filter (fun d => d.person == p)).map priceGain)))
    + isum ((ds.filter (fun d => d.kind.isRealEstate)).map fun d => pos d.gain)

/-- Preserve previous arithmetic for explicitly exceptional or conflicting inputs. -/
def exceptional (j : Lean.Json) : Bool :=
  TaxKernel.K.«nonResident».bool j || TaxKernel.K.«foreign».bool j || TaxKernel.K.«liquidation».bool j ||
  TaxKernel.K.«reorganisation».bool j || TaxKernel.K.«ownCompanyLiquidationGain».int j != 0 ||
  TaxKernel.K.«liquidationGain».int j != 0 || TaxKernel.K.«event».str j == "liquidation"

def ordinaryOwner (g : CanonGlobal) (p : Nat) : Bool :=
  !exceptional g.raw && !exceptional g.household.raw &&
  !((TaxKernel.K.«adults».arr g.household.raw).toList.zipIdx.any fun (a,i) => i == p && exceptional a) &&
  !((TaxKernel.K.«disposals».arr g.raw).toList.any fun j =>
    TaxKernel.K.«person».nat j == p &&
    (exceptional j ||
      (TaxKernel.K.«year».nat j != 0 && TaxKernel.K.«year».nat j != g.year) ||
      (TaxKernel.K.«date».str j != "" && !(TaxKernel.K.«date».str j).startsWith (toString g.year ++ "-"))))

def selected (g : CanonGlobal) (d : Disposal) : Bool :=
  d.kind.isRealEstate || d.kind.isShares || (d.kind == .bonds && ordinaryOwner g d.person)

def taxable (g : CanonGlobal) : Int :=
  gains (g.disposals.filter fun d => !financial d || ordinaryOwner g d.person) +
  isum ((g.disposals.filter fun d => d.kind.isShares && !ordinaryOwner g d.person).map fun d => pos d.gain)

def tax (x : Int) : Int := divR .down (1500 * pos x) BP

/-- L057 (reviewer D11): the typed identity of the capital-gains charge (Liquidation selects it by this id). -/
def gainsId : ChargeId := ⟨"al.capitalGains"⟩

def charges (g : CanonGlobal) : List Charge :=
  if g.entity == .company || (g.disposals.filter (selected g)).isEmpty then [] else
  [(charge .pit name (isum ((g.disposals.filter (selected g)).map fun d =>
     if financial d && ordinaryOwner g d.person then priceGain d else d.gain))
     (fun _ => taxable g) tax (event := "disposals") (onDisposal := true) (statute := statute)).withId gainsId]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1100 Gains of individuals on shares and property (reviewer G1)", id := some AlGlobal.FamilyIds.fam1100GainsOfIndividualsOnSharesAndProp, covers := [],
     run := fun args g prev => charges g }]

def absent : List Absent :=
  []

def notes : List String := []

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .household && !(g.disposals.filter inScope).isEmpty then
    ["1100: ordinary shares/bonds use statutory prices and same-person/year financial losses. Trading documents, gift/inheritance receipt bases and property exemptions are not verified; explicit foreign/nonresident/exceptional/date-conflict inputs retain previous arithmetic."] else [])
  ++ (if g.entity == .household && g.disposals.any (fun d => !inScope d) then
    ["1100 Tatimi mbi fitimin kapital (15 %): disposals of other assets not taxed by this family (not read)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard tax 100000 == 15000
#guard gains [{ kind := .listedShares, proceeds := 300000, cost := 200000 }, { kind := .home, proceeds := 500000, cost := 400000, costs := 10000 }] == 190000
#guard tax (gains [{ kind := .listedShares, proceeds := 300000, cost := 200000 }, { kind := .home, proceeds := 500000, cost := 400000, costs := 10000 }]) == 28500
-- a securities loss does not reduce property income; other assets remain outside this family
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard gains [{ kind := .unlistedShares, proceeds := 100000, cost := 150000 }, { kind := .land, proceeds := 200000, cost := 100000 }] == 100000
#guard gains [{ kind := .deposits, proceeds := 100000, cost := 50000 }, { kind := .pensionFund, proceeds := 100000, cost := 50000 }] == 0
#guard (charges { id := "h", household := { id := "h" }, disposals := [{ kind := .realEstate, proceeds := 1000000, cost := 600000 }] }).map (·.due) == [60000]
#guard (charges { id := "h", household := { id := "h" } }).length == 0

end AlGlobal.Capital
