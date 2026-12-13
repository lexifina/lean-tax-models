import AlGlobal.Pit
import TaxKernel.Global2.TransferX
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# AL 2025: Wealth family not reached (grade C)

* 4300 Inheritance and gift tax (Ligji për tatimin mbi të ardhurat (dhuratat dhe trashëgimia 15 %)): tried not read in the P6 pass; would unlock: the act's 2025 classes, allowances and tariff (or a provision showing the tax is not levied)
* 4200 Net wealth tax (none recorded): tried not read in the P6 pass; would unlock: the act's 2025 rates and allowances (or a provision showing no wealth tax is levied)


## 4300 Tatimi mbi trashëgiminë dhe dhuratat (pass 6)
Source: PwC Worldwide Tax Summaries, Albania, Individual - Other taxes, accessed 2025-06-13 (an archived copy; `law/pwc_indother_wb2025.txt`).
* inheritance / gift: 15 %, gross (no cost deduction)
* exempt: legal heirs of 1st and 2nd order; siblings
* exempt thresholds: immovables ALL 5 000 000; movables ALL 1 000 000
-/

namespace AlGlobal.Wealth
open TaxKernel TaxKernel.Global

/-- Ligji për tatimin mbi të ardhurat (15 %; heirs of the first and second order and siblings exempt) -/
def p6trashClass : Relation → Nat
  | _ => 0
def p6trash : InheritanceTax :=
  { name := "Tatimi mbi trashëgiminë dhe dhuratat", classOf := p6trashClass,   classes := [{ allowance := 1000000, sched := Schedule.flat 1500 }],   exemptRelations := [.spouse, .child, .parent, .sibling], lookbackYears := 0 }

-- provenance: property (well-formedness of the parameter record)
theorem p6trash_valid : TaxKernel.Global.InheritanceTax.wf p6trash = true := by decide

/-- Law29/2023 Art60(6),(7)(a)-(b),(9), forcefrom2024 Art72.
Official https://tatime.gov.al/wp-content/uploads/2026/09/Ligj-Nr.-29-2023-Per-Tatimin-mbi-te-Ardhurat-i-ndryshuar.pdf
Guidance26/2023 section60 confirms the higher nominal/market value is the entire15%base
when the acquisition is taxable; the1m movable/5m immovable limits exclude low acquisitions.
Single ordinary resident acquisition, with net declared value equal to nominal and market value. -/
def ordinaryScope25 (g : CanonGlobal) : Bool :=
  -- Art60(6),(7)(b),(9),Art72, both2025/2026: "15%, pa zbritjen e ndonjë kostoje".
  (g.year == 2025 || g.year == 2026) && g.transfers.length == 1 && TaxKernel.K.«resident».bool g.raw &&
  TaxKernel.K.«singleAcquisitionInTaxYear».bool g.raw && TaxKernel.K.«netAcquisitionEqualsDeclaredValue».bool g.raw &&
  (transfersX g).all (fun tx =>
    (tx.1.relation == .sibling || tx.1.relation == .unrelated) && tx.1.prior.isEmpty &&
    (tx.2.assetKind == some .deposits || tx.2.assetKind == some .home))

/-- Ligji 29/2023 neni 60 (7) (b): "deri në 5 000 000 lekë për tatimpagues për pasuritë e paluajtshme dhe deri në
1 000 000 lekë për pasuritë e luajtshme"; neni 60 (9): "është 15%, pa zbritjen e ndonjë kostoje". -/
def immovableLimit : Int := 5000000
def movableLimit : Int := 1000000
def ratePct : Int := 15

def ordinaryCharges25 (g : CanonGlobal) : List Charge :=
  (transfersX g).map fun (t, x) =>
    let value := pos t.statutoryValue
    let limit := if x.assetKind == some .home then immovableLimit else movableLimit
    let due := if t.relation == .sibling || value ≤ limit then 0 else value * ratePct / 100
    let event := if t.kind == .gift then "gift 1" else "inheritance 1"
    charge .estate "Tatimi mbi trashëgiminë dhe dhuratat" value id (fun _ => due)
      (event := event)
      (statute := "Law29/2023Art60(6),(7)(a)-(b),(9),Art72; Guidance26/2023section60:15%entirevalue when not exempt;1m movable/5m immovable exclusion; sibling exempt")

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4300 Tatimi mbi trashëgiminë dhe dhuratat", covers := [.estate],
     run := fun args g prev =>
       if ordinaryScope25 g then ordinaryCharges25 g else p6trash.charges g.transfers "Ligji për tatimin mbi të ardhurat (15 %; heirs of the first and second order and siblings exempt)" }]

def absent : List Absent :=
  []

def notes : List String := ["AL 4300 Tatimi mbi trashëgiminë dhe dhuratat: PwC WWTS Individual - Other taxes, 2025-06-13 (an archived copy) (grade B)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  []
  ++ (if !g.transfers.isEmpty && !ordinaryScope25 g then ["4300 the ALL 1 000 000 movable-asset threshold is applied to the whole transfer (immovable assets: ALL 5 000 000); grandchildren taken as taxable (the order of heirs is not in the source)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p6trash.tax { kind := .inheritance, value := 100000, relation := .spouse } == 0
#guard p6trash.tax { kind := .inheritance, value := 1000000, relation := .spouse } == 0
#guard p6trash.tax { kind := .inheritance, value := 100000, relation := .child } == 0
#guard p6trash.tax { kind := .inheritance, value := 1000000, relation := .child } == 0
#guard p6trash.tax { kind := .inheritance, value := 100000, relation := .sibling } == 0
#guard p6trash.tax { kind := .inheritance, value := 1000000, relation := .sibling } == 0
#guard p6trash.tax { kind := .inheritance, value := 100000, relation := .unrelated } == 0
#guard p6trash.tax { kind := .inheritance, value := 1000000, relation := .unrelated } == 0

-- O3C literal pins: begin
-- provenance: statute (law/AL_income_29_2023.txt sha256 73ae478714cc8e5f, offset 123425, Ligji 29/2023 neni 60 (9): "është 15%, pa zbritjen e ndonjë kostoje"; neni 60 (7)(b) movable limit 1 000 000): gift of deposits 7 654 321 from an unrelated donor: 15 % x 7 654 321 = 1 148 148.15 -> 1 148 148
#guard (ordinaryCharges25 { id := "o3c", year := 2026, household := { id := "o3c" }, transfers := [{ kind := .gift, value := 7654321, relation := .unrelated }], raw := Lean.Json.mkObj [("transfers", Lean.Json.arr #[Lean.Json.mkObj [("kind", "gift"), ("value", 7654321), ("relation", "unrelated"), ("assetKind", "deposits")]])] }).map (·.due) == [1148148]
-- O3C literal pins: end

end AlGlobal.Wealth
