import GrGlobal.Pit

/-!
# GR 2025: capital gain on securities

* 1100 Gains of individuals on securities (disposals): ΚΦΕ ν. 4172/2013 άρθρα 42(1), 43, official codification ΑΔΑ Ε7ΔΠΗ-Φ32 (06.04.2026). Listed shares require at least 0.5 % holding and acquisition from 1 January 2009; the listed venue is represented by the canonical listedShares kind.


## 1100 Φόρος υπεραξίας από μεταβίβαση μετοχών
Source: official KFE codification ΑΔΑ Ε7ΔΠΗ-Φ32, 06.04.2026, arts. 42(1)(β), 43; held SHA-256 167f10cf4bf77f297d3dc9736a090c3a1c0d922cd617985478a30edc78441f39. Art. 42: «ποσοστό τουλάχιστον μισό τοις εκατό (0,5%)» and «αποκτηθεί από την1η Ιανουαρίου 2009 και εξής». Art. 43: «δεκαπέντε τοις εκατό (15%)».
* unlisted shares 15 %; listed shares 15 % only with holding ≥ 0.5 % and acquisition from 2009, when those facts are known
* 4400 share-sale tax from the January 2024 settlement window: ν. 5073/2023 art. 50
  «ένα τοις χιλίοις (1‰) στις πωλήσεις μετοχών εισηγμένων ... που λειτουργεί στην Ελλάδα»;
  ν. 4799/2021 art. 112(b) «υπολογίζεται επί της αξίας πώλησης των μετοχών και βαρύνει τον πωλητή».
  Greek venue and statutory exception facts are absent from the generic listedShares disposal, so this charge remains unassessed.
-/

namespace GrGlobal.Capital
open TaxKernel TaxKernel.Global

/-- ΚΦΕ arts. 42(1), 43: personal gain tax applies to natural-person sellers; 15 % rate. -/
def p6cgSecSel (d : Disposal) : Bool :=
  match d.kind with
  | .listedShares => d.stakeBp ≥ 50 && d.acquiredYear ≥ 2009
  | .unlistedShares => true
  | .bonds => true
  | _ => false
def p6cgSecBase (ds : List Disposal) : Int := divR .down (10000 * pos (isum ((ds.filter p6cgSecSel).map (·.gain)))) BP
def p6cgSecTax (b : Int) : Int := (Schedule.flat 1500).tax {} b
def p6cgCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company || g.disposals.isEmpty then [] else
  [charge .pit "Φόρος υπεραξίας από μεταβίβαση μετοχών (securities)" (isum ((g.disposals.filter p6cgSecSel).map (·.gain))) (fun _ => p6cgSecBase g.disposals) (fun _ => p6cgSecTax (p6cgSecBase g.disposals)) (event := "disposals 2025") (statute := "ΚΦΕ (ν. 4172/2013) άρθρα 42(1), 43 (15 %)")]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1100 Φόρος υπεραξίας από μεταβίβαση μετοχών", covers := [],
     run := fun args g prev =>
       p6cgCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["GR 1100 securities gains: official KFE codification ΑΔΑ Ε7ΔΠΗ-Φ32 (06.04.2026), arts. 42(1), 43; listed-share stake and acquisition-year conditions applied"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.disposals.any (fun d => d.kind == .listedShares && d.stakeBp ≥ 50 && d.acquiredYear == 0) then ["1100 listed-share acquisition year is unknown; article 42(1) charge for that disposal is not computed"] else [])
  ++ (if g.disposals.any (fun d => d.kind == .listedShares) then
        ["4400 share-sale tax under ν. 2579/1998 art. 9(2), as amended by ν. 5073/2023 art. 50: Greek trading-venue and statutory-exception facts are absent; charge not assessed"] else [])
  ++ (if g.disposals.any (·.kind.isRealEstate) then ["1100 real estate gains (tax suspended) not modelled"] else [])
  ++ (if g.disposals.any (fun d => !(d.kind.isShares || d.kind == .bonds || d.kind.isRealEstate)) then ["1100 gains on other assets (business, vehicles, other) not modelled"] else [])

#guard p6cgSecTax (p6cgSecBase [{ kind := .listedShares, proceeds := 150000, cost := 50000, heldMonths := 12, stakeBp := 50, acquiredYear := 2009 }]) == 15000
#guard p6cgSecBase [{ kind := .listedShares, proceeds := 150000, cost := 50000, stakeBp := 49, acquiredYear := 2020 }] == 0
#guard p6cgSecBase [{ kind := .listedShares, proceeds := 150000, cost := 50000, stakeBp := 50, acquiredYear := 2008 }] == 0
#guard p6cgSecBase [{ kind := .listedShares, proceeds := 50000, cost := 150000 }] == 0

end GrGlobal.Capital
