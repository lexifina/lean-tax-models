import GrGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# GR 2025: capital gain on securities

* 1100 Gains of individuals on securities (disposals): ΚΦΕ ν. 4172/2013 άρθρα 42(1), 43, official codification ΑΔΑ Ε7ΔΠΗ-Φ32 (06.04.2026). Listed shares require at least 0.5 % holding and acquisition from 1 January 2009; the listed venue is represented by the canonical listedShares kind.


## 1100 Φόρος υπεραξίας από μεταβίβαση μετοχών (pass 6)
Source: official KFE codification ΑΔΑ Ε7ΔΠΗ-Φ32, 06.04.2026, arts. 42(1)(β), 43; held SHA-256 167f10cf4bf77f297d3dc9736a090c3a1c0d922cd617985478a30edc78441f39. Art. 42: «ποσοστό τουλάχιστον μισό τοις εκατό (0,5%)» and «αποκτηθεί από την1η Ιανουαρίου 2009 και εξής». Art. 43: «δεκαπέντε τοις εκατό (15%)».
* unlisted shares 15 %; listed shares 15 % only with holding ≥ 0.5 % and acquisition from 2009, when those facts are known
* 4400 share-sale tax from the January 2024 settlement window: ν. 5073/2023 art. 50
  «ένα τοις χιλίοις (1‰) στις πωλήσεις μετοχών εισηγμένων ... που λειτουργεί στην Ελλάδα»;
  ν. 4799/2021 art. 112(b) «υπολογίζεται επί της αξίας πώλησης των μετοχών και βαρύνει τον πωλητή».
  The raw disposal supplies listedMarketCountry, listedMarketType and any gr_shareSaleExempt legal classification; missing venue/value facts are reported as unassessed.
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
  [charge .pit "Φόρος υπεραξίας από μεταβίβαση μετοχών (securities)" (isum ((g.disposals.filter p6cgSecSel).map (·.gain))) (fun _ => p6cgSecBase g.disposals) (fun _ => p6cgSecTax (p6cgSecBase g.disposals)) (event := "disposals 2025") (onDisposal := true) (statute := "ΚΦΕ (ν. 4172/2013) άρθρα 42(1), 43 (15 %)")]

/-- Recorded listed-share sales; listing venue describes the security, not the place of execution. -/
def rawShareSales (g : CanonGlobal) : List Lean.Json :=
  ((TaxKernel.K.«disposals».arr g.raw).toList).filter (fun d => TaxKernel.K.«kind».str d == "listedShares")

/-- ν.2579/1998 art.9(2)(a)-(b): a Greek regulated market or MTF and a recorded sale value.
    A missing price needs the statutory closing-price basis, which is not supplied by a gain alone. -/
def shareSaleReady (d : Lean.Json) : Bool :=
  TaxKernel.K.«listedMarketCountry».str d == "GR" &&
    (TaxKernel.K.«listedMarketType».str d == "regulatedMarket" || TaxKernel.K.«listedMarketType».str d == "multilateralTradingFacility") &&
    (d.getObjValAs? Int "proceeds").isOk

/-- ν.5073/2023 arts.50,59(9), from January2024 settlements: «ένα τοις χιλίοις (1‰)».
    ν.4799/2021 art.112(b): «επί της αξίας πώλησης ... βαρύνει τον πωλητή».
    The special-exemption status is a caller-supplied legal classification under art.9(2)(a)'s last sentence.
    Official sources: https://api.et.gr/apilaw/1/2023/5073/pdf SHA256 a8b1bad639b3e5cb073f8552d44b37a5e9a8fc6c85cd451e8879ac06bdde442f;
    Gazette A78/18.05.2021 art.112, held gr/law/fek_a78_2021_n4799.pdf SHA256 8a138fe365cd9a2a2dd7dc1bd5622ec385fc66e8bdded1f18b7b110732a43f3c. -/
def shareSaleBase (g : CanonGlobal) : Int :=
  if g.year < 2024 then 0 else
    isum (((rawShareSales g).filter (fun d => shareSaleReady d && !TaxKernel.K.«gr_shareSaleExempt».bool d)).map
      (fun d => pos (TaxKernel.K.«proceeds».int d)))

def shareSaleCharges (g : CanonGlobal) : List Charge :=
  let base := shareSaleBase g
  if base ≤ 0 then [] else
    [flatCharge .transactions "Φόρος Πώλησης μετοχών" (divR .halfUp base 1000)
      (event := "listed-share sales") (base := base)
      (statute := "ν.2579/1998 art.9(2)(a)-(b), ν.4799/2021 art.112, ν.5073/2023 arts.50,59(9): 1‰ of proceeds; Greek regulated-market/MTF listing; stated special exemption respected")]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1100 Φόρος υπεραξίας από μεταβίβαση μετοχών", covers := [],
     run := fun args g prev => p6cgCharges g },
   { name := "4400 Φόρος Πώλησης μετοχών", covers := [.transactions],
     run := fun _ g _ => shareSaleCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["GR 1100 securities gains: official KFE codification ΑΔΑ Ε7ΔΠΗ-Φ32 (06.04.2026), arts. 42(1), 43; listed-share stake and acquisition-year conditions applied"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.disposals.any (fun d => d.kind == .listedShares && d.stakeBp ≥ 50 && d.acquiredYear == 0) then ["1100 listed-share acquisition year is unknown; article 42(1) charge for that disposal is not computed"] else [])
  ++ (if (rawShareSales g).any (fun d => !shareSaleReady d) || (g.year < 2024 && !(rawShareSales g).isEmpty) then
        ["4400 share-sale tax incomplete: supported sales require recorded proceeds, listedMarketCountry=GR and listedMarketType=regulatedMarket or multilateralTradingFacility, from2024 onward. Other listings and missing-price closing-value assessments are uncomputed; they are not treated as exempt."] else [])
  ++ (if g.household.capitalGains != 0 && g.disposals.isEmpty then
        ["4400 share-sale tax unassessed from aggregate capitalGains: ν.2579/1998 art.9(2) uses gross sale proceeds and listing-venue facts, not the gain or the ΚΦΕ0.5% income-tax threshold."] else [])
  ++ (if g.disposals.any (·.kind.isRealEstate) then ["1100 real estate gains (tax suspended) not modelled"] else [])
  ++ (if g.disposals.any (fun d => !(d.kind.isShares || d.kind == .bonds || d.kind.isRealEstate)) then ["1100 gains on other assets (business, vehicles, other) not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p6cgSecTax (p6cgSecBase [{ kind := .listedShares, proceeds := 150000, cost := 50000, heldMonths := 12, stakeBp := 50, acquiredYear := 2009 }]) == 15000
#guard p6cgSecBase [{ kind := .listedShares, proceeds := 150000, cost := 50000, stakeBp := 49, acquiredYear := 2020 }] == 0
#guard p6cgSecBase [{ kind := .listedShares, proceeds := 150000, cost := 50000, stakeBp := 50, acquiredYear := 2008 }] == 0
#guard p6cgSecBase [{ kind := .listedShares, proceeds := 50000, cost := 150000 }] == 0

end GrGlobal.Capital
