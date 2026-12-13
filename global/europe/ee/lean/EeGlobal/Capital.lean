import EeGlobal.Pit

/-!
# EE 2025 & 2026: 1100 Tulumaks kasult vara võõrandamisest (natural persons)

Official sources (Riigi Teataja XML):
* 2025: `baltic/ee/refs/tums_120122024005.xml` (in force 2025-01-01..2025-08-31, SHA-256 `335bdb4cb0a63b3930fd16fd9625185835e49658916776b327b91879f60cefc8`)
* 2026: `baltic/ee/refs/tums_118122025017.xml` (in force 2026-01-01, SHA-256 `ba5edcba84925862f84ca4a0e66c979bb8b8058567a73833a0e4af342612dc9d`)
* **TuMS § 1 (3), § 12 (1) p. 3, § 15 (1), § 50 (1)**: Chapter 3 (§§ 12-28²) taxes resident natural persons only; a resident company (`g.entity == .company`) is taxed only upon profit distribution under § 50 (1), not on asset disposals.
* **TuMS § 15 (5) p. 1**: personal residence (`eluruum, mida maksumaksja kuni võõrandamiseni kasutas oma elukohana`) exempt.
* **TuMS § 37 (1), § 39 (1)-(2)**: security/financial-asset losses offset security/financial-asset gains of the same period (§ 39 (1)), whereas real-estate losses are not deductible against other real-estate gains. Rate: **§ 4 (1)** `22%` in both 2025 and 2026.
-/

namespace EeGlobal.Capital
open TaxKernel TaxKernel.Global

/-- Tulumaksuseadus §§ 12 (1) p. 3, 15 (1), 15 (5) p. 1, 37 (1), 39 (1), 4 (1) (22 % in 2025 & 2026). -/
def p6cgSecSel (d : Disposal) : Bool := (d.kind.isShares || d.kind == .bonds)
def p6cgSecBase (ds : List Disposal) : Int := divR .down (10000 * pos (isum ((ds.filter p6cgSecSel).map (·.gain)))) BP
def p6cgSecTax (b : Int) : Int := (Schedule.flat 2200).tax {} b
def p6cgReSel (d : Disposal) : Bool := d.kind.isRealEstate && !d.mainHome
def p6cgReBase (ds : List Disposal) : Int := divR .down (10000 * isum ((ds.filter p6cgReSel).map (fun d => pos d.gain))) BP
def p6cgReTax (b : Int) : Int := (Schedule.flat 2200).tax {} b
def p6cgStatute : String :=
  "Tulumaksuseadus (`tums_120122024005.xml` / `tums_118122025017.xml`) §§ 12 (1) p. 3, 15 (1), 15 (5) p. 1 (elukoht exempt), 37 (1), 39 (1), 4 (1) (22 %)"

def p6cgCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company || g.disposals.isEmpty then [] else
  [charge .pit "Tulumaks kasult vara võõrandamisest (securities)" (isum ((g.disposals.filter p6cgSecSel).map (·.gain))) (fun _ => p6cgSecBase g.disposals) (fun _ => p6cgSecTax (p6cgSecBase g.disposals)) (event := "disposals") (onDisposal := true) (statute := p6cgStatute),
   charge .pit "Tulumaks kasult vara võõrandamisest (real estate)" (isum ((g.disposals.filter p6cgReSel).map (fun d => pos d.gain))) (fun _ => p6cgReBase g.disposals) (fun _ => p6cgReTax (p6cgReBase g.disposals)) (event := "disposals") (onDisposal := true) (statute := p6cgStatute)]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1100 Tulumaks kasult vara võõrandamisest", covers := [],
     run := fun args g prev =>
       p6cgCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["EE 1100 Tulumaks kasult vara võõrandamisest: TuMS §§ 12 (1) p. 3, 15 (1), 15 (5) p. 1, 37 (1), 39 (1), 4 (1) (`tums_120122024005.xml` & `tums_118122025017.xml`, A)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  (if !g.disposals.isEmpty then ["1100 the basic exemption (in the 1.x PIT) is not shared with the gains; investment-account deferral (§ 17²) and § 39 loss carry-forward not modelled"] else [])
  ++ (if g.disposals.any (fun d => !(d.kind.isShares || d.kind == .bonds || d.kind.isRealEstate)) then ["1100 gains on other assets (business, vehicles in personal use exempt under § 15 (4) p. 4, other) not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p6cgSecTax (p6cgSecBase [{ kind := .listedShares, proceeds := 150000, cost := 50000, heldMonths := 12 }]) == 22000
#guard p6cgSecBase [{ kind := .listedShares, proceeds := 150000, cost := 50000 }, { kind := .listedShares, proceeds := 50000, cost := 90000 }] == 60000
#guard p6cgSecBase [{ kind := .listedShares, proceeds := 50000, cost := 150000 }] == 0
#guard p6cgReTax (p6cgReBase [{ kind := .realEstate, proceeds := 150000, cost := 50000, heldMonths := 12 }]) == 22000
#guard p6cgReBase [{ kind := .realEstate, proceeds := 150000, cost := 50000 }, { kind := .realEstate, proceeds := 50000, cost := 90000 }] == 100000
#guard p6cgReBase [{ kind := .home, proceeds := 150000, cost := 50000, mainHome := true }] == 0
#guard p6cgReBase [{ kind := .realEstate, proceeds := 50000, cost := 150000 }] == 0
#guard (p6cgCharges { (default : CanonGlobal) with entity := .company, disposals := [{ kind := .listedShares, proceeds := 150000, cost := 50000 }] }).isEmpty

end EeGlobal.Capital
