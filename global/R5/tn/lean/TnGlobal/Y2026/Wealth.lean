import TnGlobal.Wealth

/-! # Tunisia 2026: wealth tax (4200)

Loi 2025-17 (LF 2026, 12.12.2025) art. 88 replaces art. 23 of décret-loi 2022-79 (research tn.json entry 5, A): from
1 January each year a "ضريبة على الثروة" on the real and movable property of natural persons (with their minor
children's), net of the debts secured on it: "%0,5 بالنسبة إلى المكاسب التي تتراوح قيمتها بين 3مليون دينار و 5مليون
دينار. %1 بالنسبة إلى المكاسب التي تفوق قيمتها 5مليون دينار". Excluded: the main home and its furniture, business
assets, cars of 12 CV or less, bank and postal deposits. Builder 3 readings (BUILD_PROGRESS): the rate is set by the
value of the whole net property and applies to the whole of it, as the 2025 model read art. 23 (0.5 % from 3 million;
1 % above 5 million); counted assets: homes other than the first, other real estate, land, shares, bonds and `other`;
not counted: deposits, business assets, pension funds and vehicle assets (an asset carries no fiscal horsepower: cars
above 12 CV are left out, unsupported). -/

namespace TnGlobal.Y2026
open TaxKernel TaxKernel.Global R5Common

def counted26 (as : List Asset) : List Asset :=
  let c := as.filter fun a => [AssetKind.home, .realEstate, .land, .listedShares, .unlistedShares, .bonds, .other].contains a.kind
  match c.findIdx? (·.kind == .home) with
  | some i => c.eraseIdx i
  | none => c

def base26 (as : List Asset) : Int :=
  let c := counted26 as
  pos (isum (c.map (·.value)) - isum (c.map (·.debt)))

def tax26 (b : Int) : Int := if b < 3000000 then 0 else if b ≤ 5000000 then divR .down (50 * b) BP else divR .down (100 * b) BP

def wealth26 : Family :=
  { TnGlobal.wealth with
    run := fun _ g _ =>
      if g.entity == .company then [] else
      ((g.assets.map (·.person)).eraseDups.filter fun p => tax26 (base26 (g.assets.filter (·.person == p))) ≠ 0).map fun p =>
        charge .wealth "Impôt sur la fortune" (base26 (g.assets.filter (·.person == p))) id tax26
          (event := s!"person {p}") (statute := "DL 2022-79 art. 23 as replaced by LF 2026 (Loi 2025-17) art. 88 & DGI NC 13/2026 s. 1.1: real and movable property, 0,5 % on total net value 3-5 million TND, 1 % above 5 million TND") }

def wealthFamilies26 : List Family := [wealth26]

def wealthUnsupported26 (g : CanonGlobal) : List String :=
  if g.assets.isEmpty then [] else
    ["wealth tax 2026: minor children's property not added; main home = the person's first home asset; vehicle assets not counted (cars above 12 CV are taxable, horsepower not on assets); furniture of the main home excluded; professional shareholdings >= 50 % (DGI NC 13/2026 s. 3.2.b) not distinguished"]

/- Guards: thresholds both sides; shares now counted (2025: real estate only). -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard tax26 2999999 == 0 ∧ tax26 3000000 == 15000 ∧ tax26 5000000 == 25000 ∧ tax26 5000001 == 50000
#guard TnGlobal.ifiTax 6000000 == 30000 ∧ tax26 6000000 == 60000
#guard base26 [{ kind := .home, value := 900000 }, { kind := .realEstate, value := 2500000, debt := 400000 },
  { kind := .listedShares, value := 1000000 }, { kind := .deposits, value := 5000000 }] == 3100000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard TnGlobal.ifiBase [{ kind := .home, value := 900000 }, { kind := .realEstate, value := 2500000, debt := 400000 },
  { kind := .listedShares, value := 1000000 }, { kind := .deposits, value := 5000000 }] == 2100000

end TnGlobal.Y2026
