import CzGlobal.Capital
import CzGlobal.Y2026.PitLine
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Czechia 2026: 1100 gains stacked on the 2026 income tax (builder B1)

The 2025 family stacks the gains on the 2025 PIT line (`CzGlobal.base`); PATTERN § 2: a `withStack`/stacked family is
rebuilt on the 2026 PIT (`pitLine26`), never reused. Rules (czechia-law commit b8e88bd691c4, zákon 360/2025 Sb., in force
1.1.2026, diff of sb/1992/586.md; research cz 0, 1):
* § 4 odst. 1 písm. t): annual securities proceeds up to CZK 100,000 remain exempt in 2026; the per-taxpayer aggregate and business-property exclusion use the same preprocessing as 2025 (owners/CZ/LAW.md).
* securities (§ 10 odst. 1 písm. b) bod 2, § 4 odst. 1 písm. u), 3-year test): unchanged; § 4 odst. 3 now caps only
  crypto-asset income (písm. zk)), so exempt securities sales are uncapped from 2026 (the 2025 rule never applied the
  40 000 000 Kč cap: its 2026 reading is now the law's) (A);
* real estate (§ 4 odst. 1 písm. a), b), 10-year test, main home): unchanged in the rate and amount lines of 360/2025 and
  176/2025 (B).
Rates: § 16 on the 2026 line (23 % above 1 762 812 Kč). -/

namespace CzGlobal.Y2026.Capital
open TaxKernel TaxKernel.Global Lean

def base26 : GlobalModel := GlobalModel.ofLine "CZ" "Czechia" "CZK" 2026 CzGlobal.Y2026.pitLine26

def evSec : String :=
  "; 2026: § 4 odst. 1 písm. u), § 10 unchanged; § 4 odst. 3 as amended by zákon 360/2025 Sb. caps only crypto-asset income (písm. zk)): exempt securities sales uncapped; rates § 16 on the 2026 income tax"
def evRe : String :=
  "; 2026: § 4 odst. 1 písm. a), b), § 10 unchanged by zákon 360/2025 Sb. and 176/2025 Sb. (czechia-law diff); rates § 16 on the 2026 income tax"

def sec26 : StackRule := { CzGlobal.Capital.p10czSec with statute := CzGlobal.Capital.p10czSec.statute ++ evSec }
def re26 : StackRule := { CzGlobal.Capital.p10czRe with statute := CzGlobal.Capital.p10czRe.statute ++ evRe }
def share26 : StackRule := CzGlobal.Capital.p10czShare
def stack26 : List StackRule := [sec26, share26, re26]

/-- ZDP § 10 odst. 1 písm. b), § 4 odst. 1 písm. zj): income from the transfer of crypto-assets is exempt "pokud jejich
úhrn u poplatníka nepřesáhne ve zdaňovacím období částku 100 000 Kč"; písm. zk): exempt "přesáhne-li doba mezi nabytím
a úplatným převodem tohoto kryptoaktiva ... dobu 3 let" (czechia-law text of the act in force in 2026). A disposal
record of kind "crypto" (the kernel reads it as kind other) is otherwise stacked on the income tax like the other
gains of § 10. The 40 000 000 Kč ceiling of § 4 odst. 3 on the exempt amount is not tested. -/
def crypto26 : StackRule :=
  { name := "Daň z příjmů fyzických osob: úplatný převod kryptoaktiva (§ 10)",
    statute := "zákon 586/1992 Sb. § 5 odst. 3; § 10 odst. 1 písm. b), odst. 4; § 4 odst. 1 písm. zj) (aggregate annual proceeds up to CZK 100,000), zk) (exempt after 3 years); rates § 16 on the 2026 income tax",
    gainKinds := [.other], gainRule := { exemptAfterMonths := 37 }, into := .capitalGains }

/-- ZDP § 4 odst. 1 písm. zj) (version in force 2026-01-01): "pokud jejich úhrn u poplatníka nepřesáhne ve zdaňovacím
období částku 100 000 Kč". -/
def cryptoProceedsCap : Int := 100000

/-- The line with only its crypto records left among the disposals of kind other (the others carry no gain here), and
none when the year's crypto proceeds are within CZK 100,000. -/
def cryptoInput (g : CanonGlobal) : CanonGlobal :=
  let raws := (TaxKernel.K.«disposals».arr g.raw).toList
  let isCrypto := fun (i : Nat) => TaxKernel.K.«kind».str (raws.getD i Json.null) == "crypto"
  let proceeds := isum ((g.disposals.zipIdx.filter fun (_, i) => isCrypto i).map fun (d, _) => pos d.proceeds)
  { g with disposals := g.disposals.zipIdx.map fun (d, i) =>
      if d.kind == .other && !(isCrypto i && proceeds > cryptoProceedsCap) then { d with proceeds := 0, cost := 0, costs := 0 } else d }

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1100 gains stacked on the 1.x income tax (pass 10)", covers := [.pit],
     run := fun args g prev =>
       if g.disposals.any (fun d => d.kind == .other) then
         (CzGlobal.Capital.disposalSlices base26 (stack26 ++ [crypto26]) args (cryptoInput g)).flatMap (·.charges)
       else (CzGlobal.Capital.disposalSlices base26 stack26 args g).flatMap (·.charges) }]

def gLine (s : String) : CanonGlobal :=
  match Json.parse s with
  | .ok j => match parseGlobal j with
    | .ok g => g
    | .error _ => default
  | .error _ => default

def due26 (g : CanonGlobal) : List Int :=
  ((CzGlobal.Capital.disposalSlices base26 stack26 [] g).flatMap (·.charges)).map (·.due)
def due25 (g : CanonGlobal) : List Int :=
  ((CzGlobal.Capital.disposalSlices CzGlobal.base CzGlobal.Capital.p10czStack [] g).flatMap (·.charges)).map (·.due)

def g1 : CanonGlobal := gLine "{\"id\":\"c\",\"schema\":\"global/2.0\",\"household\":{\"id\":\"c\",\"adults\":[{\"age\":45,\"wages\":1500000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":1000000,\"cost\":600000,\"heldMonths\":12},{\"kind\":\"realEstate\",\"proceeds\":2000000,\"cost\":1500000,\"heldMonths\":60}]}"
def g2 : CanonGlobal := gLine "{\"id\":\"c\",\"schema\":\"global/2.0\",\"household\":{\"id\":\"c\",\"adults\":[{\"age\":45,\"wages\":300000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":800000,\"cost\":700000,\"heldMonths\":60}]}"
def g3 : CanonGlobal := gLine "{\"id\":\"c\",\"schema\":\"global/2.0\",\"household\":{\"id\":\"c\",\"adults\":[{\"age\":45,\"wages\":1500000}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":1000000,\"cost\":600000,\"heldMonths\":48},{\"kind\":\"realEstate\",\"proceeds\":2000000,\"cost\":1500000,\"heldMonths\":130}]}"

-- g1: wages 1 500 000, short-held shares (gain 400 000) and real estate (gain 500 000): the 900 000 raise the base to
-- 2 400 000; 2026: (1 762 812 - 1 500 000) x 15 % + (2 400 000 - 1 762 812) x 23 % = 185 975.04 -> 70 976 + 115 000;
-- 2025 (threshold 1 676 052): 26 407.80 + 166 508.04 = 192 915.84 -> 77 916 + 115 000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard due26 g1 == [70976, 115000]
#guard due25 g1 == [77916, 115000]
-- g2: below the 23 % threshold in both years: 15 % of 100 000
#guard due26 g2 == [15000] && due25 g2 == [15000]
-- g3: shares held 48 months, real estate 130 months: exempt in both years
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard due26 g3 == [0, 0] && due25 g3 == [0, 0]
#guard stack26.map (·.name) == CzGlobal.Capital.p10czStack.map (·.name)

end CzGlobal.Y2026.Capital
