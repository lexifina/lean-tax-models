import KrGlobal.Capital
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Korea 2026: 증권거래세 (securities transaction tax)

증권거래세법 시행령 제5조 in the version in force 2026-01-02 (amended 2025-12-31; research kr.json entry 1): KOSPI 1만분의 5,
KOSDAQ 1만분의 20 (2025: 0 % and 0.15 %). With 농어촌특별세 0.15 % on KOSPI sales (농어촌특별세법 art. 5 (1) 5, not re-read
for 2026: grade B) both markets bear 0.20 %, so the listed rate needs no market input. Unlisted shares: the current law.go.kr title and operative body read 26 November 2026 identify the latest act as
증권거래세법 effective 2022-07-01, lsiSeq239245. Article8(1) sets 35/10000 after the temporary43/10000 rate
for2021-2022. The current2026 key therefore retains0.35% for representative unlisted disposals; special
exemptions and alternative valuation facts are not computed. -/

namespace KrGlobal.Y2026.Capital
open TaxKernel TaxKernel.Global

def stt : Family :=
  { name := "4400 securities transaction tax", covers := [.transactions],
    run := fun _ g _ =>
      let rds := (TaxKernel.K.«disposals».arr g.raw).toList
      ((g.disposals.zipIdx.filter fun (d, k) => KrGlobal.Capital.isListedShare d (rds[k]?.getD Lean.Json.null)).map fun (d, k) =>
        charge .transactions "증권거래세 / 농어촌특별세 (listed 0.20 %: KOSPI 0.05 % + 0.15 %, KOSDAQ 0.20 %)" d.proceeds pos (fun b => divR .down (20 * b) BP) (event := s!"disposal {k + 1}") (onDisposal := true) (statute := "증권거래세법 시행령 제5조 (2026-01-02: KOSPI 1만분의 5, KOSDAQ 1만분의 20); 농어촌특별세법 art. 5 (1) 5 (0.15 %, not re-read for 2026)"))
      ++ ((g.disposals.zipIdx.filter fun (d, k) => KrGlobal.Capital.isUnlistedShare d (rds[k]?.getD Lean.Json.null)).map fun (d, k) =>
        charge .transactions "증권거래세 (unlisted 0.35 %)" d.proceeds pos
          (fun b => divR .down (35 * b) BP) (event := s!"disposal {k + 1}") (onDisposal := true)
          (statute := "증권거래세법 art8(1), current law.go.kr title/body read2026-11-26: latestact effective2022-07-01, lsiSeq239245;35/10000, temporary43/10000 applies only2021-2022. Representative statedproceeds; specialexemption/alternativevaluation facts not computed.")) }

def unsupported (g : CanonGlobal) : List String :=
  if g.disposals.any (fun d => d.kind == .unlistedShares) then
    ["4400 unlisted share transaction tax: current art8(1)35/10000 read2026-11-26. Special exempt transactions, alternative statutory valuation and capital gains income tax require separate facts and are not computed."] else []

def gl (k : AssetKind) (v : Int) : CanonGlobal := { id := "d", household := { id := "d" }, disposals := [{ kind := k, proceeds := v, cost := 0 }] }
/- 10 m of listed shares: 20 000 in 2026 (2025: 15 000); unlisted:35 000 on both keys at the current statutory rate. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((stt.run [] (gl .listedShares 10000000) []).map (·.due)) == [20000]
#guard ((KrGlobal.Capital.fam1.run [] (gl .listedShares 10000000) []).map (·.due)) == [15000]
#guard ((stt.run [] (gl .unlistedShares 10000000) []).map (·.due)) == [35000]

end KrGlobal.Y2026.Capital
