import VnGlobal.Model

/-! # Viet Nam 2026: PIT on inheritances and gifts (1100).
Law 109/2025/QH15 Arts3(9),4(1),18,29(1), effective 1 July 2026.
https://congbaocdn.chinhphu.vn/180507251028987904/2026/1/24/109signed-17692403594311667615452.pdf
"thuế suất 10%" on each receipt "vượt trên 20 triệu đồng".
The earlier 10 million threshold remains through 30 June 2026. -/

namespace VnGlobal.Y2026
open TaxKernel TaxKernel.Global

def giftF26 : Family :=
  { name := "1100 PIT on inheritances and gifts", covers := [.pit],
    run := fun _ g _ =>
      if VnGlobal.Capital.acquisitionScope25 g then
        (transfersX g).zipIdx.map fun ((t, x), i) =>
          charge .pit "Thuế TNCN thừa kế, quà tặng (10 %)" t.statutoryValue
            (fun v => if VnGlobal.Capital.acquisitionExempt25 g t x then 0 else pos (v - 20000000))
            (fun b => divR .down (1000 * b) BP)
            (event := s!"transfer {i + 1}")
            (statute := "109/2025/QH15 Arts3(9),4(1),18,29(1); registered asset and documented family real estate")
      else [] }

def giftFamilies26 : List Family :=
  [Family.dated "1100 PIT on inheritances and gifts" [.pit] (versions [((TaxKernel.Global.CalDay.ymd 2026 1 1), VnGlobal.Capital.giftF), ((TaxKernel.Global.CalDay.ymd 2026 7 1), giftF26)])]

def gg : CanonGlobal := { id := "t", household := { id := "t" }, transfers := [{ kind := .gift, value := 110000000, relation := .unrelated }] }
-- Unclassified assets lack the facts needed for a PIT assessment.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (giftF26.run [] gg []).map (·.due) == []
#guard (VnGlobal.Capital.giftF.run [] gg []).map (·.due) == []

end VnGlobal.Y2026
