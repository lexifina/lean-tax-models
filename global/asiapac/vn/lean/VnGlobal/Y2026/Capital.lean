import VnGlobal.Model

/-! # Viet Nam 2026: PIT on inheritances and gifts (1100). sixth session.
Luật Thuế TNCN 109/2025/QH15 art. 18 (from 1.7.2026; `vn.json` entry 2): 10 % of the part of each
inheritance or gift above 20 million VND (10 million under Law 04/2007 to 30.6.2026). Dated by the line's event date. -/

namespace VnGlobal.Y2026
open TaxKernel TaxKernel.Global

def giftF26 : Family :=
  { name := "1100 PIT on inheritances and gifts", covers := [.pit],
    run := fun _ g _ => g.transfers.zipIdx.map fun (t, i) =>
      charge .pit "Thuế TNCN thừa kế, quà tặng (10 %)" t.statutoryValue (fun v => pos (v - 20000000)) (fun b => divR .down (1000 * b) BP) (event := s!"transfer {i + 1}") (statute := "Luật Thuế TNCN 109/2025/QH15 art. 18 (from 1.7.2026): 10 % above 20 million per receipt") }

def giftFamilies26 : List Family :=
  [Family.dated "1100 PIT on inheritances and gifts" [.pit] (versions [("2026-01-01", VnGlobal.Capital.giftF), ("2026-07-01", giftF26)])]

def gg : CanonGlobal := { id := "t", household := { id := "t" }, transfers := [{ kind := .gift, value := 110000000, relation := .unrelated }] }
-- 110 m gift: 10 % x 90 m from 1.7.2026; 10 % x 100 m before (2025 and to 30.6.2026)
#guard (giftF26.run [] gg []).map (·.due) == [9000000]
#guard (VnGlobal.Capital.giftF.run [] gg []).map (·.due) == [10000000]
-- the threshold: 20 m pays nothing from 1.7.2026, 1 m before
#guard (giftF26.run [] { gg with transfers := [{ kind := .gift, value := 20000000, relation := .unrelated }] } []).map (·.due) == [0]
#guard (VnGlobal.Capital.giftF.run [] { gg with transfers := [{ kind := .gift, value := 20000000, relation := .unrelated }] } []).map (·.due) == [1000000]

end VnGlobal.Y2026
