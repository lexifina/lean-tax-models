import TnGlobal.Model

/-!
# Tunisia 2026: CNSS employer, TFP and FOPROLOS (2200/3000)

Builder 6 (errata reviewer M tn 3): LF 2026 (Loi 2025-17 du 12.12.2025, JORT 148; Arabic text
`y2026/workB/fetch/tn/lf2026ar.norm.txt`) does not touch Loi 88-145 arts. 29-30 (TFP 2 % / 1 %); of Loi 77-54 it
completes only art. 5 (use of the FOPROLOS fund), the 1 % rate is unchanged (reviewer M, A).

Builder B14 (entry 2, after TN 2025-FIX-1): the employer CNSS rate is 17,07 % from 1.1.2025 (16,57 % + the 0,5 %
adhesion fee of Loi 2024-48 (LF 2025) art. 17 (2)) and the same in 2026: PwC Tunisia, reviewed 29.6.2026 (research
tn 2, reviewer R13, B). The 2025 charge is kept, citing that.
-/

namespace TnGlobal.Y2026.Social
open TaxKernel TaxKernel.Global

def cnssName : String := "اشتراكات الضمان الاجتماعي (المؤجر)"

def ev26 : String := "; 2026: Loi 88-145 arts. 29-30 and Loi 77-54 arts. 1-2 not touched by LF 2026 (Loi 2025-17 du 12.12.2025, JORT 148: Loi 77-54 art. 5 only; reviewer M, A)"

def evCnss26 : String := "; 2026: employer 17,07 % (16,57 % CNSS + 0,5 % permanent adhesion fee under Loi 2024-48 (LF 2025) arts. 17(2), 84(1)), untouched by LF 2026 (Loi 2025-17, JORT 148)"

def social26 : Family :=
  { TnGlobal.social with
    run := fun a g p => (TnGlobal.social.run a g p).map fun ch =>
      { ch with statute := ch.statute ++ (if ch.tax.startsWith cnssName then evCnss26 else ev26) } }

def families26 : List Family := [social26]

/-- nothing listed since builder B14 (the CNSS charge is computed in 2026) -/
def unsupported26 (_ : CanonGlobal) : List String := []

private def hh : CanonGlobal := { id := "t", household := { id := "t", adults := [{ wages := 100000 }] } }

-- 2025 (TN 2025-FIX-1) and 2026: CNSS 17 070, TFP 2 000, FOPROLOS 1 000 on 100 000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (TnGlobal.social.run [] hh []).map (·.due) == [17070, 2000, 1000]
#guard (social26.run [] hh []).map (·.due) == [17070, 2000, 1000]
private def hhLow : CanonGlobal := { id := "tl", household := { id := "tl", adults := [{ wages := 1291 }] } }
#guard (TnGlobal.social.run [] hhLow []).map (·.due) == [220, 26, 13]
#guard (social26.run [] hhLow []).map (·.due) == [220, 26, 13]
#guard ((social26.run [] hh []).map (·.statute)).all (fun s => (s.splitOn "; 2026: ").length == 2)
#guard unsupported26 hh == []

end TnGlobal.Y2026.Social
