import EcGlobal.Consumption

/-!
# EC 2026: ICE specific tariffs (builder 5, research c2025/ec.json entry 3)
SRI Resolucion NAC-DGERCGC25-00000040 (29.12.2025), articulo unico, under LRTI art. 82 (IPC Nov-2025 +1,0534713 %):
cigarettes USD 0,16 each; alcohol 10,41, industrial beer 13,62, craft beer 1,56 per litre of pure alcohol (A); sugared
drinks 0,18 per 100 g and plastic bags 0,08 unchanged (not charged).
-/

namespace EcGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global EcGlobal EcGlobal.Consumption

def ice26 : List ExciseRule := iceRules 16 1041 1362 156 "SRI Res. NAC-DGERCGC25-00000040 (29.12.2025), periodo fiscal 2026"
def families : List Family := [iceF ice26]

-- 2026: 1 000 l of spirits at 40 % = 400 l x 10,41 = 4 164 (2025: x 10,30 = 4 120); beer 50 l x 13,62 = 681 (2025: 674);
-- craft 50 l x 1,56 = 78 (2025: 77); cigarettes 16 both years
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ice26[1]!).dutyOn { good := .spirits, amount := 20000, quantity := 1000000, abvBp := 4000 } {} == 4164
#guard (ice25[1]!).dutyOn { good := .spirits, amount := 20000, quantity := 1000000, abvBp := 4000 } {} == 4120
#guard (ice26[4]!).dutyOn { good := .beer, amount := 3000, quantity := 1000000, abvBp := 500 } {} == 681
#guard (ice26[3]!).dutyOn { good := .beer, amount := 3000, quantity := 1000000, abvBp := 500 } {} == 78
#guard (ice26[0]!).dutyOn { good := .cigarettes, amount := 50, quantity := 100000 } {} == 16

end EcGlobal.Y2026.Consumption
