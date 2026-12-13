/-! ν. 4758/2020 art. 38 par. 1 B, ΠΙΝΑΚΑΣ ΙΙ (art. 20 par. 1 A β.2 of ν. 2948/2001: passenger cars first registered in the
EU/EEA from 1.1.2021, WLTP CO2), parsed from `law/n4758_2020_text-layer_greece-law.txt` (Global law repository lexifina/greece-law
laws/2020/4758 text layer of the ΦΕΚ Α΄ 242/04.12.2020 PDF; sha256 cad68e0ca73793de55fed8fb34899dc48fcb9b27031c9ee7aad95b71f51a66ea) by `the build tools`, which reads
only that file. (lo, hi, cents per gram) with lo < CO2 <= hi (-1: open). Do not edit. -/

namespace GrTableAnchorsWltp

def expectedWltp : List (Int × Int × Int) := [(-1, 122, 0), (122, 139, 64), (139, 166, 70), (166, 208, 85), (208, 224, 187), (224, 240, 220), (240, 260, 250), (260, 280, 270), (280, -1, 285)]

end GrTableAnchorsWltp
