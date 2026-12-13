/-! GR road-tax tables and two ΚΦΕ rent parameters, parsed by `the build tools` (A17) from:
  TRANSCRIBED_A17_n4410_n4387_tables.tsv sha256 cfbef7488439978626637f9b85d2caeb9a491c54e28a2cc2a5f3b50a20f2276c
  kfe_art039_v20130723_greece-law.md sha256 ddb6e067d13618e278c40526555c551f68b2d5a7bcd8ab031c44dc7cf53d1522
  kfe_art039_v20251219_greece-law.md sha256 672fbdb818c8de9d326288d88ac8b482f13be8bebd64b2d40d4e32937fd9031d
  n4387_2016_img_23c4c0864c3b.jpeg sha256 23c4c0864c3b173675bb8d536a80abc3a66a5e6a8cb71f749fc62828ad5020d7
  n4387_2016_img_bae1e6fcaa38.jpeg sha256 bae1e6fcaa380f2c4170e36af5867e6f5a7649e619174133c578164c39732bfe
  n4410_2016_img_05893d5b9e75.png sha256 05893d5b9e757b86c7d353f4afb1ba5b63f22b8e1cea87d051033b6e2b8bcd90
  n4410_2016_img_5553777dc00b.png sha256 5553777dc00b70c523d350240504473063e5adb1842d4f8c22c9a401327ac6f0
  n4410_2016_img_581ec2ce857c.png sha256 581ec2ce857ca908fe1089736cd6fff4594976e77dddf7d614e4e3e8a29c7f4b
  n4410_2016_img_8f1377541371.png sha256 8f1377541371626dcbbd2a0f1971fecf92ac5cc3baa18d2b184473f03dc98723
  n4410_2016_img_d977ec51fffd.png sha256 d977ec51fffdd924a0d22dc25d93dd58d88ae0489c37f22285cf4b6c21f1cd8e
  n4410_2016_img_dbcae2cf2c92.png sha256 dbcae2cf2c928958d2b96fd3ef34259fc42412c9cd6f5eca2dc3bfc7966cf99b
  n4410_2016_img_e29ee792e68a.png sha256 e29ee792e68a7bc8604c351e3374ca6da612d3674b5cabd60fb2d83ddcfcbb70
  n4410_2016_img_f928ac2f29e1.png sha256 f928ac2f29e148746136db489381c8e7af423a35b05ec8c0ef7cd66a2cdb59e8
  n4410_2016_text-layer_greece-law.txt sha256 c1437f6be23e88480d65681e021c5b33d379179977febb28620088d205bb4234
cc2000/cc2005/cc2006: ν. 2948/2001 art. 20 par. 1 A α) as replaced by ν. 4410/2016 art. 46 par. 1 (road tax of 2017 and
later; not replaced since: amendments of 2018, 2020, 2021, 2022 touch other sub-paragraphs), (lower bound cc, euro), first
registration until 2000 / 2001-2005 / from 2006. nedc: art. 20 par. 1 A β) (Πίνακας Ι), (lo, hi, cents per gram) with
lo < CO2 <= hi (-1 open). The tables are images in the official ΦΕΚ: the values come from A17's transcription (TSV above),
not from a text layer. hybridCc/hybridPct: ν. 3986/2011 art. 35 par. 2 as replaced by ν. 4410/2016 art. 46 par. 2 (text
layer). rentScale: ΚΦΕ art. 40 par. 4 as replaced by ν. 4387/2016 art. 112 par. 7 (image; transcription), in force for
income 2016-2025. rentDeductionBp: ΚΦΕ art. 39 par. 3 α) (same words as enacted in 2013 and in the codification in force
until 9.2.2026). Do not edit. -/

namespace GrTableAnchorsCc

def cc2000 : List (Int × Int) := [(0, 22), (301, 55), (786, 120), (1072, 135), (1358, 225), (1549, 250), (1739, 280), (1929, 615), (2358, 820), (3001, 1025), (4001, 1230)]
def cc2005 : List (Int × Int) := [(0, 22), (301, 55), (786, 120), (1072, 135), (1358, 240), (1549, 265), (1739, 300), (1929, 630), (2358, 840), (3001, 1050), (4001, 1260)]
def cc2006 : List (Int × Int) := [(0, 22), (301, 55), (786, 120), (1072, 135), (1358, 255), (1549, 280), (1739, 320), (1929, 690), (2358, 920), (3001, 1150), (4001, 1380)]
def nedc : List (Int × Int × Int) := [(-1, 90, 0), (90, 100, 90), (100, 120, 98), (120, 140, 120), (140, 160, 185), (160, 180, 245), (180, 200, 278), (200, 250, 305), (250, -1, 372)]
def rentScale : List (Int × Int) := [(0, 1500), (12000, 3500), (35000, 4500)]
def hybridCc : Int := 1549
def hybridPct : Int := 60
def rentDeductionBp : Int := 500

end GrTableAnchorsCc
