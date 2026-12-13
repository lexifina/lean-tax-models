import TaxKernel.Global
import TaxKernel.Global2.Basket

/-! Official GİB CK10995 notice tables, generated from owners/TR/FUEL_NOTICES_2026.jsonl.
Input SHA-256 45f495998014fd506192444b690b1ca0789e46a6cbabc87b8068233b211bca9c; generator owners/TR/bin/generate_fuel_notices.py.
Each interval starts on the printed effective day and ends before the next published amount.
Only the printed 95/98-octane petrol and diesel codes are represented. -/

namespace TrGlobal.Y2026

def gib10995PetrolWindows : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × Int × Int × String) :=
  [
   -- 2026-03-05 GİB notice 17225, effective 2026-03-05, PDF page 1 SHA-256 45d05d288981fe37fdb01e37b1d71a48cdba38b85281536f57113c444febd6a0
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv05032026.pdf
   -- “Kurşunsuz benzin 95 oktan” 12,5287 TL/Litre; “Kurşunsuz benzin 98 oktan” 13,2447 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 3 5)), (some (TaxKernel.Global.CalDay.ymd 2026 3 7)), 125287, 132447, "GİB CK10995 notice 17225, effective 2026-03-05"),
   -- 2026-03-06 GİB notice 17263, effective 2026-03-07, PDF page 1 SHA-256 66f4f125f4e4948ee6b3c218254e0cd5eeff24374c12a27d6d61036ff5d9952f
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv06032026.pdf
   -- “Kurşunsuz benzin 95 oktan” 11,1649 TL/Litre; “Kurşunsuz benzin 98 oktan” 11,8809 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 3 7)), (some (TaxKernel.Global.CalDay.ymd 2026 3 10)), 111649, 118809, "GİB CK10995 notice 17263, effective 2026-03-07"),
   -- 2026-03-09 GİB notice 17280, effective 2026-03-10, PDF page 1 SHA-256 c411f718eab5144f37796dcdfc8c9a024c607abaf5a3a093b1c6cc858753148c
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv09032026.pdf
   -- “Kurşunsuz benzin 95 oktan” 10,2018 TL/Litre; “Kurşunsuz benzin 98 oktan” 10,9178 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 3 10)), (some (TaxKernel.Global.CalDay.ymd 2026 3 11)), 102018, 109178, "GİB CK10995 notice 17280, effective 2026-03-10"),
   -- 2026-03-10 GİB notice 17294, effective 2026-03-11, PDF page 1 SHA-256 9732b196dcc9ad7c1676e30afcb3b9ae54092d83c32bb2f5e357b1559dac1b10
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv10032026.pdf.pdf
   -- “Kurşunsuz benzin 95 oktan” 8,2052 TL/Litre; “Kurşunsuz benzin 98 oktan” 8,9212 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 3 11)), (some (TaxKernel.Global.CalDay.ymd 2026 3 12)), 82052, 89212, "GİB CK10995 notice 17294, effective 2026-03-11"),
   -- 2026-03-11 GİB notice 17314, effective 2026-03-12, PDF page 1 SHA-256 ed84ce7f24ffc4516e82a5cf5ad0859c38fd06a8c960a258e50957a38591a618
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv12032026.pdf
   -- “Kurşunsuz benzin 95 oktan” 10,0816 TL/Litre; “Kurşunsuz benzin 98 oktan” 10,7976 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 3 12)), (some (TaxKernel.Global.CalDay.ymd 2026 3 13)), 100816, 107976, "GİB CK10995 notice 17314, effective 2026-03-12"),
   -- 2026-03-12 GİB notice 17333, effective 2026-03-13, PDF page 1 SHA-256 f04f0842efc8fb1a40e620a6404915951ae48f8e89ebb03d278fc889ef110996
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv13032026.pdf
   -- “Kurşunsuz benzin 95 oktan” 8,9085 TL/Litre; “Kurşunsuz benzin 98 oktan” 9,6245 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 3 13)), (some (TaxKernel.Global.CalDay.ymd 2026 3 14)), 89085, 96245, "GİB CK10995 notice 17333, effective 2026-03-13"),
   -- 2026-03-13 GİB notice 17347, effective 2026-03-14, PDF page 1 SHA-256 b29ee178a22597bce6fa388e47d171fbc1216593f4144eede93cf41f9ccd9b02
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv14032026.pdf
   -- “Kurşunsuz benzin 95 oktan” 7,5387 TL/Litre; “Kurşunsuz benzin 98 oktan” 8,2547 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 3 14)), (some (TaxKernel.Global.CalDay.ymd 2026 3 18)), 75387, 82547, "GİB CK10995 notice 17347, effective 2026-03-14"),
   -- 2026-03-17 GİB notice 17369, effective 2026-03-18, PDF page 1 SHA-256 bc7815a1220078caf5a8876d27897e5cc43a88d32e7452eca3822348ca4550fa
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv18032026.pdf
   -- “Kurşunsuz benzin 95 oktan” 6,1808 TL/Litre; “Kurşunsuz benzin 98 oktan” 6,8968 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 3 18)), (some (TaxKernel.Global.CalDay.ymd 2026 3 20)), 61808, 68968, "GİB CK10995 notice 17369, effective 2026-03-18"),
   -- 2026-03-19 GİB notice 17381, effective 2026-03-20, PDF page 1 SHA-256 6d52b792f67505b3062fc1cdba0e0361cfc667157062a14eb1877dd2bf14fc85
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv19032026.pdf
   -- “Kurşunsuz benzin 95 oktan” 6,1808 TL/Litre; “Kurşunsuz benzin 98 oktan” 6,8968 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 3 20)), (some (TaxKernel.Global.CalDay.ymd 2026 3 24)), 61808, 68968, "GİB CK10995 notice 17381, effective 2026-03-20"),
   -- 2026-03-23 GİB notice 17395, effective 2026-03-24, PDF page 1 SHA-256 0f16d8d03a6fb9ddbcc2e89a326a220c590391ff08c10dbb8adad5f7c248aec8
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv24032026.pdf
   -- “Kurşunsuz benzin 95 oktan” 3,8716 TL/Litre; “Kurşunsuz benzin 98 oktan” 4,5876 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 3 24)), (some (TaxKernel.Global.CalDay.ymd 2026 3 25)), 38716, 45876, "GİB CK10995 notice 17395, effective 2026-03-24"),
   -- 2026-03-24 GİB notice 17411, effective 2026-03-25, PDF page 1 SHA-256 94409d321cee1f681bc8109731735c303f93d7d3f8c993dd9b778cd75a806fb0
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv25032026.pdf
   -- “Kurşunsuz benzin 95 oktan” 5,2516 TL/Litre; “Kurşunsuz benzin 98 oktan” 5,9676 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 3 25)), (some (TaxKernel.Global.CalDay.ymd 2026 4 2)), 52516, 59676, "GİB CK10995 notice 17411, effective 2026-03-25"),
   -- 2026-04-01 GİB notice 17507, effective 2026-04-02, PDF page 1 SHA-256 fbd4e3ae62a4357b072ceabec58df8891464dd29d4a5dde651599557cc27103d
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv02042026.pdf
   -- “Kurşunsuz benzin 95 oktan” 5,2516 TL/Litre; “Kurşunsuz benzin 98 oktan” 5,9676 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 4 2)), (some (TaxKernel.Global.CalDay.ymd 2026 4 8)), 52516, 59676, "GİB CK10995 notice 17507, effective 2026-04-02"),
   -- 2026-04-07 GİB notice 17586, effective 2026-04-08, PDF page 1 SHA-256 22ac4061c599b39230e4822dd90cdfab8057a949650173105cb2877768ea6aa5
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv08042026.pdf
   -- “Kurşunsuz benzin 95 oktan” 3,7684 TL/Litre; “Kurşunsuz benzin 98 oktan” 4,4844 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 4 8)), (some (TaxKernel.Global.CalDay.ymd 2026 4 10)), 37684, 44844, "GİB CK10995 notice 17586, effective 2026-04-08"),
   -- 2026-04-09 GİB notice 17627, effective 2026-04-10, PDF page 1 SHA-256 a72548b174e8451f4512b2bc5b25316822737633d9d2916e56c2419e8c2363f0
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv10042026.pdf.pdf
   -- “Kurşunsuz benzin 95 oktan” 6,4992 TL/Litre; “Kurşunsuz benzin 98 oktan” 7,2152 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 4 10)), (some (TaxKernel.Global.CalDay.ymd 2026 4 11)), 64992, 72152, "GİB CK10995 notice 17627, effective 2026-04-10"),
   -- 2026-04-10 GİB notice 17642, effective 2026-04-11, PDF page 1 SHA-256 e12cbbd327570351d0b4ef23860b28cb93a634e75e4573238fc36b44312874d1
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv11042026.pdf.pdf
   -- “Kurşunsuz benzin 95 oktan” 5,3839 TL/Litre; “Kurşunsuz benzin 98 oktan” 6,0999 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 4 11)), (some (TaxKernel.Global.CalDay.ymd 2026 4 28)), 53839, 60999, "GİB CK10995 notice 17642, effective 2026-04-11"),
   -- 2026-04-27 GİB notice 17806, effective 2026-04-28, PDF page 1 SHA-256 58eee384a257f4e416eaa851a8127a6210a0f614fd0297644b627e9288790080
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv28042026.pdf.pdf
   -- “Kurşunsuz benzin 95 oktan” 3,0206 TL/Litre; “Kurşunsuz benzin 98 oktan” 3,7366 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 4 28)), (some (TaxKernel.Global.CalDay.ymd 2026 5 7)), 30206, 37366, "GİB CK10995 notice 17806, effective 2026-04-28"),
   -- 2026-05-06 GİB notice 17897, effective 2026-05-07, PDF page 1 SHA-256 180365a5850780e083dc1d24d58e310a84826938fc8c202ac67f7168349fbe66
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv07052026.pdf
   -- “Kurşunsuz benzin 95 oktan” 1,7801 TL/Litre; “Kurşunsuz benzin 98 oktan” 2,4961 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 5 7)), (some (TaxKernel.Global.CalDay.ymd 2026 5 8)), 17801, 24961, "GİB CK10995 notice 17897, effective 2026-05-07"),
   -- 2026-05-07 GİB notice 17907, effective 2026-05-08, PDF page 1 SHA-256 4c1e77bf18c793904e31382b791f20706128670c4922bdb84dd2dc480b0f688f
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv08052026.pdf
   -- “Kurşunsuz benzin 95 oktan” 3,5137 TL/Litre; “Kurşunsuz benzin 98 oktan” 4,2297 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 5 8)), (some (TaxKernel.Global.CalDay.ymd 2026 5 9)), 35137, 42297, "GİB CK10995 notice 17907, effective 2026-05-08"),
   -- 2026-05-08 GİB notice 17924, effective 2026-05-09, PDF page 1 SHA-256 32b2e279470f0e5f883c1141cf3bab2e8430668f060c37b8f7549fe08415b328
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv09052026.pdf
   -- “Kurşunsuz benzin 95 oktan” 3,5137 TL/Litre; “Kurşunsuz benzin 98 oktan” 4,2297 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 5 9)), (some (TaxKernel.Global.CalDay.ymd 2026 5 12)), 35137, 42297, "GİB CK10995 notice 17924, effective 2026-05-09"),
   -- 2026-05-11 GİB notice 17943, effective 2026-05-12, PDF page 1 SHA-256 97f419942953273978ad0ac8a50ab5e35e22cea48b7546fe484e6de2d91f488a
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv12052026.pdf
   -- “Kurşunsuz benzin 95 oktan” 3,5137 TL/Litre; “Kurşunsuz benzin 98 oktan” 4,2297 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 5 12)), (some (TaxKernel.Global.CalDay.ymd 2026 5 14)), 35137, 42297, "GİB CK10995 notice 17943, effective 2026-05-12"),
   -- 2026-05-13 GİB notice 17972, effective 2026-05-14, PDF page 1 SHA-256 9d3779af426e61aa422dc61500bb1c403a171dc3ca7486f1c5e14c296a846bcf
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv14052026.pdf
   -- “Kurşunsuz benzin 95 oktan” 0,8367 TL/Litre; “Kurşunsuz benzin 98 oktan” 1,5528 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 5 14)), (some (TaxKernel.Global.CalDay.ymd 2026 5 27)), 8367, 15528, "GİB CK10995 notice 17972, effective 2026-05-14"),
   -- 2026-05-26 GİB notice 18066, effective 2026-05-27, PDF page 1 SHA-256 50bd78cc161e3bf69020761dccbd836b7e0ed874e8238ca47deb5658c47adce0
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv27052026.pdf
   -- “Kurşunsuz benzin 95 oktan” 2,8802 TL/Litre; “Kurşunsuz benzin 98 oktan” 3,5962 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 5 27)), (some (TaxKernel.Global.CalDay.ymd 2026 6 2)), 28802, 35962, "GİB CK10995 notice 18066, effective 2026-05-27"),
   -- 2026-06-01 GİB notice 18073, effective 2026-06-02, PDF page 1 SHA-256 0a18488015fb4f3d7390a48351c852c0b7cb9e52e51d59b8751ad8760227e868
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv02062026.pdf.pdf
   -- “Kurşunsuz benzin 95 oktan” 6,3170 TL/Litre; “Kurşunsuz benzin 98 oktan” 7,0330 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 6 2)), (some (TaxKernel.Global.CalDay.ymd 2026 6 3)), 63170, 70330, "GİB CK10995 notice 18073, effective 2026-06-02"),
   -- 2026-06-02 GİB notice 18090, effective 2026-06-03, PDF page 1 SHA-256 feb63575c1c0d1ef22103fffd5e0f4fd01cc9774ece999d8bf5467552bb5ada8
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv03062026.pdf
   -- “Kurşunsuz benzin 95 oktan” 5,1361 TL/Litre; “Kurşunsuz benzin 98 oktan” 5,8521 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 6 3)), (some (TaxKernel.Global.CalDay.ymd 2026 6 6)), 51361, 58521, "GİB CK10995 notice 18090, effective 2026-06-03"),
   -- 2026-06-05 GİB notice 18127, effective 2026-06-06, PDF page 1 SHA-256 6e687e35bf00b007fc854c28ba1ac4c86a9ec1ee22e5354bdeb6ca517f29daa0
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv06062026.pdf
   -- “Kurşunsuz benzin 95 oktan” 6,4561 TL/Litre; “Kurşunsuz benzin 98 oktan” 7,1721 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 6 6)), (some (TaxKernel.Global.CalDay.ymd 2026 6 16)), 64561, 71721, "GİB CK10995 notice 18127, effective 2026-06-06"),
   -- 2026-06-15 GİB notice 18200, effective 2026-06-16, PDF page 1 SHA-256 777da0850041f8b1d8cc64574685057e98a7b68db24114123e3ae6c7986edbdb
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv16062026.pdf
   -- “Kurşunsuz benzin 95 oktan” 6,4561 TL/Litre; “Kurşunsuz benzin 98 oktan” 7,1721 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 6 16)), (some (TaxKernel.Global.CalDay.ymd 2026 6 17)), 64561, 71721, "GİB CK10995 notice 18200, effective 2026-06-16"),
   -- 2026-06-16 GİB notice 18208, effective 2026-06-17, PDF page 1 SHA-256 6edf98812c258fb7a7e1f9cf1f83bd5f011b25ce4f0fbe6ef41411dff2552ba2
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv17062026.pdf
   -- “Kurşunsuz benzin 95 oktan” 6,4561 TL/Litre; “Kurşunsuz benzin 98 oktan” 7,1721 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 6 17)), (some (TaxKernel.Global.CalDay.ymd 2026 6 18)), 64561, 71721, "GİB CK10995 notice 18208, effective 2026-06-17"),
   -- 2026-06-17 GİB notice 18222, effective 2026-06-18, PDF page 1 SHA-256 86941138a83d5ce71718fe24fab547362b10de752db062845dc85738b3e05a2e
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv18062026.pdf
   -- “Kurşunsuz benzin 95 oktan” 6,4561 TL/Litre; “Kurşunsuz benzin 98 oktan” 7,1721 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 6 18)), (some (TaxKernel.Global.CalDay.ymd 2026 6 19)), 64561, 71721, "GİB CK10995 notice 18222, effective 2026-06-18"),
   -- 2026-06-18 GİB notice 18240, effective 2026-06-19, PDF page 1 SHA-256 f6c85566dc31ab4803a24e2712343a547d110693a441581b7c591c10dcaee697
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv19062026.pdf
   -- “Kurşunsuz benzin 95 oktan” 8,9416 TL/Litre; “Kurşunsuz benzin 98 oktan” 9,6576 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 6 19)), (some (TaxKernel.Global.CalDay.ymd 2026 7 2)), 89416, 96576, "GİB CK10995 notice 18240, effective 2026-06-19"),
   -- 2026-07-01 GİB notice 18345, effective 2026-07-02, PDF page 1 SHA-256 04ee82ed5c72642c7354ccb58c72ae5925ec1794dc7c914644f5ae9ce939fee9
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv02072026.pdf
   -- “Kurşunsuz benzin 95 oktan” 7,5707 TL/Litre; “Kurşunsuz benzin 98 oktan” 8,2867 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 7 2)), (some (TaxKernel.Global.CalDay.ymd 2026 7 3)), 75707, 82867, "GİB CK10995 notice 18345, effective 2026-07-02"),
   -- 2026-07-02 GİB notice 18351, effective 2026-07-03, PDF page 1 SHA-256 536fd83ed8b389ad3f2588ad9f485f10975474e19054a3781163daf16973c69a
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv03072026.pdf
   -- “Kurşunsuz benzin 95 oktan” 7,5707 TL/Litre; “Kurşunsuz benzin 98 oktan” 8,2867 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 7 3)), (some (TaxKernel.Global.CalDay.ymd 2026 7 7)), 75707, 82867, "GİB CK10995 notice 18351, effective 2026-07-03"),
   -- 2026-07-06 GİB notice 18388, effective 2026-07-07, PDF page 1 SHA-256 e61fef7f5006f6631c60764a96e675683a54e5083835fabc2d0e6246e5b66afe
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv07072026.pdf
   -- “Kurşunsuz benzin 95 oktan” 7,5707 TL/Litre; “Kurşunsuz benzin 98 oktan” 8,2867 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 7 7)), (some (TaxKernel.Global.CalDay.ymd 2026 7 8)), 75707, 82867, "GİB CK10995 notice 18388, effective 2026-07-07"),
   -- 2026-07-07 GİB notice 18395, effective 2026-07-08, PDF page 1 SHA-256 c6388441f6f8b5a01fa1f2ac85219766e8cf6380712a40752db5640604adf495
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv08072026.pdf
   -- “Kurşunsuz benzin 95 oktan” 7,5707 TL/Litre; “Kurşunsuz benzin 98 oktan” 8,2867 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 7 8)), (some (TaxKernel.Global.CalDay.ymd 2026 7 10)), 75707, 82867, "GİB CK10995 notice 18395, effective 2026-07-08"),
   -- 2026-07-09 GİB notice 18416, effective 2026-07-10, PDF page 1 SHA-256 b479d77e4787215ee6e8c104afdb162959e6cb48251ed5d3f408ccd445a2115b
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv10072026.pdf
   -- “Kurşunsuz benzin 95 oktan” 7,5707 TL/Litre; “Kurşunsuz benzin 98 oktan” 8,2867 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 7 10)), (some (TaxKernel.Global.CalDay.ymd 2026 7 11)), 75707, 82867, "GİB CK10995 notice 18416, effective 2026-07-10"),
   -- 2026-07-10 GİB notice 18426, effective 2026-07-11, PDF page 1 SHA-256 02d234322e61db988a582aebbed7fb46a5622b340e7da94be1f140ded9b44cc7
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv11072026.pdf
   -- “Kurşunsuz benzin 95 oktan” 7,5707 TL/Litre; “Kurşunsuz benzin 98 oktan” 8,2867 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 7 11)), (some (TaxKernel.Global.CalDay.ymd 2026 7 15)), 75707, 82867, "GİB CK10995 notice 18426, effective 2026-07-11"),
   -- 2026-07-14 GİB notice 18454, effective 2026-07-15, PDF page 1 SHA-256 71d02eb9640e6a31f2cd65a005b99fbb666aa56610992166a40e2a24c3721e38
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_15072026.pdf
   -- “Kurşunsuz benzin 95 oktan” 6,2799 TL/Litre; “Kurşunsuz benzin 98 oktan” 6,9959 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 7 15)), (some (TaxKernel.Global.CalDay.ymd 2026 7 17)), 62799, 69959, "GİB CK10995 notice 18454, effective 2026-07-15"),
   -- 2026-07-16 GİB notice 18479, effective 2026-07-17, PDF page 1 SHA-256 9091615719498b992fa04d803d11f2db077a71812793ff94393fb87fd065244f
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_17072026.pdf.pdf
   -- “Kurşunsuz benzin 95 oktan” 5,3340 TL/Litre; “Kurşunsuz benzin 98 oktan” 6,0500 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 7 17)), (some (TaxKernel.Global.CalDay.ymd 2026 7 21)), 53340, 60500, "GİB CK10995 notice 18479, effective 2026-07-17"),
   -- 2026-07-20 GİB notice 18495, effective 2026-07-21, PDF page 1 SHA-256 7524ae340edbfae0c9219c3dd6b64d2f95d019724a547221a36804b5cf840d6a
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_21072026.pdf
   -- “Kurşunsuz benzin 95 oktan” 5,3340 TL/Litre; “Kurşunsuz benzin 98 oktan” 6,0500 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 7 21)), (some (TaxKernel.Global.CalDay.ymd 2026 7 23)), 53340, 60500, "GİB CK10995 notice 18495, effective 2026-07-21"),
   -- 2026-07-22 GİB notice 18517, effective 2026-07-23, PDF page 1 SHA-256 0117d392d26e92aead4782f8c4c09348646d8f962575adc5f475fc6cfe90366d
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_23072026.pdf
   -- “Kurşunsuz benzin 95 oktan” 4,2963 TL/Litre; “Kurşunsuz benzin 98 oktan” 5,0123 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 7 23)), (some (TaxKernel.Global.CalDay.ymd 2026 7 25)), 42963, 50123, "GİB CK10995 notice 18517, effective 2026-07-23"),
   -- 2026-07-24 GİB notice 18533, effective 2026-07-25, PDF page 1 SHA-256 31db07e878b15b16dca28e11dd27bb49877ec6be8030cfb740abd652603a6ae4
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_25072026.pdf
   -- “Kurşunsuz benzin 95 oktan” 4,2963 TL/Litre; “Kurşunsuz benzin 98 oktan” 5,0123 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 7 25)), (some (TaxKernel.Global.CalDay.ymd 2026 7 28)), 42963, 50123, "GİB CK10995 notice 18533, effective 2026-07-25"),
   -- 2026-07-27 GİB notice 18540, effective 2026-07-28, PDF page 1 SHA-256 0bbbb3aa1bda84a3b82d762fa1b3ccf9d167ae9c079f5681f3640c4a736b92aa
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_28072026.pdf
   -- “Kurşunsuz benzin 95 oktan” 4,2963 TL/Litre; “Kurşunsuz benzin 98 oktan” 5,0123 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 7 28)), (some (TaxKernel.Global.CalDay.ymd 2026 7 31)), 42963, 50123, "GİB CK10995 notice 18540, effective 2026-07-28"),
   -- 2026-07-30 GİB notice 18572, effective 2026-07-31, PDF page 1 SHA-256 b62b8222c0bd8cd6717823904270c14d093c4f81eca2b7fbb19a95d4f24bed93
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_31072026.pdf
   -- “Kurşunsuz benzin 95 oktan” 4,2963 TL/Litre; “Kurşunsuz benzin 98 oktan” 5,0123 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 7 31)), (some (TaxKernel.Global.CalDay.ymd 2026 8 4)), 42963, 50123, "GİB CK10995 notice 18572, effective 2026-07-31"),
   -- 2026-08-03 GİB notice 18592, effective 2026-08-04, PDF page 1 SHA-256 616260df35126cae0684302e3a944ee7f5bbc768ab676e4121b429557b96cc58
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_04082026.pdf
   -- “Kurşunsuz benzin 95 oktan” 4,2963 TL/Litre; “Kurşunsuz benzin 98 oktan” 5,0123 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 8 4)), (some (TaxKernel.Global.CalDay.ymd 2026 8 5)), 42963, 50123, "GİB CK10995 notice 18592, effective 2026-08-04"),
   -- 2026-08-04 GİB notice 18597, effective 2026-08-05, PDF page 1 SHA-256 536f4cd0ecfea4c1eca2f2e174b7040381f52aaebdc17a20ea542020f30e03e2
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv05082026.pdf
   -- “Kurşunsuz benzin 95 oktan” 4,2963 TL/Litre; “Kurşunsuz benzin 98 oktan” 5,0123 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 8 5)), (some (TaxKernel.Global.CalDay.ymd 2026 8 6)), 42963, 50123, "GİB CK10995 notice 18597, effective 2026-08-05"),
   -- 2026-08-05 GİB notice 18603, effective 2026-08-06, PDF page 1 SHA-256 0670a9dfe820eb1ae7281b79b5b0d7012e69bff63a020497cac75ec8ab22a599
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru06082026.pdf
   -- “Kurşunsuz benzin 95 oktan” 4,2963 TL/Litre; “Kurşunsuz benzin 98 oktan” 5,0123 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 8 6)), (some (TaxKernel.Global.CalDay.ymd 2026 8 7)), 42963, 50123, "GİB CK10995 notice 18603, effective 2026-08-06"),
   -- 2026-08-06 GİB notice 18613, effective 2026-08-07, PDF page 1 SHA-256 8b8712ebc7240c287768ea8e0977e9fd46fc3800c5cd71b094e1b57e4c1e9d8b
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru07082026.pdf
   -- “Kurşunsuz benzin 95 oktan” 7,9239 TL/Litre; “Kurşunsuz benzin 98 oktan” 8,6399 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 8 7)), (some (TaxKernel.Global.CalDay.ymd 2026 8 8)), 79239, 86399, "GİB CK10995 notice 18613, effective 2026-08-07"),
   -- 2026-08-07 GİB notice 18623, effective 2026-08-08, PDF page 1 SHA-256 e4d9e888f16956f51f42242e288ec22f7212908b45fc09fb9e24486f8293a7e9
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru08082026.pdf
   -- “Kurşunsuz benzin 95 oktan” 7,6258 TL/Litre; “Kurşunsuz benzin 98 oktan” 8,3418 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 8 8)), (some (TaxKernel.Global.CalDay.ymd 2026 8 11)), 76258, 83418, "GİB CK10995 notice 18623, effective 2026-08-08"),
   -- 2026-08-10 GİB notice 18628, effective 2026-08-11, PDF page 1 SHA-256 321a2e18677de76a77f11cc9be94aff974ebdd01884a7180111bd3d1ad8bd5b4
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv11082026.pdf
   -- “Kurşunsuz benzin 95 oktan” 7,1931 TL/Litre; “Kurşunsuz benzin 98 oktan” 7,9091 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 8 11)), (some (TaxKernel.Global.CalDay.ymd 2026 8 14)), 71931, 79091, "GİB CK10995 notice 18628, effective 2026-08-11"),
   -- 2026-08-13 GİB notice 18646, effective 2026-08-14, PDF page 1 SHA-256 b28556c4027094563c6b9c56b03a1064aa701393dd14dc9d6d8da453e67e3c4d
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv13082026.pdf
   -- “Kurşunsuz benzin 95 oktan” 6,7717 TL/Litre; “Kurşunsuz benzin 98 oktan” 7,4877 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 8 14)), (some (TaxKernel.Global.CalDay.ymd 2026 8 25)), 67717, 74877, "GİB CK10995 notice 18646, effective 2026-08-14"),
   -- 2026-08-24 GİB notice 18707, effective 2026-08-25, PDF page 1 SHA-256 944bd2b87c242dd8e2c65e9a5e472c2c9363073607bebf1ecaf85914e5dc9726
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv25082026.pdf
   -- “Kurşunsuz benzin 95 oktan” 6,0116 TL/Litre; “Kurşunsuz benzin 98 oktan” 6,7276 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 8 25)), (some (TaxKernel.Global.CalDay.ymd 2026 9 3)), 60116, 67276, "GİB CK10995 notice 18707, effective 2026-08-25"),
   -- 2026-09-02 GİB notice 18766, effective 2026-09-03, PDF page 1 SHA-256 0389aee8807e3457f79c5ce2eb54a9ce8b8383df87bdb218950f0d8a7fa8b6ba
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv03092026.pdf
   -- “Kurşunsuz benzin 95 oktan” 6,0116 TL/Litre; “Kurşunsuz benzin 98 oktan” 6,7276 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 9 3)), (some (TaxKernel.Global.CalDay.ymd 2026 9 4)), 60116, 67276, "GİB CK10995 notice 18766, effective 2026-09-03"),
   -- 2026-09-03 GİB notice 18777, effective 2026-09-04, PDF page 1 SHA-256 02d2b1c6d9c0d1537a1bc7804df081273ae249f00658007b68e5ca56b9ed14d8
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv04092026.pdf
   -- “Kurşunsuz benzin 95 oktan” 5,3260 TL/Litre; “Kurşunsuz benzin 98 oktan” 6,0420 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 9 4)), (some (TaxKernel.Global.CalDay.ymd 2026 9 12)), 53260, 60420, "GİB CK10995 notice 18777, effective 2026-09-04"),
   -- 2026-09-11 GİB notice 18842, effective 2026-09-12, PDF page 1 SHA-256 c15a298edcf45eaae079f8f2f0465440c257dbcb60fed5f2130f8da90263b0a6
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv12092026.pdf
   -- “Kurşunsuz benzin 95 oktan” 4,4378 TL/Litre; “Kurşunsuz benzin 98 oktan” 5,1538 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 9 12)), (some (TaxKernel.Global.CalDay.ymd 2026 10 1)), 44378, 51538, "GİB CK10995 notice 18842, effective 2026-09-12")]

def gib10995DieselWindows : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × Int × String) :=
  [
   -- 2026-03-05 GİB notice 17225, effective 2026-03-05, PDF page 1 SHA-256 45d05d288981fe37fdb01e37b1d71a48cdba38b85281536f57113c444febd6a0
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv05032026.pdf
   -- “Motorin” 6,1166 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 3 5)), (some (TaxKernel.Global.CalDay.ymd 2026 3 7)), 61166, "GİB CK10995 notice 17225, effective 2026-03-05"),
   -- 2026-03-06 GİB notice 17263, effective 2026-03-07, PDF page 1 SHA-256 66f4f125f4e4948ee6b3c218254e0cd5eeff24374c12a27d6d61036ff5d9952f
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv06032026.pdf
   -- “Motorin” 3,2733 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 3 7)), (some (TaxKernel.Global.CalDay.ymd 2026 3 10)), 32733, "GİB CK10995 notice 17263, effective 2026-03-07"),
   -- 2026-03-09 GİB notice 17280, effective 2026-03-10, PDF page 1 SHA-256 c411f718eab5144f37796dcdfc8c9a024c607abaf5a3a093b1c6cc858753148c
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv09032026.pdf
   -- “Motorin” 1,9368 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 3 10)), (some (TaxKernel.Global.CalDay.ymd 2026 3 11)), 19368, "GİB CK10995 notice 17280, effective 2026-03-10"),
   -- 2026-03-10 GİB notice 17294, effective 2026-03-11, PDF page 1 SHA-256 9732b196dcc9ad7c1676e30afcb3b9ae54092d83c32bb2f5e357b1559dac1b10
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv10032026.pdf.pdf
   -- “Motorin” 1,9368 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 3 11)), (some (TaxKernel.Global.CalDay.ymd 2026 3 12)), 19368, "GİB CK10995 notice 17294, effective 2026-03-11"),
   -- 2026-03-11 GİB notice 17314, effective 2026-03-12, PDF page 1 SHA-256 ed84ce7f24ffc4516e82a5cf5ad0859c38fd06a8c960a258e50957a38591a618
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv12032026.pdf
   -- “Motorin” 4,8048 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 3 12)), (some (TaxKernel.Global.CalDay.ymd 2026 3 13)), 48048, "GİB CK10995 notice 17314, effective 2026-03-12"),
   -- 2026-03-12 GİB notice 17333, effective 2026-03-13, PDF page 1 SHA-256 f04f0842efc8fb1a40e620a6404915951ae48f8e89ebb03d278fc889ef110996
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv13032026.pdf
   -- “Motorin” 2,9037 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 3 13)), (some (TaxKernel.Global.CalDay.ymd 2026 3 14)), 29037, "GİB CK10995 notice 17333, effective 2026-03-13"),
   -- 2026-03-13 GİB notice 17347, effective 2026-03-14, PDF page 1 SHA-256 b29ee178a22597bce6fa388e47d171fbc1216593f4144eede93cf41f9ccd9b02
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv14032026.pdf
   -- “Motorin” 0,4812 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 3 14)), (some (TaxKernel.Global.CalDay.ymd 2026 3 18)), 4812, "GİB CK10995 notice 17347, effective 2026-03-14"),
   -- 2026-03-17 GİB notice 17369, effective 2026-03-18, PDF page 1 SHA-256 bc7815a1220078caf5a8876d27897e5cc43a88d32e7452eca3822348ca4550fa
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv18032026.pdf
   -- “Motorin” 0,4812 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 3 18)), (some (TaxKernel.Global.CalDay.ymd 2026 3 20)), 4812, "GİB CK10995 notice 17369, effective 2026-03-18"),
   -- 2026-03-19 GİB notice 17381, effective 2026-03-20, PDF page 1 SHA-256 6d52b792f67505b3062fc1cdba0e0361cfc667157062a14eb1877dd2bf14fc85
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv19032026.pdf
   -- “Motorin” 0,0000 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 3 20)), (some (TaxKernel.Global.CalDay.ymd 2026 3 24)), 0, "GİB CK10995 notice 17381, effective 2026-03-20"),
   -- 2026-03-23 GİB notice 17395, effective 2026-03-24, PDF page 1 SHA-256 0f16d8d03a6fb9ddbcc2e89a326a220c590391ff08c10dbb8adad5f7c248aec8
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv24032026.pdf
   -- “Motorin” 0,0000 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 3 24)), (some (TaxKernel.Global.CalDay.ymd 2026 3 25)), 0, "GİB CK10995 notice 17395, effective 2026-03-24"),
   -- 2026-03-24 GİB notice 17411, effective 2026-03-25, PDF page 1 SHA-256 94409d321cee1f681bc8109731735c303f93d7d3f8c993dd9b778cd75a806fb0
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv25032026.pdf
   -- “Motorin” 0,0000 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 3 25)), (some (TaxKernel.Global.CalDay.ymd 2026 4 2)), 0, "GİB CK10995 notice 17411, effective 2026-03-25"),
   -- 2026-04-01 GİB notice 17507, effective 2026-04-02, PDF page 1 SHA-256 fbd4e3ae62a4357b072ceabec58df8891464dd29d4a5dde651599557cc27103d
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv02042026.pdf
   -- “Motorin” 0,0000 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 4 2)), (some (TaxKernel.Global.CalDay.ymd 2026 4 8)), 0, "GİB CK10995 notice 17507, effective 2026-04-02"),
   -- 2026-04-07 GİB notice 17586, effective 2026-04-08, PDF page 1 SHA-256 22ac4061c599b39230e4822dd90cdfab8057a949650173105cb2877768ea6aa5
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv08042026.pdf
   -- “Motorin” 0,0000 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 4 8)), (some (TaxKernel.Global.CalDay.ymd 2026 4 10)), 0, "GİB CK10995 notice 17586, effective 2026-04-08"),
   -- 2026-04-09 GİB notice 17627, effective 2026-04-10, PDF page 1 SHA-256 a72548b174e8451f4512b2bc5b25316822737633d9d2916e56c2419e8c2363f0
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv10042026.pdf.pdf
   -- “Motorin” 0,0000 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 4 10)), (some (TaxKernel.Global.CalDay.ymd 2026 4 11)), 0, "GİB CK10995 notice 17627, effective 2026-04-10"),
   -- 2026-04-10 GİB notice 17642, effective 2026-04-11, PDF page 1 SHA-256 e12cbbd327570351d0b4ef23860b28cb93a634e75e4573238fc36b44312874d1
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv11042026.pdf.pdf
   -- “Motorin” 0,0000 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 4 11)), (some (TaxKernel.Global.CalDay.ymd 2026 4 28)), 0, "GİB CK10995 notice 17642, effective 2026-04-11"),
   -- 2026-04-27 GİB notice 17806, effective 2026-04-28, PDF page 1 SHA-256 58eee384a257f4e416eaa851a8127a6210a0f614fd0297644b627e9288790080
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv28042026.pdf.pdf
   -- “Motorin” 0,0000 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 4 28)), (some (TaxKernel.Global.CalDay.ymd 2026 5 7)), 0, "GİB CK10995 notice 17806, effective 2026-04-28"),
   -- 2026-05-06 GİB notice 17897, effective 2026-05-07, PDF page 1 SHA-256 180365a5850780e083dc1d24d58e310a84826938fc8c202ac67f7168349fbe66
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv07052026.pdf
   -- “Motorin” 0,0000 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 5 7)), (some (TaxKernel.Global.CalDay.ymd 2026 5 8)), 0, "GİB CK10995 notice 17897, effective 2026-05-07"),
   -- 2026-05-07 GİB notice 17907, effective 2026-05-08, PDF page 1 SHA-256 4c1e77bf18c793904e31382b791f20706128670c4922bdb84dd2dc480b0f688f
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv08052026.pdf
   -- “Motorin” 0,0000 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 5 8)), (some (TaxKernel.Global.CalDay.ymd 2026 5 9)), 0, "GİB CK10995 notice 17907, effective 2026-05-08"),
   -- 2026-05-08 GİB notice 17924, effective 2026-05-09, PDF page 1 SHA-256 32b2e279470f0e5f883c1141cf3bab2e8430668f060c37b8f7549fe08415b328
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv09052026.pdf
   -- “Motorin” 1,3503 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 5 9)), (some (TaxKernel.Global.CalDay.ymd 2026 5 12)), 13503, "GİB CK10995 notice 17924, effective 2026-05-09"),
   -- 2026-05-11 GİB notice 17943, effective 2026-05-12, PDF page 1 SHA-256 97f419942953273978ad0ac8a50ab5e35e22cea48b7546fe484e6de2d91f488a
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv12052026.pdf
   -- “Motorin” 0,0000 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 5 12)), (some (TaxKernel.Global.CalDay.ymd 2026 5 14)), 0, "GİB CK10995 notice 17943, effective 2026-05-12"),
   -- 2026-05-13 GİB notice 17972, effective 2026-05-14, PDF page 1 SHA-256 9d3779af426e61aa422dc61500bb1c403a171dc3ca7486f1c5e14c296a846bcf
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv14052026.pdf
   -- “Motorin” 0,0000 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 5 14)), (some (TaxKernel.Global.CalDay.ymd 2026 5 27)), 0, "GİB CK10995 notice 17972, effective 2026-05-14"),
   -- 2026-05-26 GİB notice 18066, effective 2026-05-27, PDF page 1 SHA-256 50bd78cc161e3bf69020761dccbd836b7e0ed874e8238ca47deb5658c47adce0
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv27052026.pdf
   -- “Motorin” 0,0000 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 5 27)), (some (TaxKernel.Global.CalDay.ymd 2026 6 2)), 0, "GİB CK10995 notice 18066, effective 2026-05-27"),
   -- 2026-06-01 GİB notice 18073, effective 2026-06-02, PDF page 1 SHA-256 0a18488015fb4f3d7390a48351c852c0b7cb9e52e51d59b8751ad8760227e868
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv02062026.pdf.pdf
   -- “Motorin” 4,5156 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 6 2)), (some (TaxKernel.Global.CalDay.ymd 2026 6 3)), 45156, "GİB CK10995 notice 18073, effective 2026-06-02"),
   -- 2026-06-02 GİB notice 18090, effective 2026-06-03, PDF page 1 SHA-256 feb63575c1c0d1ef22103fffd5e0f4fd01cc9774ece999d8bf5467552bb5ada8
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv03062026.pdf
   -- “Motorin” 2,0480 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 6 3)), (some (TaxKernel.Global.CalDay.ymd 2026 6 6)), 20480, "GİB CK10995 notice 18090, effective 2026-06-03"),
   -- 2026-06-05 GİB notice 18127, effective 2026-06-06, PDF page 1 SHA-256 6e687e35bf00b007fc854c28ba1ac4c86a9ec1ee22e5354bdeb6ca517f29daa0
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv06062026.pdf
   -- “Motorin” 2,0480 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 6 6)), (some (TaxKernel.Global.CalDay.ymd 2026 6 16)), 20480, "GİB CK10995 notice 18127, effective 2026-06-06"),
   -- 2026-06-15 GİB notice 18200, effective 2026-06-16, PDF page 1 SHA-256 777da0850041f8b1d8cc64574685057e98a7b68db24114123e3ae6c7986edbdb
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv16062026.pdf
   -- “Motorin” 5,1139 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 6 16)), (some (TaxKernel.Global.CalDay.ymd 2026 6 17)), 51139, "GİB CK10995 notice 18200, effective 2026-06-16"),
   -- 2026-06-16 GİB notice 18208, effective 2026-06-17, PDF page 1 SHA-256 6edf98812c258fb7a7e1f9cf1f83bd5f011b25ce4f0fbe6ef41411dff2552ba2
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv17062026.pdf
   -- “Motorin” 6,1538 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 6 17)), (some (TaxKernel.Global.CalDay.ymd 2026 6 18)), 61538, "GİB CK10995 notice 18208, effective 2026-06-17"),
   -- 2026-06-17 GİB notice 18222, effective 2026-06-18, PDF page 1 SHA-256 86941138a83d5ce71718fe24fab547362b10de752db062845dc85738b3e05a2e
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv18062026.pdf
   -- “Motorin” 7,3052 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 6 18)), (some (TaxKernel.Global.CalDay.ymd 2026 6 19)), 73052, "GİB CK10995 notice 18222, effective 2026-06-18"),
   -- 2026-06-18 GİB notice 18240, effective 2026-06-19, PDF page 1 SHA-256 f6c85566dc31ab4803a24e2712343a547d110693a441581b7c591c10dcaee697
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv19062026.pdf
   -- “Motorin” 7,3052 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 6 19)), (some (TaxKernel.Global.CalDay.ymd 2026 7 2)), 73052, "GİB CK10995 notice 18240, effective 2026-06-19"),
   -- 2026-07-01 GİB notice 18345, effective 2026-07-02, PDF page 1 SHA-256 04ee82ed5c72642c7354ccb58c72ae5925ec1794dc7c914644f5ae9ce939fee9
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv02072026.pdf
   -- “Motorin” 7,3052 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 7 2)), (some (TaxKernel.Global.CalDay.ymd 2026 7 3)), 73052, "GİB CK10995 notice 18345, effective 2026-07-02"),
   -- 2026-07-02 GİB notice 18351, effective 2026-07-03, PDF page 1 SHA-256 536fd83ed8b389ad3f2588ad9f485f10975474e19054a3781163daf16973c69a
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv03072026.pdf
   -- “Motorin” 7,3052 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 7 3)), (some (TaxKernel.Global.CalDay.ymd 2026 7 7)), 73052, "GİB CK10995 notice 18351, effective 2026-07-03"),
   -- 2026-07-06 GİB notice 18388, effective 2026-07-07, PDF page 1 SHA-256 e61fef7f5006f6631c60764a96e675683a54e5083835fabc2d0e6246e5b66afe
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv07072026.pdf
   -- “Motorin” 6,2106 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 7 7)), (some (TaxKernel.Global.CalDay.ymd 2026 7 8)), 62106, "GİB CK10995 notice 18388, effective 2026-07-07"),
   -- 2026-07-07 GİB notice 18395, effective 2026-07-08, PDF page 1 SHA-256 c6388441f6f8b5a01fa1f2ac85219766e8cf6380712a40752db5640604adf495
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv08072026.pdf
   -- “Motorin” 5,5765 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 7 8)), (some (TaxKernel.Global.CalDay.ymd 2026 7 10)), 55765, "GİB CK10995 notice 18395, effective 2026-07-08"),
   -- 2026-07-09 GİB notice 18416, effective 2026-07-10, PDF page 1 SHA-256 b479d77e4787215ee6e8c104afdb162959e6cb48251ed5d3f408ccd445a2115b
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv10072026.pdf
   -- “Motorin” 2,9981 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 7 10)), (some (TaxKernel.Global.CalDay.ymd 2026 7 11)), 29981, "GİB CK10995 notice 18416, effective 2026-07-10"),
   -- 2026-07-10 GİB notice 18426, effective 2026-07-11, PDF page 1 SHA-256 02d234322e61db988a582aebbed7fb46a5622b340e7da94be1f140ded9b44cc7
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv11072026.pdf
   -- “Motorin” 4,7976 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 7 11)), (some (TaxKernel.Global.CalDay.ymd 2026 7 15)), 47976, "GİB CK10995 notice 18426, effective 2026-07-11"),
   -- 2026-07-14 GİB notice 18454, effective 2026-07-15, PDF page 1 SHA-256 71d02eb9640e6a31f2cd65a005b99fbb666aa56610992166a40e2a24c3721e38
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_15072026.pdf
   -- “Motorin” 4,7976 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 7 15)), (some (TaxKernel.Global.CalDay.ymd 2026 7 17)), 47976, "GİB CK10995 notice 18454, effective 2026-07-15"),
   -- 2026-07-16 GİB notice 18479, effective 2026-07-17, PDF page 1 SHA-256 9091615719498b992fa04d803d11f2db077a71812793ff94393fb87fd065244f
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_17072026.pdf.pdf
   -- “Motorin” 2,2002 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 7 17)), (some (TaxKernel.Global.CalDay.ymd 2026 7 21)), 22002, "GİB CK10995 notice 18479, effective 2026-07-17"),
   -- 2026-07-20 GİB notice 18495, effective 2026-07-21, PDF page 1 SHA-256 7524ae340edbfae0c9219c3dd6b64d2f95d019724a547221a36804b5cf840d6a
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_21072026.pdf
   -- “Motorin” 1,2671 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 7 21)), (some (TaxKernel.Global.CalDay.ymd 2026 7 23)), 12671, "GİB CK10995 notice 18495, effective 2026-07-21"),
   -- 2026-07-22 GİB notice 18517, effective 2026-07-23, PDF page 1 SHA-256 0117d392d26e92aead4782f8c4c09348646d8f962575adc5f475fc6cfe90366d
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_23072026.pdf
   -- “Motorin” 1,2671 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 7 23)), (some (TaxKernel.Global.CalDay.ymd 2026 7 25)), 12671, "GİB CK10995 notice 18517, effective 2026-07-23"),
   -- 2026-07-24 GİB notice 18533, effective 2026-07-25, PDF page 1 SHA-256 31db07e878b15b16dca28e11dd27bb49877ec6be8030cfb740abd652603a6ae4
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_25072026.pdf
   -- “Motorin” 0,0000 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 7 25)), (some (TaxKernel.Global.CalDay.ymd 2026 7 28)), 0, "GİB CK10995 notice 18533, effective 2026-07-25"),
   -- 2026-07-27 GİB notice 18540, effective 2026-07-28, PDF page 1 SHA-256 0bbbb3aa1bda84a3b82d762fa1b3ccf9d167ae9c079f5681f3640c4a736b92aa
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_28072026.pdf
   -- “Motorin” 1,3494 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 7 28)), (some (TaxKernel.Global.CalDay.ymd 2026 7 31)), 13494, "GİB CK10995 notice 18540, effective 2026-07-28"),
   -- 2026-07-30 GİB notice 18572, effective 2026-07-31, PDF page 1 SHA-256 b62b8222c0bd8cd6717823904270c14d093c4f81eca2b7fbb19a95d4f24bed93
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_31072026.pdf
   -- “Motorin” 0,0000 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 7 31)), (some (TaxKernel.Global.CalDay.ymd 2026 8 4)), 0, "GİB CK10995 notice 18572, effective 2026-07-31"),
   -- 2026-08-03 GİB notice 18592, effective 2026-08-04, PDF page 1 SHA-256 616260df35126cae0684302e3a944ee7f5bbc768ab676e4121b429557b96cc58
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_04082026.pdf
   -- “Motorin” 0,0000 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 8 4)), (some (TaxKernel.Global.CalDay.ymd 2026 8 5)), 0, "GİB CK10995 notice 18592, effective 2026-08-04"),
   -- 2026-08-04 GİB notice 18597, effective 2026-08-05, PDF page 1 SHA-256 536f4cd0ecfea4c1eca2f2e174b7040381f52aaebdc17a20ea542020f30e03e2
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv05082026.pdf
   -- “Motorin” 4,4368 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 8 5)), (some (TaxKernel.Global.CalDay.ymd 2026 8 6)), 44368, "GİB CK10995 notice 18597, effective 2026-08-05"),
   -- 2026-08-05 GİB notice 18603, effective 2026-08-06, PDF page 1 SHA-256 0670a9dfe820eb1ae7281b79b5b0d7012e69bff63a020497cac75ec8ab22a599
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru06082026.pdf
   -- “Motorin” 7,7468 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 8 6)), (some (TaxKernel.Global.CalDay.ymd 2026 8 7)), 77468, "GİB CK10995 notice 18603, effective 2026-08-06"),
   -- 2026-08-06 GİB notice 18613, effective 2026-08-07, PDF page 1 SHA-256 8b8712ebc7240c287768ea8e0977e9fd46fc3800c5cd71b094e1b57e4c1e9d8b
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru07082026.pdf
   -- “Motorin” 7,7468 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 8 7)), (some (TaxKernel.Global.CalDay.ymd 2026 8 8)), 77468, "GİB CK10995 notice 18613, effective 2026-08-07"),
   -- 2026-08-07 GİB notice 18623, effective 2026-08-08, PDF page 1 SHA-256 e4d9e888f16956f51f42242e288ec22f7212908b45fc09fb9e24486f8293a7e9
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru08082026.pdf
   -- “Motorin” 7,7468 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 8 8)), (some (TaxKernel.Global.CalDay.ymd 2026 8 11)), 77468, "GİB CK10995 notice 18623, effective 2026-08-08"),
   -- 2026-08-10 GİB notice 18628, effective 2026-08-11, PDF page 1 SHA-256 321a2e18677de76a77f11cc9be94aff974ebdd01884a7180111bd3d1ad8bd5b4
   -- https://cdn.gib.gov.tr/api/gibportal-file/file/getFile?objectKey=DUYURU/UNIVERSAL/2026/Duyuru_otv11082026.pdf
   -- “Motorin” 7,7468 TL/Litre.
   ((some (TaxKernel.Global.CalDay.ymd 2026 8 11)), (some (TaxKernel.Global.CalDay.ymd 2026 8 13)), 77468, "GİB CK10995 notice 18628, effective 2026-08-11")]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard gib10995PetrolWindows.length == 53
#guard gib10995DieselWindows.length == 48

end TrGlobal.Y2026
