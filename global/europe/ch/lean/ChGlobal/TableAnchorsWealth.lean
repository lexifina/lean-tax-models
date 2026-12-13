/-! Cantonal wealth-tax tariffs in force in 2025, parsed by `the build tools` from the saved Global law
repository files (lexifina/switzerland-<canton>-law, one file per article version; see ch/law/ARCHIVE_INDEX.tsv), which
the parser alone reads:
  wealth_AG_art-055_switzerland-aargau-law.md sha256 817705a0619b0b3553b9fbbcd489cb8e1d3ac6a2162eab697177b7079d8e4605
  wealth_AI_art-045_switzerland-appenzell-innerrhoden-law.md sha256 d5f8f319dc1a516c4257b9e19f6927a6d7ad56990e8bd09c9a06d22de86888cd
  wealth_BE_art-065_switzerland-bern-law.md sha256 bddca6cb5e163456f50c30002c322bb60decc6be7f53aed5fdd93dd1e658173b
  wealth_BL_sgs331_clex_v3502_20261212.txt sha256 ff8692015c1371b1501a067713f8a44b7a3f45b722c1f2d58c69803047cdf347
  wealth_BS_art-050_v2023_switzerland-basel-stadt-law.md sha256 f42c084bcc466e15f7c5e74eec5f4818acbbe2804c512f802a8185d00242163c
  wealth_FR_art-062_switzerland-fribourg-law.md sha256 d1a8e69150f9898c0644b48bd3c5e9b4579d8627894f971912944d0984e73bd2
  wealth_GL_art-046_v2013_switzerland-glarus-law.md sha256 ff1930bb924f3fab09264b85c56a2a44f1e84b406ac449a56282ab0db7fad2f4
  wealth_GR_art-004_head_switzerland-graubunden-law.md sha256 73f53bf145db620c6efc44d6fc92eee077e4e8b7424ff55fa494403f571bc152
  wealth_GR_art-064_v2014_switzerland-graubunden-law.md sha256 dfeee3f9e1aceec8deda0aa0c89703a6a2e89fae74dee7df6e638c954af14aea
  wealth_LU_art-060_switzerland-lucerne-law.md sha256 2d614fffad5a818166a7bafc2a4842426d9df60f4649dbb7ddb12e9ad6dc4dc4
  wealth_NE_art-053_v2026_switzerland-neuchatel-law.md sha256 3e306e8b7eec6a567e6e40542447d71df1c1ad203ed24351dd81531663708747
  wealth_NE_lcdir631.0_wb20240527.txt sha256 1b899e17efa62eac8042205e3fccbddb77a34b8705c40ab714eb471de0755478
  wealth_NW_art-054_switzerland-nidwalden-law.md sha256 0f8a37b948a80735352a08b0fcb64fcfc78b0f5e2ade1f1fb8d4a6839adc4fbf
  wealth_OW_art-055_switzerland-obwalden-law.md sha256 4ace9d89d4a7b0772fee8e53747b5fc9d2a5c9e2b3f9dcde91173509b6c7b1db
  wealth_SG_art-065_switzerland-st-gallen-law.md sha256 c876bbbaa832a0256c8ea9a25138bbc3b8b776d648851bdfe35916e8b2e5474c
  wealth_SH_art-049_v2024_switzerland-schaffhausen-law.md sha256 caaf3bd1848703ec9b5e3ffe13181c13220f776f9c21852f5fd8ddf7fe5cc240
  wealth_SO_art-072_switzerland-solothurn-law.md sha256 86b7cc43807743976b5707d5857b3cf6b84116281fbc22eb0904fdc738455826
  wealth_TG_art-054_switzerland-thurgau-law.md sha256 15f676d34d46849d8a7b10cba5688cf015fa5e97a3f394450fa11f4ed8d3433c
  wealth_UR_art-057_switzerland-uri-law.md sha256 e299b4a1ff946271d102402370750c9c35adf7e844fbdffc7a38b5af6716dea7
  wealth_VS_art-060_switzerland-valais-law.md sha256 34119b9050029fd098d40fdaaa6b7b26977d2c1df2075780ca5457c9cec58880
  wealth_ZG_art-044_switzerland-zug-law.md sha256 ae5651ca50d32ef5544461fdff253eac4b56db4d429d6e7fe7cda8c19ccaa550
  wealth_ZG_art-045_switzerland-zug-law.md sha256 116bda2b3357bdcbf437887f5f35eae0d312d6433564d12100d3a7d204990700
Bands (lower bound in CHF, rate in 1/1,000,000); GR and ZG are the statutory amounts before
indexation. Do not edit. -/

namespace ChWealthAnchors

def beTarif : List (Int × Int) := [(0, 0), (36000, 400), (77000, 700), (216000, 800), (437000, 1000), (808000, 1200), (1359000, 1300), (3728000, 1350), (6303000, 1250)]
def beFree : Int := 100000
def bsTarifA : List (Int × Int) := [(0, 4500), (250000, 6500), (750000, 7900)]
def bsTarifB : List (Int × Int) := [(0, 4500), (400000, 6500), (1200000, 7900)]
def agTarif : List (Int × Int) := [(0, 700), (107000, 1000), (214000, 1200), (321000, 1400), (428000, 1600)]
def zgTarifStat : List (Int × Int) := [(0, 425), (250000, 850), (500000, 1275), (750000, 1700)]
def grTarifStat : List (Int × Int) := [(0, 900), (70000, 1100), (112000, 1400), (154000, 1500), (210000, 1600), (280000, 1850), (420000, 2150)]
def grTopStat : Int × Int := (622000, 1700)
def shTarif : List (Int × Int) := [(0, 900), (350000, 1900), (750000, 2950)]
def shTop : Int × Int := (1750000, 2300)
def soTarif : List (Int × Int) := [(0, 750), (50000, 1000), (100000, 1250), (150000, 1000), (1000000, 1400), (2000000, 1500)]
def soTop : Int × Int := (3000000, 1300)
def frTarif : List (Int × Int) := [(0, 500), (50000, 1100), (100000, 1800), (200000, 2500), (400000, 3100), (700000, 3500), (1000000, 3700)]
def frTop : Int × Int := (1200000, 2900)
def tgRate : Int := 1100
def urRate : Int := 1000
def glRate : Int := 3000
def vsClasses : List (Int × Int) := [(1000, 1000), (11000, 1200), (21000, 1300), (31000, 1500), (51000, 1700), (101000, 1900), (201000, 2000), (301000, 2100), (401000, 2200), (501000, 2260), (601000, 2320), (701000, 2380), (801000, 2440), (901000, 2500), (1001000, 2550), (1101000, 2600), (1201000, 2650), (1301000, 2700), (1401000, 2750), (1501000, 2800), (1601000, 2850), (1701000, 2900), (1801000, 2950), (1901000, 3000)]
def vsOpen : Int × Int := (2001000, 3000)
def blFree : Int := 10000
def blTarif : List (Int × Int) := [(0, 1100), (150000, 2900), (350000, 3300)]
def neTarif : List (Int × Int) := [(0, 0), (50000, 3000), (200000, 4000), (350000, 5000)]
def neTop : Int × Int := (500000, 3600)
def neSplitPct : Int := 52
def aiRate : Int := 1500
def luRate : Int := 750
def owRate : Int := 200
def sgRate : Int := 1700
def nwRate : Int := 250

end ChWealthAnchors
