import R4Common

/-! # BF 2025: Property (P3-P7; generated from specs/pkgs/bf.json)

Contribution foncière, built property used as housing (0,1 % of cadastral value) (CGI 2023 art. 270-271, 275-276 (art. 275 as amended by loi n° 042-2021/AN; LF 2024/LFR 2024 checked)): art. 275: base = cadastral value set by the tax administration; art. 276 1): built property 0,1 % (housing) / 0,2 % (other use); art. 271: the main residence of persons effectively taxed to the taxe de résidence, or over 60, is exempt — the household's home is treated as exempt, other buildings as let housing.

Contribution foncière, unbuilt property (0,2 % of cadastral value) (CGI 2023 art. 272-276 (LF 2024/LFR 2024 checked)): art. 276 2): unbuilt property 0,2 % of the cadastral value.

Droit de mutation à titre onéreux d'immeubles (5 %) (CGI 2023 art. 409-410 (art. 410 as amended by loi n° 029-2022/ALT art. 54; LF 2024/LFR 2024 checked)): art. 410 1): transfers for consideration of immovables or real rights 5 %, on the price plus charges or an expert estimate (art. 409). -/

namespace BfGlobal
open TaxKernel TaxKernel.Global

def cfBuilt : Family :=
  R4.propertyValueFamily "Contribution foncière, built property used as housing (0,1 % of cadastral value)" 10 [.realEstate] "CGI 2023 art. 270-271, 275-276 (art. 275 as amended by loi n° 042-2021/AN; LF 2024/LFR 2024 checked)"

def cfBuiltT : CanonGlobal := { id := "h", household := { id := "h" }, assets := [{ kind := .realEstate, value := 1000000 }, { kind := .vehicle, value := 1000000 }] }
#guard ((cfBuilt.run [] cfBuiltT []).map (·.due)) == [1000]

def cfLand : Family :=
  R4.propertyValueFamily "Contribution foncière, unbuilt property (0,2 % of cadastral value)" 20 [.land] "CGI 2023 art. 272-276 (LF 2024/LFR 2024 checked)"

def cfLandT : CanonGlobal := { id := "h", household := { id := "h" }, assets := [{ kind := .land, value := 1000000 }, { kind := .vehicle, value := 1000000 }] }
#guard ((cfLand.run [] cfLandT []).map (·.due)) == [2000]

def mutImm : Family :=
  R4.transferDutyFamily "Droit de mutation à titre onéreux d'immeubles (5 %)" 500 [.home, .realEstate, .land] "CGI 2023 art. 409-410 (art. 410 as amended by loi n° 029-2022/ALT art. 54; LF 2024/LFR 2024 checked)"

def mutImmT : CanonGlobal := { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 1000000 }] }
#guard ((mutImm.run [] mutImmT []).map (·.due)) == [50000]

/-- 2025 fix (erratum, new tax): LFR 2025 (loi n° 014-2025/ALT, promulgated 23.10.2025) art. 7
created the taxe additionnelle sur les terrains non mis en valeur (CGI arts. 279-1 to 279-8). An asset has no area,
use or zone: listed, not computed. -/
def landSurchargeNote : String :=
  "Taxe additionnelle sur les terrains non mis en valeur (CGI arts. 279-1 to 279-8, LFR 2025 (loi n° 014-2025/ALT) art. 7, from 23.10.2025): annual tariff per m2 by use and zone 1 / 2 / 3 (habitation 1 000 / 750 / 500 F CFA; commerce, liberal professions, industry and crafts 2 500 / 2 000 / 1 750; teaching and health 1 000 / 750 / 500; other uses 750 / 500 / 300), +20 % for each further year late, on undeveloped plots in developed urban zones, in addition to the contribution foncière: not modelled (no plot area, use or zone input)"

def propertyNotes (g : CanonGlobal) : List String :=
  if g.assets.any (·.kind == .land) then [landSurchargeNote] else []

#guard propertyNotes cfLandT == [landSurchargeNote]
#guard propertyNotes cfBuiltT == []

end BfGlobal
