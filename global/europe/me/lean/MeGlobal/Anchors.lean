import MeGlobal.Capital
import MeGlobal.Corporate
import MeGlobal.G3Vehicles7
import MeGlobal.K4Excise8
import MeGlobal.Property
import MeGlobal.Social
import MeGlobal.Y2026.Model

/-!
# MeGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/me_gl_330331_clan-002_20261213.md (sha256 8ff0a5a34b580cef, offset 90), in force: Zakon o socijalnoj i dječjoj zaštiti čl. 44 st. 1 tačka 1 as replaced by Sl. list CG 145/2021 čl. 2 (lexifina/montenegro-law@f110fb5, sluzbenilist.me/propisi/330331): 30,00 EUR a month = 360 a year; čl. 42 st. 2 (čl. 1, law/me_gl_330331_clan-001_20261213.md): "Pravo na dodatak za djecu imaju petoro djece u porodici."; amending acts 2023/317727, 2024/369947, 2025/380601, 385767, 389469 do not change čl. 44 st. 1 tačka 1 (checked); in force 2026. exact values: 2 children under 18 -> 2*30*12 = 720; 6 children -> min(6,5)*360 = 1800: "1) do navršene 18. godine života 30.00 eura;". Reviewed. -/
theorem anchor_MeGlobal_Y2026_dodatakZaDjecuAmount26_o3 : MeGlobal.Y2026.dodatakZaDjecuAmount26 { id := "t", year := 2026, household := { id := "t", year := 2026, children := [{ age := 5 }, { age := 17 }] } } = some 720 ∧ MeGlobal.Y2026.dodatakZaDjecuAmount26 { id := "t", year := 2026, household := { id := "t", year := 2026, children := [{ age := 1 }, { age := 2 }, { age := 3 }, { age := 4 }, { age := 6 }, { age := 7 }] } } = some 1800 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/me_pit_160-2025_clan-003_gl_20261212.md (sha256 666e00b11461862e, offset 551), in force: Zakon o porezu na dohodak fizičkih lica, član 10 as replaced by član 3 of the amending law Sl. list CG 160/2025 (in force 30.12.2025), lexifina/montenegro-law@f110fb5 (official: sluzbenilist.me/propisi/389429): tačka 3 (capital gains, član 12 stav 2 tačka 3 to 9): "3) iznosi 15% od poreske osnovice za prihode iz člana 12 stav 2 tačka 2 al. 2 i 3 i tač. 3 do 9 ovog zakona.". Reviewed. -/
theorem anchor_MeGlobal_Capital_tax : MeGlobal.Capital.tax 10000 = 10000 * 15 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/me_gl_333948_clan-001_20261213.md (sha256 d4947d1ebf9b3d75, offset 1680), in force: Zakon o porezu na dobit pravnih lica čl. 28 as replaced by čl. 6 of the amending law (lexifina/montenegro-law@f110fb5, sluzbenilist.me/propisi/333948); not restated by later amendments; in force 2026: "1) do 100.000,00 eura 9%; 2) od 100.000,01 eura do 1.500.000,00 eura: 9.000,00 eura +12% na iznos preko 100.000,01 eura; 3) preko 1.500.000,01 eura: 177.000,00 eura +15% na iznos preko 1.500.000,01 eura.". Reviewed. -/
theorem anchor_MeGlobal_Corporate_cit_o3 : MeGlobal.Corporate.cit.sched = TaxKernel.Schedule.ofList [(0, 900), (100000, 1200), (1500000, 1500)] := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/me_gl_363013_clan-019_20261213.md (sha256 6f5a0a3aa49308b5, offset 1081), in force: Zakon o porezu na dobit pravnih lica čl. 29 as replaced by čl. 19 of the amending law (lexifina/montenegro-law@f110fb5, sluzbenilist.me/propisi/363013): withholding 15 % of gross; in force 2026: "(4) Porez po odbitku obračunava se i plaća u trenutku isplate prihoda, po stopi od 15% na osnovicu koju čini iznos bruto prihoda.". Reviewed. -/
theorem anchor_MeGlobal_Corporate_wht_o3 : MeGlobal.Corporate.wht.rules.map (·.rateBp) = [1500, 1500, 1500] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/me_gl_363013_clan-019_20261213.md (sha256 6f5a0a3aa49308b5, offset 1081), in force: Zakon o porezu na dobit pravnih lica čl. 29 as replaced by čl. 19 of the amending law (lexifina/montenegro-law@f110fb5, sluzbenilist.me/propisi/363013): withholding 15 % of gross; in force 2026: "(4) Porez po odbitku obračunava se i plaća u trenutku isplate prihoda, po stopi od 15% na osnovicu koju čini iznos bruto prihoda.". Reviewed. -/
theorem anchor_MeGlobal_Corporate_p9wht2_o3 : MeGlobal.Corporate.p9wht2.rules.map (·.rateBp) = [1500] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/me_gl_363013_clan-019_20261213.md (sha256 6f5a0a3aa49308b5, offset 1081), in force: Zakon o porezu na dobit pravnih lica čl. 29 as replaced by čl. 19 of the amending law (lexifina/montenegro-law@f110fb5, sluzbenilist.me/propisi/363013): withholding 15 % of gross; in force 2026 (čl. 29(1)(3) programmes performed in Montenegro): "(4) Porez po odbitku obračunava se i plaća u trenutku isplate prihoda, po stopi od 15% na osnovicu koju čini iznos bruto prihoda.". Reviewed. -/
theorem anchor_MeGlobal_Corporate_programmeWithholding_o3 : (MeGlobal.Corporate.programmeWithholding true).rules.map (·.rateBp) = [1500] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/me_gl_363013_clan-019_20261213.md (sha256 6f5a0a3aa49308b5, offset 1081), in force: Zakon o porezu na dobit pravnih lica čl. 29 as replaced by čl. 19 of the amending law (lexifina/montenegro-law@f110fb5, sluzbenilist.me/propisi/363013): withholding 15 % of gross; in force 2026 (čl. 29(1)(2) rent): "(4) Porez po odbitku obračunava se i plaća u trenutku isplate prihoda, po stopi od 15% na osnovicu koju čini iznos bruto prihoda.". Reviewed. -/
theorem anchor_MeGlobal_Corporate_rentWithholding_o3 : MeGlobal.Corporate.rentWithholding.rules.map (·.rateBp) = [1500] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/me_gl_291579_clan-002_20261213.md (sha256 2814ff228257e3bb, offset 819), in force: Zakon o porezu na upotrebu putničkih motornih vozila ... čl. 4 st. 1 as replaced by Sl. list CG 86/09 čl. 2 (lexifina/montenegro-law@f110fb5, sluzbenilist.me/propisi/291579; applies from 1.1.2010 per čl. 5, law/me_gl_291579_clan-005_20261213.md): cars "1) do 1300 cm3 ... 25 €" 40, 75, 220, 500, 750, 1000, "8) preko 5000 cm3 ... 1500 €"; motorcycles 10, 30, 150, 300; age reduction max 50 %; later acts 336723, 334001 change only čl. 2 / 6; in force 2026: "U stavu 2 riječ "70%" zamjenjuje se riječju "50%".". Reviewed. -/
theorem anchor_MeGlobal_G3Vehicles7_taxes26_o3 : ((MeGlobal.G3Vehicles7.taxes26.filter (·.fixed != 0)).map (·.fixed)) = [25, 40, 75, 220, 500, 750, 1000, 1500, 10, 30, 150, 300] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/me_gl_338883_clan-005_20261213.md (sha256 a719df7844e80a79, offset 256), in force: Zakon o porezu na kafu (2015) član 5 (lexifina/montenegro-law@f110fb5, official sluzbenilist.me/propisi/338883, 1 version, no amendment): "1) neprženu kafu - 1,00 Eura; 2) prženu kafu - 0,80 Eura; 3) ljuspice i opne od kafe - 1,00 Eura; 4) ... 1,30 Eura"; (2) gotovi proizvod "2,50 Eura za jedan kilogram"; in force 2026: "4) ekstrakte, esencije i koncentrati od kafe - 1,30 Eura.". Reviewed. -/
theorem anchor_MeGlobal_K4Excise8_rules26_o3 : (MeGlobal.K4Excise8.rules26.map fun e => (e.perKgNum, e.perKgDen)) = [(1,1),(4,5),(1,1),(13,10),(5,2)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/me_gl_333502_clan-001_20261213.md (sha256 2145abf216760a02, offset 180), in force: Zakon o porezu na promet nepokretnosti čl. 11 as replaced by Sl. list CG 28/2023 čl. 1 (lexifina/montenegro-law@f110fb5, sluzbenilist.me/propisi/333502): 3 % to 150 000, 5 % above, and čl. 2 (law/me_gl_333502_clan-002_20261213.md): "3) preko 500.000,01 eura: 22.000,00 eura + 6%"; later acts 391611, 397969 do not amend čl. 11; in force 2026: "1) do 150.000,00 eura 3%; 2) preko 150.000,01 eura: 4.500,00 eura + 5% na iznos preko 150.000,01 eura;". Reviewed. -/
theorem anchor_MeGlobal_Property_p6meTransfer_o3 : MeGlobal.Property.p6meTransfer.sched = TaxKernel.Schedule.ofList [(0, 300), (150000, 500), (500000, 600)] := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/me_gl_334167_clan-018_20261213.md (sha256 b210a3f153189a0f, offset 242), in force: Zakon o doprinosima za obavezno socijalno osiguranje čl. 18 tačka 1 (lexifina/montenegro-law@f110fb5): employer 0,5 %; in force 2026: "na teret poslodavca 0,5% i na teret osiguranika 0,5%;". Reviewed. -/
theorem anchor_MeGlobal_Social_gxc0_o3 : MeGlobal.Social.gxc0.sched = TaxKernel.Schedule.flat 50 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/me_gl_320379_clan-014_20261213.md (sha256 56bdf9abd597b600, offset 69), in force: Zakon o Fondu rada čl. 14 (lexifina/montenegro-law@f110fb5, sluzbenilist.me/propisi/320379): employer 0,20 %; amending act 2025/382945 does not amend čl. 14; in force 2026: "doprinosa u visini od 0,20% na teret poslodavca". Reviewed. -/
theorem anchor_MeGlobal_Social_gxc1_o3 : MeGlobal.Social.gxc1.sched = TaxKernel.Schedule.flat 20 := rfl
