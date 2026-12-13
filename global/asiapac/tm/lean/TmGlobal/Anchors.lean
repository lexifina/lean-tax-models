import TmGlobal.Consumption
import TmGlobal.Corporate
import TmGlobal.Other

/-!
# TmGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tm_tk_art103_mirror.md (sha256 f8c7abf6ed774ab0, offset 199), in force: Bitewi kanun 'Salgytlar hakynda' (Unified Tax Law), Mejlis consolidation https://mejlis.gov.tm/single-code/10?lang=tm with amendments to 2025-09-30 (mirror lexifina/turkmenistan-law, saved law/tm_tk_art103_mirror.md); in force 2026, same figure for the 2025 and 2026 keys, art. 103: "beýleki salgyt salynýan amallar babatynda 15 göterim derejesinde bellenýär". Reviewed. -/
-- provenance: statute (art. 103: 'beýleki salgyt salynýan amallar babatynda 15 göterim' -> standard 1500 bp)
theorem anchor_TmGlobal_Consumption_vat_o5 : TmGlobal.Consumption.vat.standard = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tm_tk_art119_mirror.md (sha256 919d9a4778fda199, offset 491), in force: Bitewi kanun 'Salgytlar hakynda' (Unified Tax Law), Mejlis consolidation https://mejlis.gov.tm/single-code/10?lang=tm with amendments to 2025-09-30 (mirror lexifina/turkmenistan-law, saved law/tm_tk_art119_mirror.md); in force 2026, same figure for the 2025 and 2026 keys, art. 119: "20 göterim we şoňa çenli 20-den 30 göterime çenli we 30 göterim 30 göterimden ýokary Bahasynyň 44,85%-i Bahasynyň 70,15%-i Bahasynyň 88,55%-i Benzin Bahasynyň 40%-i Dizel ýangyjy Bahasynyň 40%-i". Reviewed. -/
-- provenance: statute (art. 119 domestic goods: 'Piwo Bahasynyň 34,5%-i' -> 3450; alcohol up to 20 % 'Bahasynyň 44,85%-i' -> 4485 (abv 2000 bp), 20-30 % incl. 30 '70,15%' -> 7015 (abv 3000), above 30 % '88,55%' -> 8855 (abv 3001); 'Benzin ... 40%', 'Dizel ýangyjy ... 40%' -> 4000)
theorem anchor_TmGlobal_Consumption_exciseBp_o5 : TmGlobal.Consumption.exciseBp { good := .beer, amount := 100 } = 3450 ∧ TmGlobal.Consumption.exciseBp { good := .spirits, amount := 100, abvBp := 2000 } = 4485 ∧ TmGlobal.Consumption.exciseBp { good := .wine, amount := 100, abvBp := 3000 } = 7015 ∧ TmGlobal.Consumption.exciseBp { good := .spirits, amount := 100, abvBp := 3001 } = 8855 ∧ TmGlobal.Consumption.exciseBp { good := .petrol, amount := 100 } = 4000 ∧ TmGlobal.Consumption.exciseBp { good := .diesel, amount := 100 } = 4000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tm_tk_art172_mirror.md (sha256 b1ac07cb8f477920, offset 1133), in force: Bitewi kanun 'Salgytlar hakynda' (Unified Tax Law), Mejlis consolidation https://mejlis.gov.tm/single-code/10?lang=tm with amendments to 2025-09-30 (mirror lexifina/turkmenistan-law, saved law/tm_tk_art172_mirror.md); in force 2026, same figure for the 2025 and 2026 keys, art. 172: "20 göterim - beýleki ýuridik şahslar üçin". Reviewed. -/
-- provenance: statute (art. 172(1): '8 göterim – ýuridik şahslar -Türkmenistanyň dahyllylary (olaryň esaslandyryş maýasyndaky 50 göterimden geçýän paýy döwlete degişli bolan ýuridik şahslardan ... başga)' -> resident 800 bp; '20 göterim - beýleki ýuridik şahslar üçin' -> state-majority and non-resident 2000 bp)
theorem anchor_TmGlobal_Corporate_rateOf_o5 : TmGlobal.Corporate.rateOf { flags := [] } = 800 ∧ TmGlobal.Corporate.rateOf { flags := ["stateMajority"] } = 2000 ∧ TmGlobal.Corporate.rateOf { flags := ["nonResident"] } = 2000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tm_tk_art180_mirror.md (sha256 ddabe47f9cd9c5fd, offset 14119), in force: Bitewi kanun 'Salgytlar hakynda' (Unified Tax Law), Mejlis consolidation https://mejlis.gov.tm/single-code/10?lang=tm with amendments to 2025-09-30 (mirror lexifina/turkmenistan-law, saved law/tm_tk_art180_mirror.md); in force 2026, same figure for the 2025 and 2026 keys, art. 180: "girdeji salgydyny hasaplamak salgyt ýumuşçylary tarapyndan 15 göterim möçber boýunça geçirilýär". Reviewed. -/
-- provenance: statute (art. 180(3): 'salgyt ýumuşçylary tarapyndan 15 göterim möçber boýunça geçirilýär' -> 1500 bp on each source rule)
theorem anchor_TmGlobal_Corporate_wht_o5 : TmGlobal.Corporate.wht.rules.map (·.rateBp) = [1500, 1500, 1500, 1500] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tm_tk_art208_mirror.md (sha256 ff23a67e66464b46, offset 958), in force: Bitewi kanun 'Salgytlar hakynda' (Unified Tax Law), Mejlis consolidation https://mejlis.gov.tm/single-code/10?lang=tm with amendments to 2025-09-30 (mirror lexifina/turkmenistan-law, saved law/tm_tk_art208_mirror.md); in force 2026, same figure for the 2025 and 2026 keys, art. 208: "beýleki ýuridik şahslar üçin - şu Bitewi kanunyň II böleginiň 5-nji babyna laýyklykda peýdadan alynýan salgydy hasaplamak üçin kabul edilen peýdanyň şu Bitewi kanunyň 170-nji maddasynda bellenilen ýeňillikleri hasaba almazdan pul möçberiniň 1,5 göterimi". Reviewed. -/
-- provenance: statute (art. 208: 'beýleki ýuridik şahslar üçin - ... peýdanyň ... pul möçberiniň 1,5 göterimi' -> 1.5 % = 15 per mille)
theorem anchor_TmGlobal_Other_feeCompanyPermille_o5 : TmGlobal.Other.feeCompanyPermille = 15 := by decide
