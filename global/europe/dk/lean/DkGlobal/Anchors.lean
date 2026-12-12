import DkGlobal.Consumption
import DkGlobal.Corporate
import DkGlobal.Property
import DkGlobal.Y2026.Wealth

/-!
# DkGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/sel_lbk2025_279.txt (sha256 48cdccf2371f639f, offset 188570), in force: Selskabsskatteloven, LBK nr. 279 af 13/03/2025 (retsinformation.dk), § 17, stk. 1: 22 pct.: "§ 17. Indkomstskatten for de i § 1, stk. 1, nr. 1-2 i og 3 a-5 b, og § 3, stk. 7, nævnte selskaber og foreninger m.v. (selskabsskatten) beregnes af den skattepligtige indkomst og udgør 22 pct.". Reviewed. -/
theorem anchor_DkGlobal_Corporate_cit : DkGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat (22 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/momsl_lbk2024_209.txt (sha256 9a382b3f4bb856b6, offset 80862), in force: Momsloven, LBK nr. 209 af 26/02/2024 (retsinformation.dk), § 33: 25 pct.: "§ 33. Afgiften udgør 25 pct. af afgiftsgrundlaget.". Reviewed. -/
theorem anchor_DkGlobal_Consumption_vat : DkGlobal.Consumption.vat.standard = 25 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tinglysningsafgift_lbk2025_307.txt (sha256 d9fa10f614fa43b7, offset 8165), in force: Tinglysningsafgiftsloven, LBK nr. 307 af 13/03/2025, § 4, stk. 1: 1.850 kr. og 0,6 pct. af ejerskiftesummen; points 1 000 000 and 2 500 000: "For tinglysning af ejerskifte af fast ejendom eller andele heraf udgør afgiften 1.850 kr. og 0,6 pct. af ejerskiftesummen.". Reviewed. -/
theorem anchor_DkGlobal_Property_p7tgl : DkGlobal.Property.p7tgl { kind := .home, price := 1000000 } = 1850 + 6 * 1000000 / 1000 ∧ DkGlobal.Property.p7tgl { kind := .land, price := 2500000 } = 1850 + 6 * 2500000 / 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/skat_gaver_2026_20261211.txt (sha256 5f7fd08d4c4cf640, offset 647), in force: Skattestyrelsen (skat.dk) Gaver: så meget må du give i 2026: tax-free gifts to the closest family up to 80.600 kr. in 2026, gaveafgift 15 % (boafgiftsloven §§ 22-23, amount regulated under PSL § 20): "Du kan frit give gaver op til 80.600 kr. i 2026 (76.900 kr. i 2025) til et familiemedlem i din nærmeste familie, dog ikke svigerbørn.". Reviewed. -/
theorem anchor_DkGlobal_Y2026_Wealth_gift26 : DkGlobal.Y2026.Wealth.gift26.classes.map (fun c => (c.allowance, c.sched)) = [(80600, TaxKernel.Schedule.flat (15 * 100))] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/borger_arveregler_2026_20261211.txt (sha256 e992b2c6bbf8171d, offset 3196), in force: borger.dk (official public portal) Arveregler og afgifter: boafgift 15 % above 392.300 kr. in 2026 (boafgiftsloven § 1, regulated bundfradrag); others pay a further 25 % after deducting the 15 % (15 + 25 % x 85 % = 36.25 %): "Boet skal betale 15 procent boafgift af den del af arven, der er større end 392.300 kr. i 2026 (346.000 kr. i 2025), som den nærmeste familie arver (afdødes børn, børnebørn, oldebørn, tipoldebørn, forældre, fraskilte ægtefælle og samlevende i mere end to år). ​ Boet skal af arv til alle andre yderligere betale 25 procent i afgift. 15-procentsafgiften fratrækkes". Reviewed. -/
theorem anchor_DkGlobal_Y2026_Wealth_bo26 : DkGlobal.Y2026.Wealth.bo26.classes.map (fun c => (c.allowance, c.sched)) = [(392300, TaxKernel.Schedule.flat (15 * 100)), (392300, TaxKernel.Schedule.flat (15 * 100 + 25 * (10000 - 15 * 100) / 100))] := by decide
