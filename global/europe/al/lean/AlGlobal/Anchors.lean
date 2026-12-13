import AlGlobal.Capital
import AlGlobal.Consumption
import AlGlobal.Corporate
import AlGlobal.CxeConcepts
import AlGlobal.Social
import AlGlobal.Wealth
import AlGlobal.Y2026.Model

/-!
# AlGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/akciza_61-2012_v7.txt (sha256 2efc723fb001d81b, offset 150584), in force: Ligji 61/2012 për akcizat, qbz.gov.al consolidated version 7 (.txt derived + ARCHIVE_INDEX), Shtojca 1 T200 cigarettes: 7750 lekë per 1000 sticks from 1.1.2026: "duhan 7500 lekë/1000 fije më 1 janar 2025; 7750 lekë/1000 fije më 1 janar 2026.". Reviewed. -/
theorem anchor_AlGlobal_Y2026_Excise_ak26 : ((AlGlobal.Y2026.Excise.ak26.head?).map fun r => r.perUnitNum * 1000 / r.perUnitDen) = some 7750 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/al_29-2023_neni-024_gl_20261212.md (sha256 e201cf7954ea9780, offset 490), in force: Ligji nr. 29/2023 Për tatimin mbi të ardhurat (in force from 17.5.2023), lexifina/albania-law@7deb1af, the wording in force on 12.12.2026 per the record (official: qbz.gov.al): neni 24 (3) (b) (capital gains as investment income): "a) të ardhurat nga dividentët 8%; b) çdo zë tjetër i të ardhurave nga investimi 15%.". Reviewed. -/
theorem anchor_AlGlobal_Capital_tax : AlGlobal.Capital.tax 10000 = 10000 * 15 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/AL_income_29_2023.txt (sha256 73ae478714cc8e5f, offset 73216), in force: Ligji 29/2023 (DPT consolidation incl. 81/2025), CIT 15%; small business 0% to gross income 14 milion lekë until 31.12.2029: 2026 in force: "Norma e tatimit mbi të ardhurat e korporatave është 15%.". Reviewed. -/
theorem anchor_AlGlobal_Corporate_cit_o3 : AlGlobal.Corporate.cit.sched = TaxKernel.Schedule.flat 1500 ∧ AlGlobal.Corporate.cit.smallTurnover = 14000000 ∧ AlGlobal.Corporate.cit.smallSched = TaxKernel.Schedule.flat 0 := ⟨rfl, rfl, rfl⟩

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/AL_income_29_2023.txt (sha256 73ae478714cc8e5f, offset 104014), in force: Ligji 29/2023 withholding: dividends 8%, other payments under neni 58 15%; 2026 in force: "Norma e mbajtjes së tatimit në burim mbi dividendët është 8%. Norma e tatimit të mbajtur në burim mbi të ardhurat dhe pagesat sipas nenit 58 të këtij ligji është 15%.". Reviewed. -/
theorem anchor_AlGlobal_Corporate_wht_o3 : AlGlobal.Corporate.wht.rules.map (·.rateBp) = [800, 1500, 1500] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/AL_income_29_2023.txt (sha256 73ae478714cc8e5f, offset 104076), in force: Ligji 29/2023 neni 58 payments 15%; 2026 in force: "Norma e tatimit të mbajtur në burim mbi të ardhurat dhe pagesat sipas nenit 58 të këtij ligji është 15%.". Reviewed. -/
theorem anchor_AlGlobal_Corporate_p8wht2_o3 : AlGlobal.Corporate.p8wht2.rules.map (·.rateBp) = [1500] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/AL_income_29_2023.txt (sha256 73ae478714cc8e5f, offset 55518), in force: Ligji 29/2023 neni 29: holding at least 10% for at least 24 months ("prej së paku 24 muajsh" = 730 days); 2026 in force: "prej të paktën 10%". Reviewed. -/
theorem anchor_AlGlobal_CxeConcepts_params26_o3 : AlGlobal.CxeConcepts.params26.div.map (·.tiers) = some [(1000, (-1), 730, 10000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/AL_income_29_2023.txt (sha256 73ae478714cc8e5f, offset 106053), in force: Ligji 29/2023 neni 60(7)(b) movable 1 000 000 lekë; neni 60(9) 15%; 2026 in force: "deri në 5 000 000 lekë për tatimpagues për pasuritë e paluajtshme dhe deri në 1 000 000 lekë për pasuritë e luajtshme". Reviewed. -/
theorem anchor_AlGlobal_Wealth_p6trash_o3 : AlGlobal.Wealth.p6trash.classes.map (·.allowance) = [1000000] ∧ AlGlobal.Wealth.p6trash.classes.map (·.sched) = [TaxKernel.Schedule.flat 1500] := ⟨by decide, rfl⟩

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/AL_income_29_2023.txt (sha256 73ae478714cc8e5f, offset 106053), in force: Ligji 29/2023 neni 60(7)(b); 2026 in force: "deri në 5 000 000 lekë për tatimpagues për pasuritë e paluajtshme". Reviewed. -/
theorem anchor_AlGlobal_Wealth_immovableLimit_o3 : AlGlobal.Wealth.immovableLimit = 5000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/AL_income_29_2023.txt (sha256 73ae478714cc8e5f, offset 106123), in force: Ligji 29/2023 neni 60(7)(b); 2026 in force: "deri në 1 000 000 lekë për pasuritë e luajtshme". Reviewed. -/
theorem anchor_AlGlobal_Wealth_movableLimit_o3 : AlGlobal.Wealth.movableLimit = 1000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/AL_income_29_2023.txt (sha256 73ae478714cc8e5f, offset 106741), in force: Ligji 29/2023 neni 60(9); 2026 in force: "është 15%, pa zbritjen e ndonjë kostoje". Reviewed. -/
theorem anchor_AlGlobal_Wealth_ratePct_o3 : AlGlobal.Wealth.ratePct = 15 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/AL_vkm77.txt (sha256 9adeac755338ae70, offset 20998), in force: VKM 77/2015 Kreu III (held AL_vkm77.pdf), employer 15.0%; in force 2026: "24.5% të pagës bruto, sipas listëpagesës, ku pjesa e punëdhënësit të jetë 15.0% dhe pjesa e të punësuarit 9.5%". Reviewed. -/
theorem anchor_AlGlobal_Social_gxc0_o3 : AlGlobal.Social.gxc0.sched = TaxKernel.Schedule.flat 1500 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/AL_vkm77.txt (sha256 9adeac755338ae70, offset 21298), in force: VKM 77/2015 Kreu III, health employer 1.7%; in force 2026: "3.4% të pagës bruto, sipas listëpagesës, ku pjesa e punëdhënësit të jetë 1.7% dhe pjesa e të punësuarit 1.7%". Reviewed. -/
theorem anchor_AlGlobal_Social_gxc1_o3 : AlGlobal.Social.gxc1.sched = TaxKernel.Schedule.flat 170 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/AL_vkm77.txt (sha256 9adeac755338ae70, offset 21758), in force: VKM 77/2015 Kreu III pika 4(a), under 87 hours: employer 13.9%; in force 2026: "13.9% dhe pjesa e të punësuarit 9.4%". Reviewed. -/
theorem anchor_AlGlobal_Social_under87EmployerBp_o3 : AlGlobal.Social.under87EmployerBp = 1390 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/AL_vkm77.txt (sha256 9adeac755338ae70, offset 22798), in force: VKM 77/2015 pika 6 (23% of at least the minimum wage) and pika 7 (3.4% of twice the minimum wage); minimum wage 50 000 from 1.1.2026 (accepted AlTax.minWage2026): 12*(50000*23/100)=138000, 12*(2*50000*34/1000)=40800: "në masën 23% të pagës, por jo më pak se paga minimale mujore". Reviewed. -/
theorem anchor_AlGlobal_Social_selfMinimum_o3 : AlGlobal.Social.selfMinimum 2026 = (138000, 40800) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/al_92-2014_tvsh_gl_20261213.md (sha256 217786607ba94fc6, offset 39571), in force: Ligji 92/2014 për TVSH (consolidated text, fetched 13.12.2026): standard 20%, books 6% ("furnizimin e librave të çdo lloji, është 6 për qind"); the ALL 10 000 000 registration threshold (set by VKM) is NOT anchored here: "e cila aplikohet si një përqindje e vlerës së tatueshme, është 20 për qind.". Reviewed. -/
theorem anchor_AlGlobal_Consumption_vat_o3 : AlGlobal.Consumption.vat.standard = 2000 ∧ AlGlobal.Consumption.vat.reduced = 600 := by decide
