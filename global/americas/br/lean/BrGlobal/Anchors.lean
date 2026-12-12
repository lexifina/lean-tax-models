import BrGlobal.Capital
import BrGlobal.Cover
import BrGlobal.Social
import BrGlobal.Y2026.PitLine

/-!
# BrGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l9250_planalto_20261211.txt (sha256 a7327c4e57b22db0, offset 50346), in force: Lei 9.250/1995 art. 11-A (incluído pela Lei 15.270/2025), Planalto compilation, from exercício 2027 / ano-calendário 2026; § 2: no reduction above R$ 88.200,00: "até R$ 60.000,00 até R$ 2.694,15 (de modo que o imposto devido seja zero) de R$ 60.000,01 até R$ 88.200,00 R$ 8.429,73 - (0,095575 x rendimentos tributáveis sujeitos ao ajuste anual)". Reviewed. -/
theorem anchor_BrGlobal_Y2026_reduction26 : BrGlobal.Y2026.reduction26 6000000 = 269415 ∧ BrGlobal.Y2026.reduction26 7000000 = 842973 - 669025 ∧ BrGlobal.Y2026.reduction26 8820001 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l9250_planalto_20261211.txt (sha256 a7327c4e57b22db0, offset 49269), in force: Lei 9.250/1995 art. 10 X (redação da Lei 15.270/2025), Planalto compilation: "X - R$ 17.640,00 (dezessete mil, seiscentos e quarenta reais) a partir do ano-calendário de 2026". Reviewed. -/
theorem anchor_BrGlobal_Y2026_simplifiedCap26 : BrGlobal.Y2026.simplifiedCap26 = 1764000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l8981.txt (sha256 9794bbf3da44285b, offset 14053), in force: Lei 8.981/1995 art. 21 I-IV, redação da Lei 13.259/2016 (Planalto compiled text): 15 / 17,5 / 20 / 22,5 % at R$ 5 / 10 / 30 million: "I - 15% (quinze por cento) sobre a parcela dos ganhos que não ultrapassar R$ 5.000.000,00 (cinco milhões de reais); (Redação dada pela Lei nº 13.259, de 2016) Produção de efeito II - 20% (vinte por cento) sobre a parcela dos ganhos que exceder R$ 1.000.000,00 (um milhão de reais) e não ultrapassar R$ 5.000.000,00 (cinco milhões de reais); (Incluído pela Medida Provisória nº 692, de 2015) (Produção". Reviewed. -/
theorem anchor_BrGlobal_Capital_gcSched : BrGlobal.Capital.gcSched = TaxKernel.Schedule.ofList [(0, 1500), (5000000, 1750), (10000000, 2000), (30000000, 2250)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l9424.txt (sha256 e8dbe92531017395, offset 24319), in force: Lei 9.424/1996 art. 15 (Planalto compiled text): 2,5 %: "Art 15. O Salário-Educação, previsto no art. 212, § 5º, da Constituição Federal e devido pelas empresas, na forma em que vier a ser disposto em regulamento, é calculado com base na alíquota de 2,5% (dois e meio por cento)". Reviewed. -/
theorem anchor_BrGlobal_Social_salEdu : BrGlobal.Social.salEdu.sched = TaxKernel.Schedule.flat 250 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l8212cons.txt (sha256 31c6b534c587394e, offset 55284), in force: Lei 8.212/1991 art. 22 II a)-c), redação da Lei 9.732/1998 (Planalto compiled text): 1 / 2 / 3 %: "a) 1% (um por cento) para as empresas em cuja atividade preponderante o risco de acidentes do trabalho seja considerado leve; b) 2% (dois por cento) para as empresas em cuja atividade preponderante esse risco seja considerado médio; c) 3% (três por cento) para as empresas em cuja atividade preponderante esse risco seja considerado grave.". Reviewed. -/
theorem anchor_BrGlobal_Social_ratForRisk : (BrGlobal.Social.ratForRisk "1").map (·.sched) = some (TaxKernel.Schedule.flat 100) ∧ (BrGlobal.Social.ratForRisk "2").map (·.sched) = some (TaxKernel.Schedule.flat 200) ∧ (BrGlobal.Social.ratForRisk "3").map (·.sched) = some (TaxKernel.Schedule.flat 300) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/l9250_planalto_20261211.txt (sha256 a7327c4e57b22db0, offset 65782), in force: Lei 9.250/1995 art. 16-A § 2º I-II as added by Lei 15.270/2025 (from calendar year 2026; Planalto compiled text fetched 2026-12-11): 10 % from R$ 1 200 000, linear (REND/60 000) - 10 % above R$ 600 000; points 600 000 / 900 000 / 1 200 000 / 2 000 000: "§ 2º A alíquota da tributação mínima do Imposto sobre a Renda das Pessoas Físicas será fixada com base nos rendimentos apurados nos termos do § 1º deste artigo, observado o seguinte: (Incluído pela Lei nº 15.270, de 2025) Produção de efeitos I - para rendimentos iguais ou superiores a R$ 1.200.000,00 (um milhão e duzentos mil reais), a alíquota será de 10% (dez por cento); e (Incluído pela Lei nº ". Reviewed. -/
theorem anchor_BrGlobal_Cover_irpfmSchedule : BrGlobal.Cover.irpfmSchedule 600000 = 0 ∧ BrGlobal.Cover.irpfmSchedule 900000 = 900000 * 5 / 100 ∧ BrGlobal.Cover.irpfmSchedule 1200000 = 1200000 * 10 / 100 ∧ BrGlobal.Cover.irpfmSchedule 2000000 = 2000000 * 10 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lcp224_planalto_20261211.txt (sha256 3268e8dab45a49af, offset 24094), in force: LC 224/2025 art. 8 (new § 2 of Lei 9.249/1995 art. 9: JCP withheld at 17,5 %), in force for 2026 under its art. 14; Planalto text (Latin-1 decoded with replacement characters): "9.249, de 26 de dezembro de 1995, passa a vigorar com a seguinte reda��o: �Art. 9� ...................................................................................................................................... ............................................................................................................................................................. � 2� Os juros ficar�o su". Reviewed. -/
theorem anchor_BrGlobal_Cover_jcpBp : BrGlobal.Cover.jcpBp 2026 = 1750 := by decide
