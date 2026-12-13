import CvGlobal.Corporate
import CvGlobal.Social
import CvGlobal.Y2026.Model

/-!
# CvGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cv_inps_obrigacoes_taxas_20261128.txt (sha256 517651184b592fdc, offset 950), in force: 2026: INPS Obrigações page (tax-authority page of the social security institute), fetched 28 Nov 2026. Conditions: self-employed insured: modelled (selfEmployment > 0); REMPE excluded: input flag (cvRempe); declared monthly base: input (cvInpsMonthlyBase); 17 000 CVE minimum declared base: from the INPS February 2026 table (image, not anchored here).: "Trabalhador por Conta de Própria – Contribuição mensal, fixada em 19,5%. Re". Reviewed.C. -/
-- provenance: statute (INPS Obrigações: "Trabalhador por Conta de Própria – Contribuição mensal, fixada em 19,5%" -> 1950 bp)
theorem anchor_CvGlobal_Y2026_seInps26_o5c : CvGlobal.Y2026.seInpsRateBp = 1950 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cv_inps_abono_familia_20261213.txt (sha256 cee9582ca7c9093c, offset 5764), in force: 2026: INPS page Abono de família / Subsídio de regresso às aulas, fetched 13 Dec 2026 (https://inps.cv/abono-de-familia/); legal basis named there DL 51/2024 (not held). Conditions: insured worker or pensioner with dependent descendants: modelled; age bands 4-5, 6-10, 11-15: modelled; 16-18 band (4.000$00) requires active abono in July and compulsory secondary schooling with a school declaration: not modelled (pays 0, narrower than the text).: "De 4 a 5 anos – 2.500$00 (dois mil e quinhentos escudos); De 6 a 10 anos – 3.000$00 (três mil escudos); De 11 a 15 anos – 3.500$00 (três mil e quinhentos escudos); De 16 a 18 anos – 4.000$00 (quatro mil escudos). Quando é pago? O pagamento será realizado entre". Reviewed.C. -/
-- provenance: statute (INPS: "De 4 a 5 anos – 2.500$00 ...; De 6 a 10 anos – 3.000$00 ...; De 11 a 15 anos – 3.500$00")
theorem anchor_CvGlobal_Y2026_regressoAulasForAge_o5c : [CvGlobal.Y2026.regressoAulasForAge 4, CvGlobal.Y2026.regressoAulasForAge 5, CvGlobal.Y2026.regressoAulasForAge 6, CvGlobal.Y2026.regressoAulasForAge 10, CvGlobal.Y2026.regressoAulasForAge 11, CvGlobal.Y2026.regressoAulasForAge 15, CvGlobal.Y2026.regressoAulasForAge 3] = [2500, 2500, 3000, 3000, 3500, 3500, 0] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cv_lei115-IX-2021_cirps_republ.txt (sha256 b3ddfe6fae5ccf2a, offset 138580), in force: 2026: CIRPS arts 50.º and 48.º 1 (Lei 115/IX/2021 republication), applied to non-residents through the CIRPC; not amended by Lei 69/X/2025. Conditions: category D at 20 %: modelled (interest, royalties); art. 14.º f) (interest on securities) and j) at 10 %: j) dividends modelled, f) not modelled (loan interest at 20 %); category B 15 % (art. 48.º 1): modelled (services); treaty reductions: not modelled.: "estão sujeitos a taxa de retenção na fonte de 20% (vinte porcentos), excepto os das alíneas f), e j) do artigo 14º cuja taxa é de 10% (dez porcentos), todos com carácter liberatório, sem opção de englobamento, nos termos e condições do artigo 73º. Artigo 51º T". Reviewed.C. -/
-- provenance: statute (CIRPS art. 50.º: "taxa de retenção na fonte de 20% (vinte porcentos), excepto os das alíneas f), e j) do artigo 14º cuja taxa é de 10%"; art. 48.º 1: "taxa de retenção na fonte de 15%")
theorem anchor_CvGlobal_whtR_o5c : CvGlobal.whtR.rules.map (·.rateBp) = [1000, 2000, 2000, 1500] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/cv_inps_obrigacoes_taxas_20261128.txt (sha256 517651184b592fdc, offset 735), in force: INPS Cabo Verde, Obrigações (inps.cv, fetched 28.11.2026; copied by A25 from exchange/law/CV + ARCHIVE_INDEX): trabalhador por conta de outrem 24,5 % = 16 % entidade empregadora + 8,5 % trabalhador (the rates of Portaria Conjunta n.º 28/2024 cited by the model) (fixture payroll 1 000 000): "Trabalhador por Conta de Outrem – Contribuição mensal, fixada em 24,5% é assim distribuída: 16% é parcela a cargo das entidades empregadoras". Reviewed. -/
theorem anchor_CvGlobal_inps_a25 : ((CvGlobal.inps.run [] CvGlobal.inpsT []).map (·.due)) = [1000000 * 16 / 100] := by decide
