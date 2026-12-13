import TlTax.Basic

/-!
# TlTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dl20_2017_art10_gl_2017.txt (sha256 f62dadc049157fb9, offset 36), in force: Decreto-Lei n.º 20/2017 art. 10.º n.º 1-2 (lexifina/timor-leste-law@e5d4600): 10 %, 6 % employer and 4 % worker, kept after 2019 until a new value is approved (none held): "1 A taxa contributiva é fixada em 10%, cabendo respetivamente 6% e 4% à entidade empregadora e ao trabalhador, desde a entrada em vigor do regime contributivo de segurança social e o final de 2019. 2 A partir de 2020, a taxa contributiva é revista nos termos previstos na lei de criação do regime contributivo, de modo a garantir a sustentabilidade de longo prazo do regime geral, mantendo-se em apli". Reviewed. -/
theorem anchor_TlTax_social : TlTax.social.sched = TaxKernel.Schedule.flat (4 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lei8_2008_rep2019_anexos_p84-86.txt (sha256 d92a5284271fc572, offset 9887), in force: Lei 8/2008 Anexo V 1(a) as republished by Lei 5/2019 (JR I-33-B, 27 Aug 2019); no later amendment of Anexo V found; in force 2026: "US$ 0 - US$ 500 Acima de US$ 500 Taxa 0% 10% do montante do salário acima de US$ 500". Reviewed.B. -/
theorem anchor_TlTax_wageSched : TlTax.wageSched.tax TaxKernel.Rule.unitDown 1500 = (1500 - 500) * 10 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lei8_2008_rep2019_anexos_p84-86.txt (sha256 d92a5284271fc572, offset 11832), in force: Lei 8/2008 Anexo VI(a) as republished by Lei 5/2019 (rate column 0 % / 10 % printed apart in the two-column layout); in force 2026: "US$ 0 - US$ 6.000 Superior a US$ 6.000". Reviewed.B. -/
theorem anchor_TlTax_incomeSched : TlTax.incomeSched.tax TaxKernel.Rule.unitDown 16000 = (16000 - 6000) * 10 / 100 := by decide
