import AzTax.Basic

/-!
# AzTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/az_gitlaw_765-VQ_m9_20261213.md (sha256 da2f2d853277a086, offset 228), in force: Law 765-VQ on unemployment insurance art. 9.0.2 (azerbaijan-law mirror, current main): employee 0,5 %; employer 9.0.1 also 0,5 %; in force 2026: "9.0.2. sığortaolunan tərəfindən ödənilən sığorta haqqı üzrə – işçinin əməkhaqqının 0,5 faizi.". Reviewed. -/
theorem anchor_AzTax_unemp_o3 : AzTax.unemp = TaxKernel.Schedule.flat 50 := rfl
