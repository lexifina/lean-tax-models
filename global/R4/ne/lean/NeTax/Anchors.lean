import NeTax.Basic
import NeTax.Params

/-!
# NeTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ne_cnss_pension_branch_20250528.txt (sha256 c0e42810b23859c6, offset 2834), in force: CNSS Niger, branche des pensions (cnss.ne official page, modified 2025-05-28; rates set by décret, page in force at 2026): employee pension contribution 5,25 %: "Travailleur salarié : 5,25% du salaire mensuel fixé à 30.047 Fcfa minimum et 500.000 Fcfa maximum.". Reviewed. -/
theorem anchor_NeTax_cnssTravBp : NeTax.cnssTravBp = 525 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ne_cnss_pension_branch_20250528.txt (sha256 c0e42810b23859c6, offset 2834), in force: CNSS Niger, branche des pensions (cnss.ne official page, modified 2025-05-28; rates set by décret, page in force at 2026): salary taken at most 500 000 F a month (6 000 000 a year): "Travailleur salarié : 5,25% du salaire mensuel fixé à 30.047 Fcfa minimum et 500.000 Fcfa maximum.". Reviewed. -/
theorem anchor_NeTax_cnssPlafondMonth : NeTax.cnssPlafondMonth = 500000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ne_ord2025-44_lf2026_finances-gouv_20261128.txt (sha256 19edfbd5a865d5b2, offset 13325), in force: Ordonnance n° 2025-44 du 31 décembre 2025 portant loi de finances pour 2026 (finances.gouv.ne PDF, fetched 28.11.2026; copied by A25 from exchange/law/NE + ARCHIVE_INDEX), art. 11 «A compter du 1er janvier 2026»: CGI art. 150 (nouveau), ITS monthly bands 1 % to 25 000, 2 % to 50 000, 6 % to 100 000, 13 % to 150 000, 25 % to 300 000, 30 % to 400 000, 32 % to 700 000, 34 % to 1 000 000, 35 % above (the model cites the old numbering, art. 66): "Art. 150 (nouveau) : L’impôt sur les traitements et salaires est un impôt progressif calculé par tranches mensuelles comme suit : De 0 A 25 000 1% De 25 001 A 50 000 2% De 50 001 A 100 000 6% De 100 001 A 150 000 13% De 150 001 A 300 000 25% De 300 001 A 400 000 30% De 400 001 A 700 000 32% De 700 001 A 1 000 000 34% De 1 000 000 35% Au-delà". Reviewed. -/
theorem anchor_NeTax_monthly_a25 : NeTax.monthly = TaxKernel.Schedule.ofList [(0, 1 * 100), (25000, 2 * 100), (50000, 6 * 100), (100000, 13 * 100), (150000, 25 * 100), (300000, 30 * 100), (400000, 32 * 100), (700000, 34 * 100), (1000000, 35 * 100)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ne_dgi_cgi2025_lf2025.txt (sha256 86eff99b2c5d883b, offset 112437), in force: CGI 2025 (DGI Niger, consolidated with LF 2025, law/ne_dgi_cgi2025_lf2025.pdf) art. 60 1) « limités à 6 % » (600 bp); LF 2026 (ord. 2025-44, law/ne_ord2025-44_lf2026_finances-gouv_20261128.txt) art. 11 does not amend this article, so in force 2026.: "limités à 6 % du montant de la rémunération principale brute". Reviewed.b. -/
-- provenance: statute (CGI 2025 art. 60 1): 6 % = 600 bp)
theorem anchor_NeTax_pensionDedCap_o6b : NeTax.pensionDedCap = 600 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ne_dgi_cgi2025_lf2025.txt (sha256 86eff99b2c5d883b, offset 113079), in force: CGI 2025 (DGI Niger, consolidated with LF 2025, law/ne_dgi_cgi2025_lf2025.pdf) art. 60 4) « abattement de 13% » (1300 bp); LF 2026 (ord. 2025-44, law/ne_ord2025-44_lf2026_finances-gouv_20261128.txt) art. 11 does not amend this article, so in force 2026.: "d’un abattement de 13%, pour frais professionnels, sur le salaire imposable". Reviewed.b. -/
-- provenance: statute (CGI 2025 art. 60 4): 13 % = 1300 bp)
theorem anchor_NeTax_proAbat_o6b : NeTax.proAbat = 1300 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ne_dgi_cgi2025_lf2025.txt (sha256 86eff99b2c5d883b, offset 114640), in force: CGI 2025 (DGI Niger, consolidated with LF 2025, law/ne_dgi_cgi2025_lf2025.pdf) art. 65 table: 0 charge 0 %, 1 charge 5 %, 2 10 %, 3 12 %, 4 13 %, 5 14 %, 6 15 %, 7 30 %; LF 2026 (ord. 2025-44, law/ne_ord2025-44_lf2026_finances-gouv_20261128.txt) art. 11 does not amend this article, so in force 2026. Conditions: at most 7 charges: modelled (min n 7).: "2 charges 10% 3 charges 12% 4 charges 13% 5 charges 14% 6 charges 15% 7 charges 30%". Reviewed.b. -/
theorem anchor_NeTax_familyAbat_o6b_doc : True := trivial
-- provenance: statute (CGI 2025 art. 65 table; 8 charges capped at 7)
#guard ([0,1,2,3,4,5,6,7,8].map NeTax.familyAbat) == [0,500,1000,1200,1300,1400,1500,3000,3000]

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ne_dgi_cgi2025_lf2025.txt (sha256 86eff99b2c5d883b, offset 114533), in force: CGI 2025 (DGI Niger, consolidated with LF 2025, law/ne_dgi_cgi2025_lf2025.pdf) art. 64 1) « âgés de 21 ans au plus »; LF 2026 (ord. 2025-44, law/ne_ord2025-44_lf2026_finances-gouv_20261128.txt) art. 11 does not amend this article, so in force 2026. Conditions: students up to 25 and disabled children of any age: not modelled.: "mineurs célibataires âgés de 21 ans au plus". Reviewed.b. -/
-- provenance: statute (CGI 2025 art. 64 1): 21 years)
theorem anchor_NeTax_childMaxAge_o6b : NeTax.childMaxAge = 21 := rfl
