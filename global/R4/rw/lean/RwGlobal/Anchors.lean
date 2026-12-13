import RwGlobal.Corporate
import RwGlobal.Professional
import RwGlobal.RoadCarrier
import RwGlobal.Turnover
import RwGlobal.Y2026.Model

/-!
# RwGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rw_law048_2023.txt (sha256 0168a295aa69c765, offset 55887), in force: Law n° 048/2023 of 05/09/2023 determining the sources of revenue of decentralised entities (OG Special 14/09/2023; official RRA PDF), in force 2026. Art. 16(1)(a) land: zero to FRW 80 per m2 (District Council rate: input landTaxPerM2, capped at 80: modelled); art. 16(1)(b) 0.5 % of market value of residential building and plot (modelled); 0.25 %/0.1 % storey rates, commercial rates, exemptions: not modelled (note).: "zero to FRW 80 per square meter". Reviewed.B. -/
-- provenance: statute (Law n° 048/2023 art. 16(1)(a) « zero to FRW 80 per square meter », (b) « 0.5% of the market value »)
theorem anchor_RwGlobal_Y2026_ipt26_o5b : RwGlobal.Y2026.iptLandCapPerM2 = 80 ∧ RwGlobal.Y2026.iptResidentialBp = 50 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rw_051-2023_art-002_gl_20261212.md (sha256 3379d7dee9b3a26c, offset 0), in force: Law n° 027/2022 art. 48 (1) as amended by Law n° 051/2023 art. 2, lexifina/rwanda-law@96da4c9 (Official Gazette texts as published; the repository holds Law n° 051/2023 as the only amendment of Law n° 027/2022 and none after it): "Article 2: Corporate income tax rate Article 48 of Law n° 027/2022 of 20/10/2022 establishing taxes on income is amended as follows: " (1) Taxable Business profit is rounded down to the nearest 1000 Rwandan Francs and taxable at a rate of 28%.". Reviewed. -/
theorem anchor_RwGlobal_citR : RwGlobal.citR.sched = TaxKernel.Schedule.flat (28 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rw_law027_2022.txt (sha256 d5eb3c2c275ba772, offset 218744), in force: Law n° 027/2022 of 20/10/2022 establishing taxes on income (OG Special 28/10/2022, official amategeko.gov.rw PDF), in force 2026 (Law 051/2023 amends art. 48 only). Art. 49(3) and annex: goods vehicles 60,000 per tonne up to 6.5 t, 78,000 per tonne from 7 t to 30 t; persons 12,000 per place; taxi 88,200, motorcycle 72,000, moped 36,000, hearse/ambulance 100,000, jeep/loader/break-down 307,200, bulldozer 780,000. Conditions: listed classes/loads only: modelled (others unresolved). Private def: anchored in RoadCarrier.lean.: "Vehicle with loading capacity of 1 tons 60,000". Reviewed.B. -/
example := @RwGlobal.RoadCarrier.anchor_RwGlobal_RoadCarrier_amount

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rw_law027_2022.txt (sha256 d5eb3c2c275ba772, offset 79294), in force: Law n° 027/2022 of 20/10/2022 establishing taxes on income (OG Special 28/10/2022, official amategeko.gov.rw PDF), in force 2026 (Law 051/2023 amends art. 48 only). Art. 14 micro-enterprise table: annual flat tax 60,000 / 120,000 / 210,000 / 300,000 for turnover 2,000,000-4,000,000 / -7,000,000 / -10,000,000 / -12,000,000. Conditions: turnover band: modelled; liberal professions excluded: modelled via scope. Private def: anchored in Turnover.lean.: "From 2,000,000 to 60,000 ". Reviewed.B. -/
example := @RwGlobal.Turnover.anchor_RwGlobal_Turnover_flat

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/rw_027-2022_art-014_gl_20261212.md (sha256 2a644de71f244c6a, offset 373), in force: Law n° 027/2022 of 20/10/2022 establishing taxes on income, art. 14 Table 2 (Official Gazette text via Global law rwanda-law, A18 copy); private def: anchor theorem inside Professional.lean after the definition: "Table 2: From the second year after the commencement of this law Annual Taxable Profit in Tax Rate Rwandan francs (FRW) From To 0 720,000 0% 720,001 1,200,000 10% 1,200,001 2,400,000 20% 2,400,001 More 30%". Reviewed. -/
example := @RwGlobal.Professional.anchor_RwGlobal_Professional_due
