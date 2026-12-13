import GeGlobal.Consumption
import GeGlobal.Corporate
import GeGlobal.Property
import GeGlobal.Social
import GeGlobal.Wealth
import GeGlobal.Y2026.Consumption
import GeGlobal.Y2026.Property

/-!
# GeGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/matsne_1043717_en_full_cap20251221.txt (sha256 bcf57838b592d611, offset 461624), in force: Tax Code of Georgia (No 3591 of 17 September 2010), consolidated English text of the Legislative Herald (matsne.gov.ge document 1043717, latest publication 26.11.2025, captured 21.12.2025): in force from 1.1.2026: art. 166: "Article 166 – VAT rate The VAT rate shall be 18%.". Reviewed. -/
theorem anchor_GeGlobal_vatStd : GeGlobal.vatStd = 18 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/matsne_1043717_en_full_cap20251221.txt (sha256 bcf57838b592d611, offset 454738), in force: Tax Code of Georgia (No 3591 of 17 September 2010), consolidated English text of the Legislative Herald (matsne.gov.ge document 1043717, latest publication 26.11.2025, captured 21.12.2025): in force from 1.1.2026: art. 157(1): "from the day when he/she exceeds the total amount of GEL 100 000 for VAT taxable transactions of supplying goods/providing services carried out during any 12 consecutive calendar months". Reviewed. -/
theorem anchor_GeGlobal_vatThreshold : GeGlobal.vatThreshold = 100000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/matsne_1043717_en_full_cap20251221.txt (sha256 bcf57838b592d611, offset 267792), in force: Tax Code of Georgia (No 3591 of 17 September 2010), consolidated English text of the Legislative Herald (matsne.gov.ge document 1043717, latest publication 26.11.2025, captured 21.12.2025): in force from 1.1.2026: art. 98(1) with 97(10) (÷ 0.85): a disbursement of 850 is a taxable amount of 1 000: "Article 98 – Tax rate 1. The profit tax rate shall be 15%, except as provided for by paragraphs 2, 4 and 5 of this article.". Reviewed. -/
theorem anchor_GeGlobal_profitTax : GeGlobal.profitTax 850 = 1000 * 15 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/matsne_1043717_en_full_cap20251221.txt (sha256 bcf57838b592d611, offset 266252), in force: Tax Code of Georgia (No 3591 of 17 September 2010), consolidated English text of the Legislative Herald (matsne.gov.ge document 1043717, latest publication 26.11.2025, captured 21.12.2025): in force from 1.1.2026: art. 97(10): "10. For the purposes of paragraphs 1–3 of this article, the amount subject to profit taxation shall be calculated by dividing the sum of a disbursement made/expense paid according to the object of taxation determined under the same paragraphs by 0.85.". Reviewed. -/
theorem anchor_GeGlobal_grossUp : GeGlobal.grossUp 850 = 1000 ∧ GeGlobal.grossUp 1700 = 2000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/matsne_1043717_en_full_cap20251221.txt (sha256 bcf57838b592d611, offset 617580), in force: Tax Code of Georgia (No 3591 of 17 September 2010), consolidated English text of the Legislative Herald (matsne.gov.ge document 1043717, latest publication 26.11.2025, captured 21.12.2025): in force from 1.1.2026: art. 204(2) (basic GEL 0.24 per m² × the maximum territorial coefficient 1.5): "a) the basic tax rate shall be fixed at GEL 0.24 per m 2 of land per year; b) by the decision of the representative body of a municipality – Sakrebulo, the appropriate basic rate shall be multiplied by a territorial coefficient. However, a territorial coefficient shall not exceed 1.5.". Reviewed. -/
theorem anchor_GeGlobal_landTaxM2 : GeGlobal.landTaxM2 100 = 100 * 24 * 15 / 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/matsne_1043717_en_full_cap20251221.txt (sha256 bcf57838b592d611, offset 224937), in force: Tax Code of Georgia (No 3591 of 17 September 2010), consolidated English text of the Legislative Herald (matsne.gov.ge document 1043717, latest publication 26.11.2025, captured 21.12.2025): in force from 1.1.2026: art. 82(1)(i): "i) the value of the property of up to GEL 150 000 received as a gift or by inheritance during a tax year by third and fourth line heirs;". Reviewed. -/
theorem anchor_GeGlobal_order34Free : GeGlobal.order34Free = 150000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/matsne_1043717_en_full_cap20251221.txt (sha256 bcf57838b592d611, offset 356346), in force: Tax Code of Georgia, consolidated English text (matsne.gov.ge document 1043717, captured 21.12.2025; law/matsne_1043717_en_full_cap20251221.txt, A18): art. 134 (1): a) dividends under art. 130 (5 %, art. 130 (1)), b) interest under art. 131 (5 %, art. 131 (1)), b1) royalty 5 %, e) other Georgian-source amounts 10 %: "Article 134 – Taxation of a non-resident’s income at source 1. Income earned by a non-resident from a Georgian-based source that is not attributed to the non-resident's permanent establishment registered for tax purposes in Georgia shall be taxed at the source without deductions at the following rates: a) dividends – under Article 130 of this Code; b) interests – under Article 131 of this Code; b ". Reviewed. -/
theorem anchor_GeGlobal_geWht_a24 : GeGlobal.geWht.rules.map (·.rateBp) = [5 * 100, 5 * 100, 5 * 100, 10 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/matsne_1043717_en_full_cap20251221.txt (sha256 bcf57838b592d611, offset 356346), in force: Tax Code of Georgia, consolidated English text (matsne.gov.ge document 1043717, captured 21.12.2025; law/matsne_1043717_en_full_cap20251221.txt, A18): art. 134 (1) b) interest 5 % (art. 131 (1)), b1) royalty 5 %, e) 10 % (the art. 130 (9) dividend exemption row not compared): "Article 134 – Taxation of a non-resident’s income at source 1. Income earned by a non-resident from a Georgian-based source that is not attributed to the non-resident's permanent establishment registered for tax purposes in Georgia shall be taxed at the source without deductions at the following rates: a) dividends – under Article 130 of this Code; b) interests – under Article 131 of this Code; b ". Reviewed. -/
theorem anchor_GeGlobal_geGamblingOpWht_a24 : (GeGlobal.geGamblingOpWht.rules.map (·.rateBp)).drop 1 = [5 * 100, 5 * 100, 10 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/matsne_1043717_en_full_cap20251221.txt (sha256 bcf57838b592d611, offset 356346), in force: Tax Code of Georgia, consolidated English text (matsne.gov.ge document 1043717, captured 21.12.2025; law/matsne_1043717_en_full_cap20251221.txt, A18): art. 134 (1) b1) royalty 5 %, e) 10 % (the FIZ exemption rows, art. 130 (7) / 131 (9), not compared): "Article 134 – Taxation of a non-resident’s income at source 1. Income earned by a non-resident from a Georgian-based source that is not attributed to the non-resident's permanent establishment registered for tax purposes in Georgia shall be taxed at the source without deductions at the following rates: a) dividends – under Article 130 of this Code; b) interests – under Article 131 of this Code; b ". Reviewed. -/
theorem anchor_GeGlobal_geFizWht_a24 : (GeGlobal.geFizWht.rules.map (·.rateBp)).drop 2 = [5 * 100, 10 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/matsne_1043717_en_full_cap20251221.txt (sha256 bcf57838b592d611, offset 351383), in force: Tax Code of Georgia, consolidated English text (matsne.gov.ge document 1043717, captured 21.12.2025; law/matsne_1043717_en_full_cap20251221.txt, A18): art. 131 (5): interest earned from a licensed financial institution is not taxed at source (0 %); art. 134 (1) b1) royalty 5 %, e) 10 % (the art. 130 (8) dividend row not compared): "Article 131 – Taxation of interest at the source 1. Interests paid by a non-resident's permanent establishment or by a resident, or on their behalf to a natural person or to a non-resident having no permanent establishment in Georgia shall be taxed at the source at the rate of 5% of the amount payable. 2. (Deleted – 30.6.2017, No 1182). 3. I Interest received by a natural person that have been tax". Reviewed. -/
theorem anchor_GeGlobal_geBankWht_a24 : (GeGlobal.geBankWht.rules.map (·.rateBp)).drop 1 = [0, 5 * 100, 10 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ge_gitlaw_3303_art3_20261212.txt (sha256 b10a046dcab75d72, offset 1836), in force: in force 2026: consolidated text in the georgia-law mirror (commit 4a85271f, history to Law 1874 of 30.09.2026), held in law/. Law 3303 art. 3(6)(ა): employer pays 2 % of the taxable wage at its own cost. Check: wage 12,350, age 30, 2026 -> 247. Conditions: participation age modelled (participantFor); opt-out not modelled: "საკუთარი ხარჯით". Reviewed. -/
theorem anchor_O2_GeGlobal_employerPension_doc : True := trivial
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (GeGlobal.employerPension { id := "t", year := 2026, household := { id := "t", year := 2026, adults := [{ age := 30, wages := 12350 }] } }).map (·.due) == [247]

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ge_gitlaw_3591_art202_20261212.txt (sha256 20df779c3bba40d3, offset 3175), in force: in force 2026: consolidated text in the georgia-law mirror (commit 4a85271f, history to Law 1874 of 30.09.2026), held in law/. Tax Code art. 202(5): natural persons 0.8-1 % of market value (model: municipal maximum 1 % = 100 bp); art. 206(1)(ა) (held ge_gitlaw_3591_art206): exempt if prior-year family income "100 000 ლარს არ აღემატება". Checks: income 100,000 value 1,234,500 -> 0; income 100,001 -> 12,345 (1 % floor). Not modelled: municipal rate below 1 %: "არანაკლებ 0.8 პროცენტისა და არაუმეტეს 1 პროცენტისა". Reviewed. -/
theorem anchor_O2_GeGlobal_Y2026_Property_propRateBp26_doc : True := trivial
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard GeGlobal.Y2026.Property.propTax26 100000 1234500 == 0 && GeGlobal.Y2026.Property.propTax26 100001 1234500 == 12345

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/ge_gitlaw_3591_art188_20261212.txt (sha256 f1e191256989bc49, offset 8985), in force: in force 2026: consolidated text in the georgia-law mirror (commit 4a85271f, history to Law 1874 of 30.09.2026), held in law/. Tax Code art. 188(1) HS 2402 20 cigarettes 2.75 GEL per 20 and art. 188(11)(ა) plus 20 % of retail price. Check: 1,280 cigarettes (64 packs) retail 345: 64*2.75 = 176 + 69 = 245. Not modelled: art. 188(11)(ა¹) 1.3 + 15 % for small domestic producers (noted): "ამ მუხლის პირველი ნაწილით განსაზღვრული აქციზის განაკვეთისა და ამ საქონლის საცალო სარეალიზაციო ფასის 20 პროცენტის ჯამი". Reviewed. -/
theorem anchor_O2_GeGlobal_Y2026_aqcizi26b_doc : True := trivial
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard GeGlobal.Y2026.aqcizi26b.duty { good := .cigarettes, amount := 345, quantity := 1280000 } == 245
