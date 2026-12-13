import KhGlobal.BankInterest
import KhGlobal.PrivateReceipts
import KhGlobal.Property

/-!
# KhGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kh_gdt_faq_20261126.html (sha256 877b4eed4cf21874, offset 31761), in force: in force 2026: Prakas 493 MEF.Prk of 19 Jul 2010 as quoted by GDT official FAQ (tax.gov.kh/kh/faq, held 26 Nov 2026, copy of exchange/law/KH/gdt_faq.html): rate 0.1 % a year, base 80 % of total value less 100,000,000 riel per property. Check value 987,654,320: 80 % = 790,123,456; less 100,000,000 = 690,123,456; x 0.1 % = 690,123.456 -> 690,123 (kernel round). Not modelled: Prakas 371 valuation tables (value is input): "- ពន្ធលើអចលនទ្រព្យ ត្រូវប្រមូលប្រចាំឆ្នាំតាមអត្រា ០,១ ភាគរយ នៃមូលដ្ឋានគិតពន្ធ។<br />- មូលដ្ឋានគិតពន្ធលើអចលនទ្រព្យ គឺ ៨០% (ប៉ែតសិប) ភាគរយ នៃតម្លៃអចលនទ្រព្យសរុប (ទាំងតម្លៃដី និង តម្លៃសំណង់) ចំពោះតម្លៃសំណង់ គឺអាស្រ័យលើអាយុកាលសំណង់ (ត្រឹម១០ឆ្នាំ ឬលើស១០ឆ្នាំ) ប្រភេទសំណង់ (ឥដ្ឋបេតុង ឬមិនមែនឥដ្ឋបេតុង ឬខុនដូ) និងតម្លៃគិតតាមជាន់នីមួយៗ&nbsp;&nbsp;ដែលតម្លៃគិតពន្ធលើអចលនទ្រព្យ មាន ចែងក្នុងឧបសម្ព័ន្ធរាជធានី-ខេត". Reviewed. -/
theorem anchor_O2_KhGlobal_Property_prop0_doc : True := trivial
-- provenance: statute (Prakas 493/2010 via GDT FAQ; (987,654,320x4/5 - 100,000,000) x 0.1 % = 690,123.456)
#guard KhGlobal.Property.prop0.base { kind := .home, value := 987654320 } == 690123456
#guard KhGlobal.Property.prop0.amount { kind := .home, value := 987654320 } == 690123

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kh_gdt_faq_20261126.html (sha256 877b4eed4cf21874, offset 466528), in force: in force 2026: Prakas 577 MEF.Prk.GDT of 19 Sep 2024 as quoted by GDT official FAQ (tax.gov.kh/kh/faq, held 26 Nov 2026, copy of exchange/law/KH/gdt_faq.html): stamp tax on share transfer 0.1 %, or 4 % when immovable property / total assets exceeds 50 %. Checks: 123,456,000 x 0.1 % = 123,456 (ratio 50); x 4 % = 4,938,240 (ratio 51). Input flag: khImmovableAssetRatioPct: "lass="collapse h25" id="toggle_33_3"> <div class="faq_answer">នៅពេលដែលសមាមាត្រនៃអចលនទ្រព្យសរុបបែងចែកដោយទ្រព្យសកម្មសរុបគឺច្រើនជាង 50% នោះអត្រាសម្រាប់ការផ្ទេរភាគហ៊ុនគឺ 4% ប៉ុន្តែនៅពេលដែលសមាមាត្រនោះតិចជាង 50% នោះអត្រាសម្រាប់ការផ្ទេរភាគហ៊ុនគឺ 0.1.%។<br />ឯកសារយោង៖<br />&shy;&nbsp;&nbsp; &nbs". Reviewed. -/
theorem anchor_O2_KhGlobal_Property_shareDuty_doc : True := trivial
-- provenance: statute (Prakas 577/2024 via GDT FAQ; 123,456,000 x 0.1 % = 123,456; x 4 % = 4,938,240)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":0}]},\"purchases\":[{\"kind\":\"unlistedShares\",\"price\":123456000,\"khImmovableAssetRatioPct\":50}]}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (KhGlobal.Property.shareDuty g).map (·.due) == [123456]
    | .error _ => false)
  | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":0}]},\"purchases\":[{\"kind\":\"unlistedShares\",\"price\":123456000,\"khImmovableAssetRatioPct\":51}]}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (KhGlobal.Property.shareDuty g).map (·.due) == [4938240]
    | .error _ => false)
  | .error _ => false)

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kh_gdt_faq_20261126.html (sha256 877b4eed4cf21874, offset 102247), in force: in force 2026: Law on Taxation 2023 art. 25 and Prakas 578/2024 art. 44 as quoted by GDT official FAQ (tax.gov.kh/kh/faq, held 26 Nov 2026, copy of exchange/law/KH/gdt_faq.html): resident withholding 6 % on domestic-bank fixed-term deposit interest, 4 % on non-fixed deposits, 15 % on non-bank interest. Checks: 7,654,350 x 6 % = 459,261; x 4 % = 306,174. Input flags: payer, depositTerm, taxResident: "អត្រា ១៥% ចំពោះ៖<br />o ប្រាក់ចំណូលដែលបុគ្គលមិនស្ថិតក្រោមរបបស្វ័យប្រកាសបានទទួលពីការបំពេញសេវានានា រួមទាំងការគ្រប់គ្រង ឬការពិគ្រោះយោបល់ ឬសេវាប្រហាក់ប្រហែល<br />o សួយសារចំពោះទ្រព្យអរូបី និងភាគកម្មក្នុងធនធានរ៉ែ និងការប្រាក់ដែលអ្នកជាប់ពន្ធនិវាសនជនដែលប្រកបអាជីវកម្មក្រៅពីធនាគារក្នុងស្រុកបង់ទៅឱ្យអ្នកជាប់ពន្ធនិវាសនជន។<br />­ អត្រា ១០% ចំពោះប្រាក់ចំណូលពីការជួលចលនទ្រព្យឬអចលនទ្រព្យ។<br />­ អត្រា ៦% ចំពោះការប្". Reviewed. -/
theorem anchor_O2_KhGlobal_BankInterest_amount_doc : True := trivial
-- provenance: statute (LoT 2023 art. 25 via GDT FAQ; 7,654,350 x 6 % = 459,261; x 4 % = 306,174)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":0}]},\"incomes\":[{\"kind\":\"interest\",\"amount\":7654350,\"person\":0,\"payer\":\"domesticBank\",\"depositTerm\":\"fixed\"}]}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (match g.incomes with | i :: _ => (match KhGlobal.BankInterest.amount g i 0 with | .ok v => v == 459261 | .error _ => false) | _ => false)
    | .error _ => false)
  | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":0}]},\"incomes\":[{\"kind\":\"interest\",\"amount\":7654350,\"person\":0,\"payer\":\"domesticBank\",\"depositTerm\":\"nonFixed\"}]}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (match g.incomes with | i :: _ => (match KhGlobal.BankInterest.amount g i 0 with | .ok v => v == 306174 | .error _ => false) | _ => false)
    | .error _ => false)
  | .error _ => false)

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/kh_gdt_faq_20261126.html (sha256 877b4eed4cf21874, offset 102247), in force: in force 2026: Law on Taxation 2023 art. 25 as quoted by GDT official FAQ (tax.gov.kh/kh/faq, held 26 Nov 2026, copy of exchange/law/KH/gdt_faq.html): 15 % withholding on service income of a person outside self-assessment. Check 3,456,780 x 15 % = 518,517: "អត្រា ១៥% ចំពោះ៖<br />o ប្រាក់ចំណូលដែលបុគ្គលមិនស្ថិតក្រោមរបបស្វ័យប្រកាសបានទទួលពីការបំពេញសេវានានា". Reviewed. -/
theorem anchor_O2_KhGlobal_PrivateReceipts_flatTax_doc : True := trivial
-- provenance: statute (LoT 2023 art. 25 via GDT FAQ; 3,456,780 x 15 % = 518,517)
#guard (match KhGlobal.PrivateReceipts.flatTax 3456780 with | .ok v => v == 518517 | .error _ => false)
