import TaxKernel.Global
import R5Common

/-!
# Sudan 2025 (carried forward 2026): employer social insurance contributions (OECD 2200)

Primary statutory text (Ministry of Justice official Sudan Laws portal, consolidated edition 1 May 2017;
`https://moj.gov.sd/sudanlaws/epub/EPUB/xhtml/sn7tha.html`; held copy `owners/SD/evidence/moj-social-insurance-1990-ar.html`,
SHA-256 `03e94bbf6baf4c7607a8b5b6d8f8189a748ccea2058487bea51299a89dd0ba15`):
* Social Insurance Act 1990 (`قانون التأمين الاجتماعي لسنة 1990`), as amended through Act No. 14 of 1997, Act No. 1 of 2004,
  and Act No. 1 of 2006:
  - Art. 4(1)(a)–(b), (d): «تسري أحكام هذا القانون على ... أصحاب الأعمال الذين يستخدمون عاملاً واحداً فأكثر ... يطبق هذا القانون على كل عامل فأكثر» (applies to employers employing one or more workers).
  - Art. 6: «يكون التأمين في الصندوق طبقاً لأحكام هذا القانون إلزامياً، بالنسبة إلى جميع أصحاب الأعمال والعاملين لديهم الذين يسري عليهم هذا القانون» (compulsory insurance).
  - Art. 25(1): «تربط الاشتراكات، التي يؤديها أصحاب الأعمال لصالح المؤمن عليهم على أساس الأجر الشهري، المستحق للمؤمن عليهم».
  - Art. 25(2) (Act No. 14 of 1997): «يربط الاشتراك الشهري الواجب أداؤه بوساطة صاحب العمل للصندوق بنسبة 25% من الأجر الشهري ويلتزم به صاحب العمل، بنسبة 17% على صاحب العمل و8% على المؤمن عليه» (employer share 17%, employee share 8%, total 25%; no statutory wage ceiling or floor).
  - Art. 56(a)(i) (old-age, disability and death allocation within art. 25(2)): «مع عدم الإخلال بأحكام المادة 25(2) : (أولاً) الاشتراكات التي يؤديها صاحب العمل لحساب هذا التأمين بواقع 15% من الأجر الشهري للمؤمن عليهم».
  - Art. 41(a) (employment injury allocation within art. 25(2)): «الاشتراكات الشهرية التي يؤديها صاحب العمل لحساب هذا التأمين، بواقع 2% من الأجر الشهري للمؤمن عليهم، وذلك دون الإخلال بأحكام المادة 25(2)».

Post-2016 continuity: International Social Security Association (ISSA) Country Profiles comparative table
(`https://www.issa.int/databases/country-profiles/contribution-rates`, up-to-date as of July 2024 for Africa)
confirms Sudan old-age, invalidity and survivors (with work-injury benefits financed under the same programme,
footnote `a`) remains at 17% employer and 8% insured person (25% total).

Conditions:
* Covered employment (`wages > 0`, household entity, annual wages as twelve equal months): modelled (17% flat, no ceiling).
* Art. 3 insurable-wage components (basic grade, cost-of-living, housing, transport allowances): not modelled.
* Art. 4(2) exclusions (civil service pension schemes, armed forces/police, foreign diplomatic/international mission staff,
  agricultural/pastoral/forestry employers normally employing fewer than 30 workers, homeworkers, employer family members,
  direct domestic servants, unpaid apprentices <= 3 months): not modelled.
* Art. 4(1)(c), 4(3), 56(a)(iii) self-employed / liberal professions / artisans (rates by regulation): not modelled.
* National Health Insurance Fund employer contribution (NHIF Act 2016; formerly NHIF Act 2001 art. 21(2), rates set by
  Council of Ministers resolution; ISSA July 2024 notes 6% employer / 4% employee): not modelled (resolution unread).
* Full text of Pensions and Social Insurance Act 2016 (`قانون المعاشات والتأمينات الاجتماعية لسنة 2016`) and any 2025/2026
  art. 25(3) Council of Ministers rate resolutions: unread (grade B; carried forward on 2025 and 2026 keys).
-/

namespace SdGlobal
open TaxKernel TaxKernel.Global R5Common

def socialStatute : String :=
  "Social Insurance Act 1990 arts. 4(1), 6, 25(1)–(2), 41(a), 56(a)(i) (MoJ consolidation, Act No. 14/1997; ISSA Africa July 2024): 17% employer share (15% old-age/disability/death + 2% employment injury), no statutory wage ceiling"

def social : Family :=
  { name := "2200 social insurance employer contribution", covers := [.sscEmployer],
    run := fun _ g _ =>
      employerOn "اشتراك التأمين الاجتماعي (صاحب العمل)" socialStatute 1700 (-1) g }

def socialUnsupported (g : CanonGlobal) : List String :=
  if g.entity == .company || !(g.household.adults.any (·.wages > 0)) then [] else
  ["2200 employer social insurance: art. 4(2) statutory exclusions (civil service, armed forces/police, diplomatic staff, agricultural employers <30 workers, homeworkers, family members, direct domestic servants, unpaid apprentices <=3 months) and art. 3 insurable-wage components not modelled; NHIF employer health contribution (NHIF Act 2016, rates set by Council of Ministers resolution) not modelled; 2016 Act full text and 2025/2026 rate resolutions unread (grade B)"]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (employerOn "test" "s" 1700 (-1)
  (CanonGlobal.ofCanon { id := "t", adults := [{ wages := 7299 }] })).map (·.due) == [1240]
#guard (employerOn "test" "s" 1700 (-1)
  (CanonGlobal.ofCanon { id := "t", adults := [{ wages := 1178 }] })).map (·.due) == [200]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (employerOn "test" "s" 1700 (-1)
  (CanonGlobal.ofCanon { id := "t", adults := [{ wages := 0 }] })).isEmpty

-- provenance: statute (Social Insurance Act 1990 art. 25(2): «بنسبة 17% على صاحب العمل»; 17 % x 123,457 = 20,987.69, rounded down 20,987)
#guard (social.run {} (CanonGlobal.ofCanon { id := "t", adults := [{ wages := 123457 }] }) []).map (·.due) == [20987]

end SdGlobal
