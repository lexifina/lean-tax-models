import BhGlobal.Model
import BhGlobal.Y2026.Social
import BhGlobal.Y2026.Payroll
import TaxKernel.Keys
import TaxKernel.KeyRead
import BhGlobal.FamilyIds

/-!
# Bahrain: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/bh.json` (reviewer M3: Law 14/2022 art. 4, PM Decision 79/2025, DL 44/2026, Law 19/2026; LLOC texts in `law/`). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/bh_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x, employee social insurance) | same (A): arts 17, 33(2), DL 78/2006 art. 6(1) unchanged (reviewer M3) |
| 2200 SIO employer | changed (A): old-age 15 % (Law 14/2022 art. 4) | `Y2026.Social` |
| 3000 LMRA | changed (A): BHD 7.5 / 12.5 a month, BHD 105 a year per permit (Decision 79/2025) | `Y2026.Payroll` |
| other families | unknown (grade C) |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): in 2 `.replace` arm(s) of year families the tax-prefix drop was vacuous and is gone (1 generated wrapper(s) now `.replace (LIST)`): each dropped tax is made only in defs those families do not reach (agentD12/vac4.py), so the filter kept every charge.
-/

namespace BhGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((BhGlobal.model.families.filter fun f => ["2200 SIO employer contributions", "3000 LMRA monthly fee"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Income tax (oil companies)", "Sale agreement registration fee", "ضريبة القيمة المضافة", "Customs import duty (applied tariff, WTO IDB 2025)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Income tax (Legislative Decree 22/1979)" =>
    .same "PwC Bahrain (Last reviewed 26.7.2026) taxes on corporate income: 46 % on net profits of oil and gas / hydrocarbon businesses; (Reviewer R13; builder B13, B)"
  | "4400 property registration fee" =>
    .same "Official LLOC Arabic Law No. 13/2013, art. 50 First (LLOC page fetched 2026-11-26, HTTP 200, SHA-256 69201d76cc6c2c14a485e7924a08f8b5b28b2c27273f0a6eaa967b4813df5575): “رسم قيد عقد البيع 2% (اثنان بالمائة) من قيمة العقار، ويخصم 15% من رسم قيد العقد إذا تم القيد خلال 60 يوماً من تاريخ إجراء البيع.” This is the standard sale-registration fee for the 2025 key. The 2026 current official SLRB services-fees page (fetched 2026-11-26, HTTP 200, SHA-256 e70257e121646a237b06ef6922f28a611f9cd16d9d7eccfe4aeb23c2d0ff0e09) says: “يحصل رسم وقدرة 2% من قيمة العقار مع التخفيض الى 1.7 % في حال تم تقديم طلب التسجيل خلال ستين يوماً من تاريخ توثيق عقد البيع.” It confirms the same standard fee for the 2026 key; the reduced rate is conditional. Law art. 34 says: “ويخفض رسم قيد المحرر في السجل العقاري بنسبة 15% (خمسة عشر بالمائة) إذا قدم المحرر الموثق لقيده في السجل خلال شهرين من تاريخ توثيقه، وللرئيس بقرار مسبب مد هذه المدة شهرين آخرين إذا أُبديت أعذار مقبولة.” Art. 34 and art. 50 use different timing triggers. The purchase input has no sale, notarization, filing or extension dates, so the model applies only the standard fee and does not infer discount eligibility. The full art. 34/art. 59 amendment history and exemptions remain unverified/not modelled; the art. 53/54 special bases and valuation inquiry are not represented."
  | "2200 SIO employer contributions" => .replace (([BhGlobal.Y2026.social26]).map fun f => { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; DL 44/2026 arts. 1–2, 4 (Social Insurance Law art. 19 bis): all contribution branches use the Cabinet-set minimum wage for persons insured against non-occupational old-age, disability and death, if first registered after the law takes effect. DL 44/2026 art. 1 adds the minimum-wage base across all contribution branches for persons insured under non-occupational old-age, disability and death coverage; art. 2 limits it to people first registered after the law takes effect (“بعد نفاذ أحكام هذا القانون”). The LLOC record gives publication on 8 October 2026 in Official Gazette 3909; art. 4 (“ويُعمل به من اليوم التالي لتاريخ نشْرِه في الجريدة الرسمية”) makes DL 44 effective 9 October 2026. Prime Minister Decision 59/2026 art. 1 sets BHD 350 per month for that coverage group (“ثلاثمائة وخمسين ديناراً شهرياً”). The LLOC record gives publication on 12 November 2026 in Official Gazette 3920; decision art. 2 (“ويُعمل به من اليوم التالي لتاريخ نشره في الجريدة الرسمية”) makes the BHD 350 amount effective 13 November 2026. The decision does not expressly make the amount retroactive to 9 October. Coverage, first-registration date, and monthly contribution-basis/period inputs are not represented, so the model does not calculate the floor."} })
  | "3000 LMRA monthly fee" => .replace ([BhGlobal.Y2026.payroll26])
  | "5111 ضريبة القيمة المضافة, 5121 الضريبة الانتقائية" => .rework (fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => ch.oecd != .excise).map fun ch => { ch with statute := ch.statute ++ "; 2026: LLOC DL 48/2018 art 3 replaced by Law 33/2021 art 3: “تُفرَض الضريبة بنسبة أساسية مقدارها (10%) من قيمة التوريد أو الاستيراد ما لم يرد نص خاص في هذا القانون بالإعفاء من الضريبة أو فرْضِها بنسبة الصفر بالمائة”; Law 33/2021 art 5: “يُعمل بأحكام المادة الثالثة من هذا القانون اعتباراً من أول يناير 2022”. Applies in 2025 and 2026. (research A; builder B16: kept; the entry 7 charges of this family are listed grade C)" } })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Social Insurance Law DL 24/1976 art. 33(2) employee old-age 7 % and art. 17 ceiling BHD 4,000 a month, DL 78/2006 art. 6(1) unemployment 1 %: unchanged in 2026 (DL 44/2026 art. 1 adds Social Insurance Law art. 19 bis: the base for all contribution branches for people insured against non-occupational old-age, disability and death follows a Cabinet-set minimum wage; art. 2 limits this to first registrations after entry into force. DL 44/2026 art. 1 adds the minimum-wage base across all contribution branches for persons insured under non-occupational old-age, disability and death coverage; art. 2 limits it to people first registered after the law takes effect (“بعد نفاذ أحكام هذا القانون”). The LLOC record gives publication on 8 October 2026 in Official Gazette 3909; art. 4 (“ويُعمل به من اليوم التالي لتاريخ نشْرِه في الجريدة الرسمية”) makes DL 44 effective 9 October 2026. Prime Minister Decision 59/2026 art. 1 sets BHD 350 per month for that coverage group (“ثلاثمائة وخمسين ديناراً شهرياً”). The LLOC record gives publication on 12 November 2026 in Official Gazette 3920; decision art. 2 (“ويُعمل به من اليوم التالي لتاريخ نشره في الجريدة الرسمية”) makes the BHD 350 amount effective 13 November 2026. The decision does not expressly make the amount retroactive to 9 October. Coverage, first-registration date, and monthly contribution-basis/period inputs are not represented, so the model does not calculate the floor. Law 19/2026 amends art. 144; LLOC texts; reviewer M3, A)",
    families := familyYear,
    absent := [],
    notes := ["Bahrain 2026: kernel 2.10.0 dated model; family statuses in BhGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => BhGlobal.consumptionUnsupported g ++ BhGlobal.corporateUnsupported g ++ BhGlobal.socialUnsupported g ++ BhGlobal.Y2026.payrollUnsupported26 g ++ BhGlobal.transfersUnsupported g ++ BhGlobal.customsUnsupported g ++ droppedNotes args g ++ ((((BhGlobal.model.families.filter ((·.id == some BhGlobal.FamilyIds.fam51115121))).flatMap fun f => f.run args g []).filter fun ch => ([] : List String).any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map fun t => s!"{t}: 2026 not modelled (grade C)") ++ ((((BhGlobal.model.families.filter ((·.id == some BhGlobal.FamilyIds.fam51115121))).flatMap fun f => f.run args g []).filter fun ch => ["الضريبة الانتقائية"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map fun t => s!"{t}: 2026 not modelled (grade C)") }

/-- Municipal fee on an owned dwelling (2 Dec 2026). Executive regulations of the Municipalities Law (Decree-Law
No. 35 of 2001), as stated by the Ministry of Municipalities Affairs and Agriculture (mun.gov.bh, «Update Municipal
Fees Account», read 2 Dec 2026): «The monthly municipal fees depend on the construction area of the property so
that the fee is not less than 2 BHD and not more than 11 BHD depending on the construction area and the
corresponding Municipal Fee». The table of areas was not read: the monthly fee is the asset's
`bhMunicipalFeeMonthly` (dinars, kept within 2 to 11) and, where that is absent, the minimum of 2 dinars a month.
Twelve months are booked. The fee on rented premises (a share of the rent, on the tenant's account) is not a
charge on the owner and is not booked. -/
def bhAssetJson (g : CanonGlobal) (i : Nat) : Lean.Json := (TaxKernel.K.«assets».arr g.raw).toList.getD i Lean.Json.null

def municipalFee26 : Family :=
  { name := "4100 Municipal fee on an owned dwelling", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.assets.zipIdx.filterMap fun (a, i) =>
        if a.kind != .home then none else
        let m := TaxKernel.K.«bhMunicipalFeeMonthly».int (bhAssetJson g i)
        let monthly := if m ≤ 0 then 2 else min 11 (max 2 m)
        some (flatCharge .propertyRecurrent "Municipal fee, owned dwelling (12 months)" (12 * monthly) (event := s!"asset {i + 1}") (level := .local)
          (base := a.statutoryValue)
          (statute := "Executive regulations of the Municipalities Law (Decree-Law No. 35 of 2001): monthly fee by construction area, 2 to 11 dinars; the minimum where bhMunicipalFeeMonthly is not given")) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((municipalFee26.run [] { id := "h", household := { id := "h" }, assets := [{ kind := .home, value := 100000 }] } []).map (·.due)) == [24]

def model : GlobalModel :=
  { BhGlobal.model.forYear plan with
    families := (BhGlobal.model.forYear plan).families ++ [municipalFee26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (BhGlobal.model.families.filter plan.isUnknown).map (·.name) == ["5123 customs import duty (WTO IDB 2025)"]
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["5111 ضريبة القيمة المضافة, 5121 الضريبة الانتقائية"].all fun n => (BhGlobal.model.families.filter (·.name == n)).length == 1
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard BhGlobal.model.families.all fun f => (f.name == "5111 ضريبة القيمة المضافة, 5121 الضريبة الانتقائية") == (f.id == some BhGlobal.FamilyIds.fam51115121)
#guard model.families.all fun f => (f.name == "5111 ضريبة القيمة المضافة, 5121 الضريبة الانتقائية") == (f.id == some BhGlobal.FamilyIds.fam51115121)

/-- L057 (reviewer D14 2026-12-12): consumption inputs for the typed-drop guard below: every good, a household and a company
selling it, 2025 and 2026 (60 lines, all parsed). -/
private def d14Probe : List TaxKernel.Global.CanonGlobal :=
  (["food", "nonAlcoholic", "beer", "wine", "spirits", "cigarettes", "tobaccoOther", "clothing", "electricity", "gas", "petrol", "diesel", "heatingOil", "restaurants", "other"].flatMap fun good =>
    [2025, 2026].flatMap fun y => ["household", "company"].map fun e =>
      s!"\{\"schema\":\"global/2.0\",\"entity\":\"{e}\",\"year\":{y},\"id\":\"p\",\"household\":\{\"id\":\"h\",\"adults\":[\{\"age\":40,\"wages\":60000}],\"children\":[]},\"company\":\{\"turnover\":1300000,\"profit\":200000,\"sales\":[\{\"good\":\"{good}\",\"net\":100000}]},\"consumption\":[\{\"good\":\"{good}\",\"amount\":200000,\"quantity\":100000,\"abvBp\":{if good == "beer" then 500 else if good == "spirits" then 4000 else if good == "wine" then 1200 else 0}}]}").filterMap fun l =>
    match (Lean.Json.parse l).bind TaxKernel.Global.parseGlobal with
    | .ok g => some g
    | .error _ => none

-- provenance: property (L057 reviewer D14: on d14Probe the typed excise test (kernel ExciseRule.toCharge_oecd, filter_excise_eq_prefix) and the tax-prefix test it replaced agree on every charge of the family; the probe makes excise charges)
#guard d14Probe.length == 60 && (BhGlobal.model.families.filter (·.name == "5111 ضريبة القيمة المضافة, 5121 الضريبة الانتقائية")).all (fun f => d14Probe.all fun g => (f.run [] g []).all fun ch => (ch.oecd == .excise) == (["الضريبة الانتقائية"].any fun t => ch.tax.startsWith t)) && (BhGlobal.model.families.filter (·.name == "5111 ضريبة القيمة المضافة, 5121 الضريبة الانتقائية")).any (fun f => d14Probe.any fun g => (f.run [] g []).any (·.oecd == .excise))
end BhGlobal.Y2026

namespace BhGlobal
open TaxKernel TaxKernel.Global

/-- Bahrain with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

end BhGlobal
