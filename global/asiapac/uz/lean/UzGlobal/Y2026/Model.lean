import UzGlobal.Model
import UzGlobal.Y2026.Corporate
import UzGlobal.Y2026.Property
import UzGlobal.Y2026.Consumption
import UzGlobal.Y2026.VatAdjust
import UzGlobal.Y2026.Req55DeferralInterest
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Uzbekistan: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/uz.json` (Tax Code as in force, lex.uz; ЗРУ-1104/1108). Ledger rows: `y2026/ledger/CHANGES.jsonl`.
-/

namespace UzGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 corporate income tax and withholding" => .replace UzGlobal.Y2026.Corporate.families26
  | "2300 individual entrepreneur social tax" => .replace [UzGlobal.Social.proprietorFamily 2026]
  | "2200 employer social contributions" =>
    .same "Tax Code art. 405 (social tax 12 %): no 2025-26 amendment note (lex.uz text in force)"
  | "5111 НДС, 5121 акцизный налог" => .replace UzGlobal.Y2026.consumptionFamilies26
  | "1100 capital income (final/schedular)" =>
    .same "Tax Code art. 381 part 2: dividends and interest 5 %, no 2024-26 amendment note in the lex.uz consolidated text"
  | "4100 recurrent taxes on immovable property" => .replace UzGlobal.Y2026.Property.families26
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    -- Art. 385(3)(1), ZRU-1108: "chiqarilish sanasi — 2026-yil 1-yanvar".
    -- Set the rule year even when nested household input omits its own year.
    pit := .line (fun _ c => (UzTax.out { c with year := 2026 }).toJson)
      "Tax Code arts. 381, 385(3)(1), 394; ZRU-1108 removes the individual-entrepreneur annual-declaration category from 2026-01-01",
    families := familyYear,
    extra := [UzGlobal.Y2026.VatAdjust.family, UzGlobal.Y2026.Req55DeferralInterest.family],
    absent := [{ oecd := .payroll, why := "Not levied in 2026: Tax Code art. 17 (lex.uz consolidated text) lists every tax: VAT, excise, profit tax, PIT, subsoil, water, property, land and social tax" },
               { oecd := .wealth, why := "Not levied in 2026: Tax Code art. 17 (lex.uz consolidated text) lists every tax: VAT, excise, profit tax, PIT, subsoil, water, property, land and social tax" },
               { oecd := .estate, why := "Not levied in 2026: Tax Code art. 17 (lex.uz consolidated text) lists every tax: VAT, excise, profit tax, PIT, subsoil, water, property, land and social tax" }],
    notes := ["Uzbekistan 2026: kernel 2.10.0 dated model; family statuses in UzGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => UzGlobal.Y2026.unsupported26 g ++ UzGlobal.Y2026.Property.unsupported26 g ++ UzGlobal.Social.unsupported args g ++ UzGlobal.Y2026.VatAdjust.unsupported g ++ UzGlobal.Y2026.Req55DeferralInterest.unsupported g }

/-- State duty for the notarial certification of a contract transferring immovable property (2 Dec 2026). Law on
State Duty (ЎРҚ-600 of 06.01.2020, lex.uz 4680944, text with amendments to 14.11.2026, read 2 Dec 2026), annex,
item 4 (а): «кўчмас мол-мулкни бошқа шахсга ўтказиш билан боғлиқ шартномаларни тасдиқлаганлик учун: агар кўчмас
мол-мулк Тошкент, Нукус шаҳарларида ва вилоят марказларида жойлашган бўлса — БҲМнинг 1 баравари; агар кўчмас мол-мулк
бошқа аҳоли пунктларида жойлашган бўлса — БҲМнинг 50 фоизи». The base calculation amount is 412 000 soums from
1 August 2025 and 440 000 from 1 September 2026 (UP-91, UP-115); the date of the purchase is not an input and the
amount in force from January to August 2026 is used. A purchase is taken as one in Tashkent, Nukus or a regional
centre unless the purchase record states `uzOutsideRegionalCentre` true (half). Not applied: the half rate for a
transfer to a close relative (note to item 4 (а)), and item 4 (б) (new buildings in Tashkent city and region bought
by foreign citizens holding a residence permit: 10 % of the contract). It is booked on the buyer. -/
def uzPurchaseJson (g : CanonGlobal) (i : Nat) : Lean.Json := (TaxKernel.K.«purchases».arr g.raw).toList.getD i Lean.Json.null

def notarialDuty26 : Family :=
  { name := "4400 State duty on the notarised transfer of immovable property", covers := [.transactions],
    run := fun _ g _ =>
      g.purchases.zipIdx.filterMap fun (p, i) =>
        if !p.kind.isRealEstate || p.price ≤ 0 then none else
        let half := TaxKernel.K.«uzOutsideRegionalCentre».bool (uzPurchaseJson g i)
        some (flatCharge .transactions "State duty, notarised transfer of immovable property" (if half then 206000 else 412000)
          (event := s!"purchase {i + 1}") (base := p.price)
          (statute := "Law on State Duty ЎРҚ-600 of 06.01.2020, annex item 4 (а): one base calculation amount (412 000 soums) in Tashkent, Nukus and regional centres, half elsewhere")) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((notarialDuty26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 500000000 }] } []).map (·.due)) == [412000]

def model : GlobalModel :=
  { UzGlobal.model.forYear plan with
    families := (UzGlobal.model.forYear plan).families ++ [notarialDuty26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard UzGlobal.model.families.all (fun f => !plan.isUnknown f)
#guard model.year == 2026

/- State duty law ЎРҚ-600, annex item 4 (а) (lex.uz/docs/4680944, version 14.11.2026, held
law/lex_4680944_state_duty_uz_20261213.html): «агар кўчмас мол-мулк Тошкент, Нукус шаҳарларида ва вилоят марказларида
жойлашган бўлса — БҲМнинг 1 баравари агар кўчмас мол-мулк бошқа аҳоли пунктларида жойлашган бўлса — БҲМнинг 50 фоизи».
BHM 412 000 (UP-91 cl. 3(б)(ii), law/lex_7553336_mrot_ru.html, from 1 Aug 2025; the 440 000 from 1 Sep 2026 is not
applied, the purchase date is not an input). Outside a regional centre: 50 % × 412 000 = 206 000; in one: 412 000. -/
-- provenance: statute (State duty law ЎРҚ-600 annex item 4 (а); UP-91 BHM)
#guard ((notarialDuty26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 734567891 }], raw := (Lean.Json.parse "{\"purchases\":[{\"uzOutsideRegionalCentre\":true}]}").toOption.getD Lean.Json.null } []).map (·.due)) == [206000]
#guard ((notarialDuty26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 734567891 }], raw := (Lean.Json.parse "{\"purchases\":[{\"uzOutsideRegionalCentre\":false}]}").toOption.getD Lean.Json.null } []).map (·.due)) == [412000]

end UzGlobal.Y2026

namespace UzGlobal
open TaxKernel TaxKernel.Global

/-- Uzbekistan with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end UzGlobal
