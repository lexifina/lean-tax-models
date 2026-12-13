import KgGlobal.Model
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import KgGlobal.ChargeIds

/-!
# Kyrgyzstan 2026: dividends of individuals (1100), excise on cigarettes (5121)

Builder 6 (errata reviewer M3 kg 0, 3). Tax Code of 18 January 2022, kyrgyzstan-law consolidated edition 44293
(29.10.2025) and Law No. 262 of 31.12.2025 (in force 1.1.2026):
* **art. 191(7)(4-1)** (Law No. 243 of 29.10.2025, replacing (4)): dividends of domestic organisations are exempt for
  citizens of the Kyrgyz Republic whatever their residence and for resident non-citizens. An ordinary domestic dividend
  of an explicitly non-resident non-citizen bears 10 % (art. 197(1): "в размере 10 процентов").
  Art. 191(7)(11) also exempts a non-resident's dividend from profit taxed under art. 423(6-1); the income record's
  `profitTaxedUnderArticle423_6_1` flag states that legal fact. No nationality/residence supplied retains the resident
  citizen convention of the 2025 model. Sources and conditions: owners/KG/FIXES.md (2026-11-26).
* **art. 336(1) row 12 1)**: filter cigarettes 3 000 som per 1 000 for 2025, **3 250** for 1.1-31.12.2026 (3 500 from
  2027).
* Cabinet Resolution No. 94 of 22 February 2022, para. 2 and annex 3 row 10, as amended by
  No. 811 of 18 December 2025: "Пиво, расфасованное и нефасованное, классифицируемое в товарной
  позиции ТН ВЭД 2203"; "с 1 января по 31 декабря 2026 года"; "20 сомов/литр".
  Official Customs copy, version through 18 December 2025, PDF created 2 February 2026:
  owners/KG/sources/customs_excise_schedule_pdf.pdf, SHA256
  4d082e465a1d90b61b6206b3c7e3776ea510df9ccf115b167f5a7f299ea0f2d9.
  The 2025 actual beer tariff is not established by this 2026 schedule; no 2025 rate is inferred.
-/

namespace KgGlobal.Y2026.Families
open TaxKernel TaxKernel.Global

def capital26 : Family :=
  { name := "1100 capital income (final/schedular)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.incomes.zipIdx.filter fun (i, _) => i.kind == .dividend && !i.foreign).map fun (i, k) =>
        let recipient := adultNationality g i.person
        let citizen := (recipient.national? (TaxKernel.Global.CountryIn.code TaxKernel.Global.Iso3166.KG)).getD true
        let resident := recipient.resident.getD true
        let record := (TaxKernel.K.«incomes».arr g.raw)[k]?.getD Lean.Json.null
        let exemptProfit := TaxKernel.K.«profitTaxedUnderArticle423_6_1».bool record
        if citizen || resident || exemptProfit then
          charge .pit "Подоходный налог с дивидендов (освобождены)" i.amount pos (fun _ => 0) (event := s!"income {k + 1}") (level := .central)
            (statute := if !citizen && !resident && exemptProfit then
              "Tax Code 2022 art. 191 ч. 7 п. 11: non-resident dividend from profit taxed under art. 423 ч. 6-1 (2026)"
            else "Tax Code 2022 art. 191 ч. 7 п. 4-1 as replaced by Law No. 243 of 29.10.2025: dividends of domestic organisations exempt for KG citizens (any residence) and resident non-citizens")
        else
          charge .pit "Подоходный налог с дивидендов (10 %)" i.amount pos (fun b => divR .down (1000 * b) BP) (event := s!"income {k + 1}") (level := .central)
            (statute := "Tax Code 2022 arts. 185(1)(4), 186(1)(4), 197(1), 201(1); art. 191(7)(4-1), (11) exemptions do not cover this recipient and profit (2026)")) }

def ev26 : String := "; 2026: unchanged (Tax Code art. 336(1), kyrgyzstan-law ed. 44293 and Law No. 262; reviewer M3, A)"

def excise26 : Excise :=
  { KgGlobal.Consumption.excise with
    rates := KgGlobal.Consumption.excise.rates.map fun r => if r.good == .cigarettes then
      { r with perUnitNum := 3250, statute := "Tax Code 2022 art. 336(1) row 12 1) (1 000 штук: 3 250 сомов for 1.1-31.12.2026)" }
    else if r.good == .beer then
      { r with perUnitNum := 20, statute := "Cabinet Resolution No. 94 (22.02.2022), para. 2, annex 3 row 10, as amended by No. 811 (18.12.2025): beer HS 2203, 20 KGS/litre from 01.01 to 31.12.2026" }
    else { r with statute := r.statute ++ ev26 } }

-- provenance: property (well-formedness of the parameter record)
theorem excise26_valid : TaxKernel.Global.Excise.wf excise26 = true := by decide

/-- the 2025 family `f` with its VAT and sales-tax charges kept (cited for 2026) and its excise charges replaced -/
def consumption26Of (f : Family) : Family :=
  { f with run := fun a g p =>
      ((f.run a g p).filter fun ch => !([KgGlobal.ChargeIds.tax, KgGlobal.ChargeIds.tax2, KgGlobal.ChargeIds.tax3, KgGlobal.ChargeIds.tax4].any ch.isId)).map (fun ch => { ch with statute := ch.statute ++ "; 2026: НК КР ст. 254 12 %, ст. 366(1), 368 unchanged (consolidated text of 2026-11-03, kyrgyzstan-law; reviewer M3, A)" })
      ++ excise26.charges g.consumption }

-- 20 cigarettes: 65 som in 2026, 60 in 2025; ordinary beer in 2026: 20 som per litre.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard excise26.duty { good := .cigarettes, amount := 150, quantity := 20000 } == 65
#guard KgGlobal.Consumption.excise.duty { good := .cigarettes, amount := 150, quantity := 20000 } == 60
#guard excise26.duty { good := .beer, amount := 100, quantity := 1000 } == 20
-- domestic dividends of 100 000: 0 in 2026 (exempt); 0 in the 2025 model too since the 2025 fix (art. 191 ч. 7 п. 4)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (capital26.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .dividend, amount := 100000 }] } []).map (·.due) == [0]
#guard (KgGlobal.Capital.fam0.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .dividend, amount := 100000 }] } []).map (·.due) == [0]

/-- 2026-11-30: Tax Code 2022 (kyrgyzstan-law ed. 44293, held `world/B05-former-ussr/kg/law/kg_tc_ed44293.txt`) art. 189
ч. 1 п. 3: the aggregate annual income includes "стоимость безвозмездно полученного актива"; art. 191 ч. 5 п. 3 exempts
"стоимость имущества, работ, услуг, полученных физическим лицом от близких родственников в порядке наследования или
дарения" (art. 3 п. 4: spouses, adoptive parents/children, guardians, parents, children, siblings, grandparents,
grandchildren); art. 197 ч. 1: 10 %. A gift (`transfers`, kind gift) from an unrelated person or a niece/nephew is taxed
at 10 % of its value (assessed value where given); otherRelative (degree not stated) and close relatives are not. -/
def gift26 : Family :=
  { name := "1100 подоходный налог: безвозмездно полученные активы (2026)", covers := [],
    run := fun _ g _ => if g.entity == .company then [] else
      (g.transfers.zipIdx.filter fun (t, _) => t.kind == .gift && (t.relation == .unrelated || t.relation == .nieceNephew)).map fun (t, k) =>
        charge .pit "Подоходный налог: безвозмездно полученный актив (10 %)" (pos t.statutoryValue) id
          (fun b => divR .down (1000 * b) BP) (event := s!"transfer {k + 1}") (level := .central)
          (statute := "Tax Code 2022 arts. 189(1)(3), 191(5)(3), 197(1) (2026): gift from a person who is not a close relative (art. 3 п. 4)") }

private def sg (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- provenance: statute (Tax Code art. 336(1) row 12 1) 3 250 som per 1000 sticks 2026; Cabinet Res. No. 94 as amended by No. 811 beer 20 som/litre 2026; art. 197(1) 10 %)
-- 1234567 sticks: floor(1234567*3250/1000000) = floor(4012.34) = 4012; beer 1234567 ml: floor(24691.34) = 24691;
-- non-resident KZ national, domestic dividend 1234560: 123456; unrelated gift 1234560: 123456
#guard excise26.duty { good := .cigarettes, amount := 100, quantity := 1234567 } == 4012
#guard excise26.duty { good := .beer, amount := 100, quantity := 1234567 } == 24691
#guard (capital26.run [] (sg "{\"id\": \"t\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t\", \"adults\": [{\"age\": 40, \"wages\": 0, \"nationality\": \"KZ\", \"resident\": false}]}, \"incomes\": [{\"kind\": \"dividend\", \"amount\": 1234560}]}") []).map (·.due) == [123456]
#guard (gift26.run [] (sg "{\"id\": \"t\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t\", \"adults\": [{\"age\": 40, \"wages\": 0}]}, \"transfers\": [{\"kind\": \"gift\", \"value\": 1234560, \"relation\": \"unrelated\"}]}") []).map (·.due) == [123456]
end KgGlobal.Y2026.Families
