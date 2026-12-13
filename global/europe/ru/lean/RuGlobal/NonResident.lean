import TaxKernel.World
import RuTax.Basic
import TaxKernel.Keys
import TaxKernel.WellFormed

/-!
# Russia: НДФЛ of individuals who are not tax residents (gfr1, 2026-11-30)

НК РФ ст. 224 п. 3 (text as in force from 1 January 2025, `ru/law/nkrf224_legalacts_wb20250219.txt`; 425-ФЗ of
28.11.2025 changes no rate for 2026): "Налоговая ставка устанавливается в размере 30 процентов в отношении всех
доходов, получаемых физическими лицами, не являющимися налоговыми резидентами Российской Федерации, за исключением
доходов, получаемых: в виде дивидендов от долевого участия в деятельности российских организаций ... в отношении
которых налоговая ставка устанавливается в размере 15 процентов". Ст. 210 п. 4: for income taxed at other rates
than ст. 224 п. 1 "налоговые вычеты, предусмотренные статьями 218 - 221, 222 настоящего Кодекса, не применяются"
(no child deductions).

Applied when every adult is declared non-resident (`resident` or `taxResident` false): wages, self-employment and
rent at 30 %, dividends (taken as from Russian organisations) at 15 %, gains at 30 %. Not read: the ст. 224 п. 3.1
categories taxed at the resident scale (patent workers, highly qualified specialists, compatriots' programme, crews,
refugees) and 15 % deposit interest (interest and pensions are ignored, as in the resident model).
-/

namespace RuGlobal.NonResident
open TaxKernel Lean

def adultNonresident (a : Json) : Bool :=
  (a.getObjValAs? Bool "resident").toOption == some false ||
  (a.getObjValAs? Bool "taxResident").toOption == some false

/-- ст. 224 п. 3: 30 %. -/
def flat30 : Schedule := Schedule.ofList [(0, 3000)]

-- provenance: property (well-formedness of the parameter record)
theorem flat30_valid : TaxKernel.Schedule.wf flat30 = true := by decide
/-- ст. 224 п. 3, second paragraph: 15 % on dividends from Russian organisations. -/
def flat15 : Schedule := Schedule.ofList [(0, 1500)]

-- provenance: property (well-formedness of the parameter record)
theorem flat15_valid : TaxKernel.Schedule.wf flat15 = true := by decide

def out? (c : HouseholdLine) : Option Out :=
  let adults := ((c.raw.getObjValD TaxKernel.K.«adults».name).getArr?.toOption.getD #[]).toList
  if adults.isEmpty || !adults.all adultNonresident then none else
  let main := RuTax.taxOn flat30 (sumInts (c.adults.map fun a => a.wages + pos a.selfEmployment) + c.rentalIncome)
  let div := RuTax.taxOn flat15 c.dividends
  let gains := RuTax.taxOn flat30 c.capitalGains
  some (Out.make c "RU" "RUB" (main + div + gains)
    (detail := [Out.d "nonResidentTax30" main, Out.d "nonResidentDividendTax15" div, Out.d "nonResidentGainsTax30" gains])
    (unsupported := ["every adult non-resident: НК РФ ст. 224 п. 3 (30 %, dividends 15 %) and ст. 210 п. 4 (no deductions); the п. 3.1 categories taxed at the resident scale are not read",
      "interest and pensions ignored (as in the resident model)"]))

/-- The PIT line of a model, replaced by the non-resident computation when every adult is non-resident. -/
def wrapPit (pit : List String → HouseholdLine → Json) : List String → HouseholdLine → Json := fun args c =>
  match out? c with
  | some o => o.toJson
  | none => pit args c

end RuGlobal.NonResident
