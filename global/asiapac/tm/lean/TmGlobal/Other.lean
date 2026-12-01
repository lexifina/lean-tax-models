import TmGlobal.Pit

/-!
# Turkmenistan 2025: other taxes and cited absences (P7)

Generated from the R3 registry for every P3-P7 heading that no other family file models, cites or
lists: a cited absence where the registry records the tax as not levied, a C entry (not modelled) where it is levied.
The resident-fee filter is generated
The simplified-regime warning is generated
-/

/-! Simplified-regime warning generated from owners/TM/work/Other_warning.template.lean by owners/TM/generate_simplified_warning.py. -/
/-! Territorial-fee coverage warning generated from owners/TM/work/Other_fee_coverage.template.lean by owners/TM/generate_fee_coverage_warning.py. -/
namespace TmGlobal.Other
open TaxKernel TaxKernel.Global Lean

/-- 6000 target fee for the improvement of towns and villages (Tax Code arts. 207-208, last worded by the Law of 1.12.2018;
errata "tm 6, gaps", A, unchanged 2025-26): "для других физических лиц - 5 манатов в месяц", payable by
resident individuals working under an employment contract (art. 207 (1) a), withheld by the employer (art. 209 (2)).
TMT 60 a year per adult with wages; (TM 2025-FIX-B17). -/
def feeMonthly : Int := 5

/-- Tax Code art. 208 (tab corprate, 1 Dec 2026): legal persons other than those art. 208 names pay 1.5 % of the profit
taken for the profit tax, before the art. 170 reliefs. -/
def feeCompanyPermille : Int := 15

def targetFee : Family :=
  { name := "6000 target fee for improvement of towns and villages (Tax Code arts. 207-208)", covers := [.other],
    run := fun _ g _ =>
      if g.entity == .company then
        (if g.company.flags.contains "tmCentralBank" then [] else
          let p := pos (g.company.profit + g.company.addBacks - g.company.exemptIncome)
          if p ≤ 0 then [] else
          [charge .other "Целевой сбор на обустройство территории (юридические лица)" p id (fun b => b * feeCompanyPermille / 1000)
            (event := "year") (level := .local)
            (statute := "Налоговый кодекс ст. 207 ч. 1 г), ст. 208: для других юридических лиц 1,5 % от суммы прибыли, принимаемой для исчисления налога на прибыль (до льгот ст. 170); prg.kz consolidation as of 12.04.2025 (tab corprate)")])
      else
      (g.household.adults.zipIdx.filter fun (a, i) => a.wages > 0 &&
        boolField ((arrField g.household.raw "adults")[i]?.getD Json.null) "taxResident" true).map fun (a, i) =>
        charge .other "Целевой сбор на обустройство территории городов, поселков и сельских населенных пунктов" a.wages (fun w => pos w)
          (fun _ => 12 * feeMonthly) (event := s!"adult {i + 1}")
          (statute := "Налоговый кодекс ст. 207 п. 1 а), ст. 208 (5 манатов в месяц для других физических лиц), ст. 209 п. 2 (удерживает налоговый агент)") }

#guard 12 * feeMonthly == 60
#guard ((targetFee.run [] { id := "x", household := { id := "x" }, entity := .company, company := { profit := 3500000, turnover := 35000000 } } []).map (·.due)) == [52500]

def families : List Family := [targetFee]

def absent : List Absent :=
  [{ oecd := .payroll, why := "Payroll taxes: not levied in 2025 (R3 registry, registry/ASIA_PACIFIC.json: none); no statute text read for the negative" },
   { oecd := .wealth, why := "Net wealth tax: not levied in 2025 (R3 registry, registry/ASIA_PACIFIC.json: none); no statute text read for the negative" },
   { oecd := .estate, why := "Inheritance, estate and gift taxes: not levied in 2025 (R3 registry, registry/ASIA_PACIFIC.json: none); no statute text read for the negative" }]

def notes : List String := ["TM P7: 3 cited absences, 4 levied taxes not modelled; TM 2025-FIX-B17: target fee on employed individuals modelled"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company || !(g.household.adults.any (·.wages > 0)) then [] else
    ["fee on owners of motor vehicles (Tax Code arts. 220-226, multiples of the base amount per vehicle) not computed: the base amount for taxes and fees is set outside the Code and was not reached; fee of individual entrepreneurs (0,3 % of gross receipts, art. 208) and of legal persons (1,5 % of profit) not computed"]) ++
  (if g.entity != .company && g.household.adults.zipIdx.any (fun (_, i) =>
      boolField ((arrField g.household.raw "adults")[i]?.getD Json.null) "simplifiedRegime") then
    ["simplified self-employment tax is not computed; mixed simplified and ordinary business income cannot be separated"] else []) ++
  (if g.entity == .company && !(g.company.flags.contains "tmCentralBank") then
    ["6000 territorial-improvement fee for legal persons at 1.5 % of the taxable profit (art. 208, other legal persons); the categories art. 208 sets apart are not distinguished"] else []) ++
  (if g.entity != .company && g.household.adults.zipIdx.any (fun (a, i) =>
      a.selfEmployment != 0 || boolField ((arrField g.household.raw "adults")[i]?.getD Json.null) "simplifiedRegime") then
    ["6000 territorial-improvement fee for individual entrepreneurs not computed (incomplete); gross sales, activity months and exemptions required"] else [])

#guard absent.length == 3

end TmGlobal.Other
