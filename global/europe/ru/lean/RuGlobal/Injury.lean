import TaxKernel.Global2

/-! Federal occupational-risk contributions. Generated
legal conditions
179-FZ art1 (22.12.2005), extended to2025 by352-FZ art1/3 and to2026 by434-FZ art1/3.
Official source URLs and hashes are recorded beside the generator input.
ruInjuryStandardAssessment is the final qualification that reported wages/payroll
are fully insured ordinary assessable payments, without relief, discount or surcharge.
The caller supplies the established risk class. No class is inferred from wages. -/
namespace RuGlobal.Injury
open TaxKernel TaxKernel.Global

def rates : List Int :=
  [    20 /- I класс профессионального риска: 0,2 (%); 179-ФЗ ст.1 -/,
    30 /- II класс профессионального риска: 0,3 (%); 179-ФЗ ст.1 -/,
    40 /- III класс профессионального риска: 0,4 (%); 179-ФЗ ст.1 -/,
    50 /- IV класс профессионального риска: 0,5 (%); 179-ФЗ ст.1 -/,
    60 /- V класс профессионального риска: 0,6 (%); 179-ФЗ ст.1 -/,
    70 /- VI класс профессионального риска: 0,7 (%); 179-ФЗ ст.1 -/,
    80 /- VII класс профессионального риска: 0,8 (%); 179-ФЗ ст.1 -/,
    90 /- VIII класс профессионального риска: 0,9 (%); 179-ФЗ ст.1 -/,
    100 /- IX класс профессионального риска: 1,0 (%); 179-ФЗ ст.1 -/,
    110 /- X класс профессионального риска: 1,1 (%); 179-ФЗ ст.1 -/,
    120 /- XI класс профессионального риска: 1,2 (%); 179-ФЗ ст.1 -/,
    130 /- XII класс профессионального риска: 1,3 (%); 179-ФЗ ст.1 -/,
    140 /- XIII класс профессионального риска: 1,4 (%); 179-ФЗ ст.1 -/,
    150 /- XIV класс профессионального риска: 1,5 (%); 179-ФЗ ст.1 -/,
    170 /- XV класс профессионального риска: 1,7 (%); 179-ФЗ ст.1 -/,
    190 /- XVI класс профессионального риска: 1,9 (%); 179-ФЗ ст.1 -/,
    210 /- XVII класс профессионального риска: 2,1 (%); 179-ФЗ ст.1 -/,
    230 /- XVIII класс профессионального риска: 2,3 (%); 179-ФЗ ст.1 -/,
    250 /- XIX класс профессионального риска: 2,5 (%); 179-ФЗ ст.1 -/,
    280 /- XX класс профессионального риска: 2,8 (%); 179-ФЗ ст.1 -/,
    310 /- XXI класс профессионального риска: 3,1 (%); 179-ФЗ ст.1 -/,
    340 /- XXII класс профессионального риска: 3,4 (%); 179-ФЗ ст.1 -/,
    370 /- XXIII класс профессионального риска: 3,7 (%); 179-ФЗ ст.1 -/,
    410 /- XXIV класс профессионального риска: 4,1 (%); 179-ФЗ ст.1 -/,
    450 /- XXV класс профессионального риска: 4,5 (%); 179-ФЗ ст.1 -/,
    500 /- XXVI класс профессионального риска: 5,0 (%); 179-ФЗ ст.1 -/,
    550 /- XXVII класс профессионального риска: 5,5 (%); 179-ФЗ ст.1 -/,
    610 /- XXVIII класс профессионального риска: 6,1 (%); 179-ФЗ ст.1 -/,
    670 /- XXIX класс профессионального риска: 6,7 (%); 179-ФЗ ст.1 -/,
    740 /- XXX класс профессионального риска: 7,4 (%); 179-ФЗ ст.1 -/,
    810 /- XXXI класс профессионального риска: 8,1 (%); 179-ФЗ ст.1 -/,
    850 /- XXXII класс профессионального риска: 8,5 (%); 179-ФЗ ст.1 -/]

def confirmed (g : CanonGlobal) : Bool :=
  (g.raw.getObjValAs? Bool "ruInjuryStandardAssessment").toOption.getD false

def rate (g : CanonGlobal) : Option Int :=
  let cls := intField g.raw "ruInjuryRiskClass" 0
  if 1 ≤ cls && cls ≤ 32 then rates[(cls - 1).toNat]? else none

def inYear (g : CanonGlobal) : Bool := g.year == 2025 || g.year == 2026

def statute (g : CanonGlobal) : String :=
  "179-ФЗ от 22.12.2005 ст. 1; " ++
  (if g.year == 2025 then "352-ФЗ от 26.10.2024 ст. 1, 3 (2025)" else "434-ФЗ от 28.11.2025 ст. 1, 3 (2026)") ++
  "; caller-confirmed ordinary insured assessment and occupational risk class; no relief or rate adjustment"

def charges (g : CanonGlobal) : List Charge :=
  if !confirmed g || !inYear g then [] else
  match rate g with
  | none => []
  | some r =>
    let make (w : Int) (ev : String) (b : Bearer) : Charge :=
      charge .sscEmployer "Страхование от несчастных случаев и профессиональных заболеваний" w id (fun x => x * r / 10000) (event := ev) (level := .social) (bearer := b) (statute := statute g)
    if g.entity == .company then
      if g.company.payroll ≤ 0 then [] else [make g.company.payroll "payroll" .entity]
    else
      (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).map (fun (a, i) => make a.wages s!"adult {i + 1}" .employer)

def family : Family :=
  { name := "2200 Страхование от несчастных случаев и профессиональных заболеваний",
    covers := [.sscEmployer], run := fun _ g _ => charges g }

def model (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families ++ [family]
    unsupported := fun args g =>
      let notes := m.unsupported args g
      if !confirmed g then notes else
      if !inYear g || (rate g).isNone then
        notes ++ ["2200 injury contribution: a supported year and established ruInjuryRiskClass in 1..32 are required (incomplete)"]
      else notes.map (fun s => s.replace "and the accident insurance contribution (125-ФЗ) not modelled" "not modelled") }

def dated (d : DatedModel) : DatedModel :=
  { d with base := model d.base, years := d.years.map model }

end RuGlobal.Injury
