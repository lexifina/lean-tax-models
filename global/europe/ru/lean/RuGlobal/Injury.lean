import TaxKernel.Global2

/-! Federal occupational-risk contributions. Generated
legal conditions
179-FZ art1 (22.12.2005), extended to2025 by352-FZ art1/3 and to2026 by434-FZ art1/3.
Official source URLs and hashes are recorded beside the generator input.
125-FZ art.5(1) and art.20.1 charge ordinary employment wages without an election.
The caller supplies the established risk class. No class is inferred from wages.
Unrepresented exclusions, relief and insurer rate adjustments are disclosed. -/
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

-- 179-ФЗ ст.1: use the supplied occupational risk class; do not infer it from wages.
def mentioned (g : CanonGlobal) : Bool :=
  let nested := g.raw.getObjValD (if g.entity == .company then "company" else "household")
  (g.raw.getObjVal? "ruInjuryRiskClass").toOption.isSome ||
  ((nested.getObjVal? "ruInjuryRiskClass").toOption.isSome &&
    nested.getObjValD "ruInjuryRiskClass" != Lean.toJson (0 : Int)) ||
  (g.entity != .company && (nested.getObjVal? "ruOccupationalRiskClass").toOption.isSome &&
    nested.getObjValD "ruOccupationalRiskClass" != Lean.toJson (0 : Int))

def rate (g : CanonGlobal) : Option Int :=
  let record := g.raw.getObjValD (if g.entity == .company then "company" else "household")
  let root := intField g.raw "ruInjuryRiskClass" 0
  let nested := intField record "ruInjuryRiskClass" 0
  let occupational := if g.entity == .company then 0 else intField record "ruOccupationalRiskClass" 0
  let cls := if root != 0 then root else if nested != 0 then nested else occupational
  let occupationalValid := if g.entity == .company then true else
    match record.getObjValD "ruOccupationalRiskClass" with
    | .null => true
    | .num n => n.mantissa == occupational * ((10 : Int) ^ n.exponent)
    | _ => false
  if !occupationalValid || (root != 0 && nested != 0 && root != nested) ||
     (occupational != 0 && cls != occupational) then none
  else if 1 ≤ cls && cls ≤ 32 then rates[(cls - 1).toNat]? else none

-- 125-ФЗ ст.20.1(1), 179-ФЗ ст.1: «по классам профессионального риска».
-- Kernel's per-adult employerRiskClass supplies that fact, not a default class.
-- Same tariff schedule applies in 2025 (352-ФЗ ст.1/3) and 2026 (434-ФЗ ст.1/3).
-- Preserve this manual input binding when regenerating the tariff table.
def adultRecord (g : CanonGlobal) (i : Nat) : Lean.Json :=
  let entries := (g.household.raw.getObjValD "adults").getArr?.toOption.getD #[]
  match entries[i]? with
  | some a => a
  | none => .null

def adultMentioned (g : CanonGlobal) (i : Nat) : Bool :=
  match (adultRecord g i).getObjValD "employerRiskClass" with
  | .null => false
  | .num n => n.mantissa != 0
  | _ => true

def rateForAdult (g : CanonGlobal) (i : Nat) : Option Int :=
  if !adultMentioned g i then rate g else
  let a := adultRecord g i
  let cls := intField a "employerRiskClass" 0
  -- Require an integral class value, independent of JSON number formatting.
  let exact := match a.getObjValD "employerRiskClass" with
    | .num n => n.mantissa == cls * ((10 : Int) ^ n.exponent)
    | _ => false
  if !exact || cls < 1 || 32 < cls then none
  else
    match rates[(cls - 1).toNat]? with
    | none => none
    | some r =>
      match rate g with
      | some old => if old == r then some r else none
      | none => if mentioned g then none else some r

def inYear (g : CanonGlobal) : Bool := g.year == 2025 || g.year == 2026

def statute (g : CanonGlobal) : String :=
  "179-ФЗ от 22.12.2005 ст. 1; " ++
  (if g.year == 2025 then "352-ФЗ от 26.10.2024 ст. 1, 3 (2025)" else "434-ФЗ от 28.11.2025 ст. 1, 3 (2026)") ++
  "; 125-ФЗ ст. 5(1), 20.1, 22; ordinary employment wages and established occupational risk class"

def charges (g : CanonGlobal) : List Charge :=
  if !inYear g then [] else
  let make (r : Int) (w : Int) (ev : String) (b : Bearer) : Charge :=
    charge .sscEmployer "Страхование от несчастных случаев и профессиональных заболеваний" w id (fun x => x * r / 10000) (event := ev) (level := .social) (bearer := b) (statute := statute g)
  if g.entity == .company then
    match rate g with
    | none => []
    | some r => if g.company.payroll ≤ 0 then [] else [make r g.company.payroll "payroll" .entity]
  else
    (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
      match rateForAdult g i with
      | none => []
      | some r => [make r a.wages s!"adult {i + 1}" .employer]

def family : Family :=
  { name := "2200 Страхование от несчастных случаев и профессиональных заболеваний",
    covers := [.sscEmployer], run := fun _ g _ => charges g }

def model (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families ++ [family]
    unsupported := fun args g =>
      let notes := m.unsupported args g
      let signalled := mentioned g || g.household.adults.zipIdx.any (fun (_, i) => adultMentioned g i)
      if !signalled then notes else
      let incomplete := if g.entity == .company then (rate g).isNone else
        (mentioned g && (rate g).isNone) ||
        g.household.adults.zipIdx.any (fun (a, i) =>
          (0 < a.wages || adultMentioned g i) && (rateForAdult g i).isNone)
      if !inYear g || incomplete then
        notes ++ ["2200 injury contribution: a supported year and consistent established ruInjuryRiskClass, household ruOccupationalRiskClass, or each paid adult's employerRiskClass in 1..32 are required (incomplete)"]
      else
        (notes.map (fun (s : String) => s.replace "and the accident insurance contribution (125-ФЗ) not modelled" "not modelled")) ++
        ["2200 injury contribution: the stated risk class is used; wages/payroll treated as ordinary employment remuneration under 125-ФЗ art.20.1; art.20.2 excluded payments, disability/entity relief, insurer discounts/surcharges and automated simplified-regime fixed assessment are not modelled"] }

def dated (d : DatedModel) : DatedModel :=
  { d with base := model d.base, years := d.years.map model }

end RuGlobal.Injury
