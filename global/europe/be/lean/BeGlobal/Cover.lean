import BeGlobal.Y2026.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Belgium: full unemployment benefit, an optional input on top of the released model (2025 and 2026 keys)

Without `unemploymentBenefitClaim` the PIT line and every family are the released ones. With a
payable claim, the PIT line is computed on the combined replacement income and the benefit is reported. Statute: arrêté royal du 25 novembre 1991 portant réglementation du chômage, arts. 111-116 (daily amount: 65 %
of the lost daily wage in months 1-6, 60 % in months 7-12, between the minimum and maximum of each phase and
category: cohabitant with family charge, isolated, cohabitant; then a flat amount), as amended by the law of
18 July 2025 (Moniteur 29 July 2025): for rights opened from 1 March 2026 the benefit lasts 12 months plus one month
for each 104 days (4 months) of prior work, at most 24 months in all, and ends. Amounts: ONEM barèmes valid from
1 September 2026 (new regulation), applied in both keys; under the 2025 key the right does not end (rule before
1 March 2026). Six benefit days a week (26 a month); no benefit for a month with full-time work. The benefit is taxable
replacement income (CIR 92 arts. 31-34); here taxed as replacement income through the 1.x PIT's pension field.
-/

namespace BeGlobal.Cover
open TaxKernel TaxKernel.Global Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok Json.null => false | .ok _ => true | .error _ => false
def num (j : Json) (k : String) : Int := intField j k
def str (j : Json) (k : String) : String := strField j k
def arr (j : Json) (k : String) : List Json := (arrField j k).toList
def setI (j : Json) (k : String) (v : Int) : Json := j.setObjVal! k (toJson v)
def addI (j : Json) (k : String) (d : Int) : Json := if d == 0 then j else setI j k (num j k + d)
def mapAdults (h : Json) (f : Nat → Json → Json) : Json :=
  h.setObjVal! TaxKernel.K.«adults».name (Json.arr (((TaxKernel.K.«adults».arr h).toList).zipIdx.map (fun (a, i) => f i a)).toArray)
abbrev Line := List String → Json → Json
def lineOf (m : GlobalModel) : Line := fun args j => match parseCanon j with | .ok c => m.pit args c | .error _ => Json.null
def pence (j : Json) (k : String) : Int :=
  match j.getObjVal? k with
  | .ok (.num n) => let d : Int := (10 : Int) ^ n.exponent; (2 * n.mantissa * 100 + d) / (2 * d)
  | _ => 0

structure Yr where
  y : Nat

/-- (minimum, maximum) daily amount in cents by category and month of unemployment (ONEM, 1.9.2026). -/
def band (cat : String) (m : Int) : Int × Int :=
  let ph : Nat := if m ≤ 3 then 0 else if m ≤ 6 then 1 else if m ≤ 12 then 2 else 3
  let row : List (Int × Int) :=
    if cat == "family" then [(7809, 10819), (7809, 9410), (7099, 7681), (7099, 7099)]
    else if cat == "isolated" then [(6329, 10819), (6329, 9410), (5753, 7681), (5753, 5753)]
    else [(6092, 10819), (5623, 9410), (5112, 7681), (2985, 2985)]
  row.getD ph (0, 0)

/-- Daily amount (cents) in month `m` of unemployment. -/
def daily (cat : String) (wageDay : Int) (m : Int) : Int :=
  let (lo, hi) := band cat m
  let pct : Int := if m ≤ 6 then 6500 else 6000
  if m > 12 then lo else max lo (min hi (wageDay * 100 * pct / 10000))

/-- Months of entitlement under the 2026 rule: 12 + one per 4 months worked, at most 24. -/
def lastMonth (a : Json) : Int := min 24 (12 + pos (TaxKernel.K.«workHistoryMonths».int a) / 4)

/-- Benefit for the year (cents): the twelve months from `unemploymentMonth`, months worked full time excluded.
AR 25.11.1991 arts. 44-45 and 48; ONEM: «Pendant l’activité indépendante exercée à titre principal,
vous n’avez pas droit aux allocations de chômage». An ordinary current-year independent-work amount
without a qualifying end before the claim does not establish unemployment entitlement.
`unemploymentIndependentWorkPrincipalContinuing` is an input flag for the legally decisive
principal-work condition. The separate rules for authorized accessory work and its income
offset are outside this profile.
Official ONEM page, updated 25-03-2025, archived 11-10-2025,
SHA256 cb2f959eb04316cdfedaf058e2ce974e08096b04573bb0d573c3113368173cd6;
ONEM update 01-09-2026 at the same official URL, SHA256 d5c0ac60334585af7f7882ea60587de97a07a22829ccb322964af63e0a09c236.
AR 25.11.1991 art. 64, al. 1: «Le chômeur ne peut plus bénéficier des allocations à partir
 du premier jour du mois civil qui suit ... celui de son 65ème anniversaire, s'il est né au plus
 tard le 31 décembre 1959». The full-year conservative age bounds below cover that cohort in
 2025 and 2026; birth-month cases and the art. 64 exceptions need explicit facts.
 Official Justel consolidation updated 14-10-2026:
 https://www.ejustice.just.fgov.be/eli/arrete/1991/11/25/1991013192/justel
 SHA256 0f9fc139ba00050fa5b6bccfc788f04b4719c6ddc521e62b06e87317fef01050. -/
-- Official 2025 archive URL: https://www.onem.be/citoyens/chomage-complet/pouvez-vous-travailler-pendant-le-chomage-/pouvez-vous-exercer-une-activite-pendant-votre-chomage-complet
def yearly (Y : Yr) (a : Json) : Int :=
  let fullYearAgeCutoff := (Y.y == 2025 && TaxKernel.K.«age».int a ≥ 66) || (Y.y == 2026 && TaxKernel.K.«age».int a ≥ 67)
  -- AR 25.11.1991 arts. 44-45: «privé de travail et de rémunération»;
  -- own-account commercial activity and remunerated work for a third party count as work.
  -- Annual wage/business inputs alone cannot establish a separate unemployment spell
  -- or the conditions for approved accessory/part-time concurrent benefits, including
  -- the art. 131bis income guarantee; those profiles require period and authorization facts.
  -- Official Justel consolidation updated 14-10-2026:
  -- https://www.ejustice.just.fgov.be/eli/arrete/1991/11/25/1991013192/justel
  -- SHA256 0f9fc139ba00050fa5b6bccfc788f04b4719c6ddc521e62b06e87317fef01050.
  -- AR 25.11.1991 art. 65 §1: «Le chômeur qui peut prétendre à une
  -- pension complète ne peut bénéficier des allocations.» This confirmed
  -- entitlement bars benefits independently of age in income 2025 and 2026.
  -- Art. 65 §2 treats incomplete/survivor pensions separately under art. 130;
  -- the generic pension amount alone cannot classify that entitlement.
  -- Official Justel, updated 14-10-2026, URL/SHA256 cited above.
  if !TaxKernel.K.«unemploymentBenefitClaim».bool a ||
      TaxKernel.K.«wages».int a > 0 || TaxKernel.K.«selfEmployment».int a > 0 ||
      TaxKernel.K.«unemploymentIndependentWorkPrincipalContinuing».bool a ||
      TaxKernel.K.«unemploymentCompleteOldAgePensionConfirmed».bool a ||
      (fullYearAgeCutoff && !TaxKernel.K.«unemploymentAgeLimitExceptionQualified».bool a) then 0 else
  let start := max 1 (TaxKernel.K.«unemploymentMonth».int a)
  let months := pos (12 - pos (TaxKernel.K.«monthsWorkedFullTime».int a))
  let limited := Y.y ≥ 2026 && !TaxKernel.K.«pre2026UnemploymentRule».bool a
  isum ((List.range months.toNat).map (fun (k : Nat) =>
    let m := start + (k : Int)
    if limited && m > lastMonth a then 0 else 26 * daily (TaxKernel.K.«unemploymentCategory».str a) (TaxKernel.K.«previousDailyWage».int a) m))

def withBenefits (Y : Yr) (base : Line) (args : List String) (pj : Json) (h : Json) : Json :=
  let as := (TaxKernel.K.«adults».arr h).toList
  let xs := as.zipIdx.filter (fun (a, _) => yearly Y a > 0)
  if xs.isEmpty then pj else
  let v := isum (xs.map (fun (a, _) => yearly Y a))
  let h' := mapAdults h (fun i a =>
    if xs.any (fun (_, k) => k == i) then TaxKernel.K.«pension».addInt a (yearly Y a / 100) else a)
  -- CIR 92 art. 147, al. 1, 1° and 7° (income 2025): «une réduction de base de
  -- 1.148,93 euros ... et une réduction additionnelle de 236,38 euros» for both
  -- pension/replacement income and unemployment; 2° and 8° allocate those amounts
  -- by their respective shares of net income. The 2025 combined credit is the same
  -- sum because both sources use identical statutory amounts. Income 2026 uses its
  -- own PIT year key; the distinct unemployment reduction remains a model limit.
  -- Official Fisconet art. 147 historical text, 2022 version applicable in 2025:
  -- https://www.minfin.fgov.be/myminfin-rest/fisconetPlus/public/document/3be0dbf1-e10f-479b-a336-078292dcbc0e
  -- SHA256 a6ab64292cde72b4f93b357159dc768fa5e1fdc7b0de6adc8996a73ee44ba9d0.
  let combined := base args h'
  ((combined.setObjVal! TaxKernel.K.«benefits».name
      (Json.num { mantissa := pence combined "benefits" + v, exponent := 2 })).setObjVal! TaxKernel.K.«benefitsAdded».name
      (Json.mkObj [("unemploymentBenefit", Json.num { mantissa := v, exponent := 2 }),
                   ("statute", Json.str "AR 25.11.1991 arts. 44-48, 111-116; loi du 18 juillet 2025 (limitation in time from 1.3.2026); ONEM barèmes 1.9.2026")]))

def wrap (Y : Yr) (m : GlobalModel) : GlobalModel :=
  { m with pit := fun args c => withBenefits Y (lineOf m) args (m.pit args c) c.raw }

def y25 : Yr := { y := 2025 }
def y26 : Yr := { y := 2026 }
def model25 : GlobalModel := wrap y25 BeGlobal.model
def model26 : GlobalModel := wrap y26 BeGlobal.Y2026.model
def dated : DatedModel := { base := model25, years := [model26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard daily "isolated" 200 1 == 10819
#guard daily "isolated" 120 1 == 7800
#guard daily "isolated" 120 8 == 7200
#guard daily "cohabitant" 200 14 == 2985
#guard lastMonth (Json.mkObj [("workHistoryMonths", toJson (20 : Int))]) == 17

end BeGlobal.Cover
