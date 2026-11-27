import EsGlobal.Model
import TaxKernel.Global2

/-!
Spain, national ordinary employer contributions 2022–2024. 
Official source identity, dates, operative Spanish words and conditions:
global/household/nc1/ES_EMPLOYER/law_manifest.json and LAW.md.
PCM/244/2022 arts. 2–4 and 31, final provision 3: published 31 March 2022,
effective 1 April with «efectos desde el día 1 de enero de 2022».
https://www.boe.es/eli/es/o/2022/03/30/pcm244/dof/spa/html
SHA 2a12b10a664abe7f8083f1eaaab5cb77eb6105541fc184d11fb29dfed22bc963.
Art. 4(a): «23,60 por ciento será a cargo de la empresa»; art. 4(b):
«siendo las primas resultantes a cargo exclusivo de la empresa» (Ley 42/2006 DA 4).
Art. 31(2)(a)(1.º): «Contratación indefinida ... 5,5 por ciento será a cargo de la empresa»;
art. 31(2)(b): «0,20 por ciento, a cargo de la empresa»; art. 31(2)(c):
«0,60 por ciento será a cargo de la empresa». Ley 21/2021 DF 4 dates MEI from
«A partir de 2023»: https://www.boe.es/eli/es/l/2021/12/28/21/dof/spa/html,
29 December 2021 publication, SHA 5ad40d965dfe63e376428574e141edd23c06ae20d3f639eff63dd76700db891f.
PCM74/2023 arts1-4/31, final3: effective1Jan2023.
https://www.boe.es/eli/es/o/2023/01/30/pcm74/con/20230331
SHA c8d6a249716ba2ce46c75ee74df92737e6c70fa18f6cd4948c3dc415f0584e24.
PJC51/2024 arts1-4/31, final3: effective1Jan2024.
https://www.boe.es/eli/es/o/2024/01/29/pjc51/con/20240328
SHA83f23531f2ddb25d165f0a67f284ab9e43feb3d475d704172ae2fb14f92a9e67.
Bothart4(a): "23,60 por ciento ...a cargo de la empresa".
2023art4(c): "0,5 por ciento ...a cargo de la empresa" MEI;
2024art4(c): "0,58 por ciento ...a cargo de la empresa" MEI.
Bothart31(2)(a)(1): "5,5 por ciento ...a cargo de la empresa";
art31(2)(b): "0,20 por ciento, a cargo de la empresa" FOGASA;
art31(2)(c): "0,60 por ciento ...a cargo de la empresa" FP.
Law42/2006DA4,tableII(a)/Dos.Tercera/Tres:
https://www.boe.es/eli/es/l/2006/12/28/42/con/20211229
SHA57c87eb6469c3b497103fcac25790860016828ff0d2f1687ab358469d5acf734.
"Personal en trabajos exclusivos de oficina ...0,80 ...0,70 ...1,50".
Only office work, only at employer office premises, no activity risks;
TGSS tariff classification must be confirmed. No CNAE/title inference.

All positive ROOT flags listed in facts below are required. They declare
one private ordinary indefinite employment in the General Regime, fully
covered for twelve full months with constant final cash remuneration/base
including prorated extra payments, no overtime, excluded pay, incentives,
special system, suspension, foreign coverage or pension-age exemption.
Exactly one adult18-64, positive wages, monthly groups1-7 only. The final
common/professional bases coincide and are confirmed by the input facts.
Wages are twelve times a monthly amount in whole hundreds of euros:
all six percentage premiums are then exact in cents at every month.
This arithmetic scope excludes monthly-cent settlement ambiguity; annual
whole-euro conversion follows the existing global output interface.
The actual year's group minima and maximum are checked, not supplied from
another year. Out-of-range final bases are contradictory facts, not zero
liability; scope is incomplete with no amount. No floor or ceiling/profile is
inferred from an annual wage; other scopes remain unmodelled.

Modern 2025 and 2026 remain unchanged,
their own annual orders read separately; new office tariff is not carried
into2026, whose legislation changed. Historical PIT/other families remain
unread. No referee conventions or original-case facts are introduced.
-/

namespace EsGlobal.HistoricalEmployer
open TaxKernel TaxKernel.Global

def flag (g : CanonGlobal) (k : String) : Bool :=
  (g.raw.getObjValAs? Bool k).toOption.getD false

def facts : List String :=
  ["esEmployerMonthlyOfficeOrdinary", "esEmployerFinalMonthlyCashBase",
   "esEmployerSingleFullCalendarEmployment", "esFullYearFullTime",
   "esEmployerOfficeExclusive", "esEmployerOfficeOnlyAtPremises",
   "esEmployerOfficeNoActivityRisk", "esEmployerOfficeTariffConfirmed"]

def floorCents (y group : Nat) : Int :=
  if y == 2022 then
    if group == 1 then 162930 -- PCM/244/2022 art. 3: «1.629,30» euros/mes.
    else if group == 2 then 135120 -- PCM/244/2022 art. 3: «1.351,20» euros/mes.
    else if group == 3 then 117540 -- PCM/244/2022 art. 3: «1.175,40» euros/mes.
    else 116670 -- PCM/244/2022 art. 3: groups 4–7 «1.166,70» euros/mes.
  else if y == 2023 then
    if group == 1 then 175950 -- art3:"1.759,50" EUR/month2023.
    else if group == 2 then 145920 -- "1.459,20".
    else if group == 3 then 126930 -- "1.269,30".
    else 126000 -- groups4-7:"1.260,00".
  else
    if group == 1 then 184740 -- art3:"1.847,40" EUR/month2024.
    else if group == 2 then 153210 -- "1.532,10".
    else if group == 3 then 133290 -- "1.332,90".
    else 132300 -- groups4-7:"1.323,00".

def capCents (y : Nat) : Int :=
  if y == 2022 then 413940 -- PCM/244/2022 art. 2(1): «4.139,40 euros mensuales».
  else if y == 2023 then 449550 else 472050 -- art2(1):"4.495,50"2023;"4.720,50"2024.

def outside (y : Nat) (g : CanonGlobal) : Bool :=
  g.entity == .company || g.household.adults.length != 1 ||
  !(facts.all (flag g)) ||
  (g.raw.getObjValAs? Nat "esContributionGroup").toOption.isNone ||
  (g.raw.getObjValAs? Nat "esContributionGroup").toOption.getD 0 < 1 ||
  (g.raw.getObjValAs? Nat "esContributionGroup").toOption.getD 0 > 7 ||
  ["esEmployerTemporaryStandard", "esEmployerForeignCoverage", "esEmployerSpecialSystem",
   "esEmployerContributionIncentive", "esEmployerOvertime", "esEmployerPartialYear",
   "esEmployerVariableMonthlyBase", "esEmployerOtherEmployment", "esEmployerSuspension"].any (flag g) ||
  g.household.adults.any (fun a =>
    a.age < 18 || a.age >= 65 || a.wages <= 0 || a.wages % 1200 != 0 ||
    a.selfEmployment != 0 || a.pension != 0 ||
    a.wages * 100 < 12 * floorCents y ((g.raw.getObjValAs? Nat "esContributionGroup").toOption.getD 0) ||
    a.wages * 100 > 12 * capCents y)

def rates (y : Nat) : List (String × Int × String) :=
  [("Contingencias comunes (empresa)", 2360, "art4(a):23.60% employer"),
   ("Desempleo (empresa)", 550, "art31(2)(a)(1):5.50% ordinary indefinite employment"),
   ("Formacion profesional (empresa)", 60, "art31(2)(c):0.60% employer")] ++
  (if y == 2022 then [] else -- Ley 21/2021 DF 4: «A partir de 2023».
    [("MEI (empresa)", if y == 2023 then 50 else 58, "art4(c):0.50%2023/0.58%2024 employer")]) ++
  [("FOGASA (empresa)", 20, "art31(2)(b):0.20% employer"),
   ("Accidentes de trabajo y enfermedades profesionales (empresa)", 150,
    "art4(b),Law42/2006DA4tableII(a),Dos.Tercera/Tres:confirmed exclusively office premises/no activity risks;0.80%IT+0.70%IMS")]

def charges (y : Nat) (g : CanonGlobal) : List Charge :=
  if outside y g then [] else
  let order := if y == 2022 then "PCM/244/2022" else "PCM74/2023/PJC51/2024"
  g.household.adults.flatMap fun a =>
    (rates y).map fun (name, bp, provision) =>
      charge .sscEmployer name a.wages id (fun w => divR .down (bp * w) BP)
        (event := "adult 1") (level := .social) (bearer := .employer)
        (statute := s!"{y};{order};{provision};declared final twelve equal monthly cash bases;exact monthly cents;annual whole-EUR output")

def missing : String :=
  "2200 employer contributions: confirmed ordinary indefinite/full-year/final monthly base/group/office-tariff facts missing or outside profile (incomplete); no historical employer amount"

def family (y : Nat) : Family :=
  { name := "2200/3000 employer contributions", covers := [.sscEmployer],
    run := fun _ g _ => charges y g }

def plan (y : Nat) : YearPlan :=
  { year := y,
    families := fun n => if n == "2200/3000 employer contributions" then .replace [family y] else .unknown,
    keepUnsupported := false,
    unsupported := fun _ g => if outside y g then [missing] else [],
    notes := [s!"{y}: {if y == 2022 then "five" else "six"} ordinary employer components from dated primary orders/office tariff;final full-calendar monthly cash-base facts required;historical PIT/other families unread"] }

def dated (d : DatedModel) : DatedModel :=
  { d with
    years := d.years ++ ([2022,2023,2024].map fun y => EsGlobal.model.forYear (plan y)) }

end EsGlobal.HistoricalEmployer
