import DzGlobal.Sub
import DzGlobal.Model
import DzGlobal.Y2026.Vehicles
import DzGlobal.Y2026.Req80WhtSurcharge
import TaxKernel.Global2.Benefits
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Algeria: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/dz.json` (Loi de finances 2026). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/dz_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unchanged (B) |
| 5111 TVA, 1200 IBS, 4400 mutations | unchanged (LF 2026 read) |
| 4200 wealth | kept; gift and inheritance C |
| 1100 gains, 4100, 5200 | unknown |
-/

namespace DzGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 الرسم على القيمة المضافة" =>
    .same "LF 2026 art. 53 rewrites the CTCA art. 23 list (9 %); rates 19 % / 9 % unchanged; item scope not compared with the model's reduced list (B)"
  | "1200 الضريبة على أرباح الشركات" =>
    .same "CIDTA arts. 150-1 (IBS 19 / 23 / 26 %), 150-2 & 154 (5 % libératoire on domestic intercorporate dividends) and 172-173 (fixed-asset share-gain 70 % / 35 % inclusion) not amended by LF 2026 (Loi 25-17, JO 88 of 31.12.2025: arts 140, 153 ter, 156 bis, 161, 169, 192 only); no LFC 2026 found (A)"
  | "4400 droits d'enregistrement (mutations immobilières)" =>
    .same "code de l'enregistrement art. 252 (5 %) kept by LF 2026 art. 40, which adds 2.5 % on promises of sale and their deeds (not modelled) (B)"
  | "4200-4300 الضريبة على الثروة، رسوم الهبة والتركة" =>
    .same "impôt sur la fortune: LF 2026 art. 23 changes only filing and payment (art. 281 undecies), rates kept (B); droits de donation et de succession: CENR arts. 37, 231, 236 not touched by LF 2026 (Loi 25-17, JO 88 of 31.12.2025, amends CENR 120-128, 213, 213 ter, 225, 252, 258, 266 only); no LFC 2026 found (reviewer M, A)"
  | "4100 الرسم العقاري على الملكيات المبنية (taxe foncière)" =>
    .same "CIDTA arts. 248, 254, 256, 257, 261 (taxe foncière on built property) not touched by LF 2026 (Loi 25-17 du 14.12.2025, JO 88 of 31.12.2025: in this chapter it amends only art. 261-m, notaries' extracts); no LFC 2026 found (reviewer M, A)"
  | "5200 قسيمة السيارات" => .replace [DzGlobal.Y2026.Vehicles.vehicles26]
  | "2200 CNAS employer contribution" =>
    .same "décret exécutif 94-187 art. 2 as last rewritten by décret exécutif 15-236 (JO n° 49 du 16.9.2015): employer 25 % + 0,5 % fonds des œuvres sociales; a decree, not touched by the LF 2026 (Loi 25-17); no amending decree for 2026 known, JORADP 2026 not searched (f33, B)"
  | "1100 الضريبة على الدخل الإجمالي: فوائض القيمة" =>
    .same "LF 2026 (Loi 25-17 du 14.12.2025, JO 88 of 31.12.2025) art. 11 restates CIDTA art. 104-5 (15 % final on property and share gains, 50 % less for the sole main home) and art. 104-II-4-b (10 % creditable withholding on interest; 1 % final <= 50,000 DA on household savings) sans changement, and reduces art. 104-II-4-a resident dividends from 15 % to 10 % libératoire (applied on the 2026 key in DzGlobal.MF); LF 2026 art. 9 adds a 40 % deemed cost in art. 78 only when acquisition price cannot be determined (A)"
  | "6000 taxe de publicité foncière (art. 353-2)" =>
    .same "code de l'enregistrement arts. 353-1, 353-2 1) (1 % of the declared value) not among the CENR articles amended by LF 2026 (Loi 25-17: 120-128, 213, 213 ter, 225, 252, 258, 266) (B)"
  | _ => .unknown

/-- Read2026 LF54/56 expressly retain beer, unleaded and diesel tariffs; other declared classes carry. -/
def exciseCharges26 (g : CanonGlobal) : List Charge :=
  (consumptionX g).filterMap fun (s, x) =>
    if s.quantity <= 0 then none else
    let rate : Option Int :=
      if s.good == .beer && s.abvBp > 0 && s.abvBp <= 10000 then
        some (if s.abvBp <= 500 then 4368 else 5560)
      else if s.good == .petrol && ([DzGlobal.DzSub.unstated, DzGlobal.DzSub.«standard», DzGlobal.DzSub.«regular», DzGlobal.DzSub.«unleaded», DzGlobal.DzSub.«premium», DzGlobal.DzSub.«exportFuel»].contains (DzGlobal.DzSub.ofText x.sub)) then
        some (if DzGlobal.DzSub.ofText x.sub == DzGlobal.DzSub.«exportFuel» then 0 else if DzGlobal.DzSub.ofText x.sub == DzGlobal.DzSub.«premium» then 1600 else 1700)
      else if s.good == .diesel && ([DzGlobal.DzSub.unstated, DzGlobal.DzSub.«standard», DzGlobal.DzSub.«exportFuel»].contains (DzGlobal.DzSub.ofText x.sub)) then
        some (if DzGlobal.DzSub.ofText x.sub == DzGlobal.DzSub.«exportFuel» then 0 else 900)
      else none
    let readScope := s.good == .beer ||
      (s.good == .petrol && ([DzGlobal.DzSub.unstated, DzGlobal.DzSub.«standard», DzGlobal.DzSub.«unleaded»].contains (DzGlobal.DzSub.ofText x.sub))) ||
      (s.good == .diesel && ([DzGlobal.DzSub.unstated, DzGlobal.DzSub.«standard»].contains (DzGlobal.DzSub.ofText x.sub)))
    rate.map fun n =>
      charge .excise (if s.good == .beer then "Taxe interieure de consommation" else "Taxe sur les produits petroliers")
        s.quantity id (fun q => divR .down (q * n) 100000)
        (event := "release for consumption") (bearer := .consumer)
        (statute := if readScope then
          "LF2026 Loi25-17 art54 CTCA25 beer andart56 CTCA28bis unleaded/diesel rates expresslyunchanged, officialJORADP88pp42-43 read2026-11-26. BaseDGI2025CTCAimagespp17/21 read:beer<=5%4368/above5%5560,unleaded1700,diesel900DZD/hl. Defaultpetrol representsunleaded. Other2026amendments/reliefs unverified."
          else "2025CTCAquantityrate anddeclaredpremium/regular/exportfacts carried forward, 2026 unverified; theseadditionalclasses/reliefs notrestatedinreadLF2026art54/56.")

def retainedExcise26 : Family :=
  { name := "5121 beer and fuel duties 2026", covers := [.excise],
    run := fun _ g _ => exciseCharges26 g }

def retainedExciseNotes26 (g : CanonGlobal) : List String :=
  if g.consumption.any (fun s => s.good == .beer || s.good == .petrol || s.good == .diesel) then
    ["2026beer/unleaded/diesel tariffs read inLF2026art54/56, withDGI2025imagebase; defaultpetrol representsunleaded. Premium/regular/exportfacts carried forward, 2026 unverified; unknownclasses,reliefs andlater2026amendments unread."] else []

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "LF 2026 (Loi 25-17, JO 88 of 31.12.2025) leaves CIDTA art. 73 untouched and art. 11 restates art. 104 I (barème) and II-1 to 3 sans changement (A); employee CNAS 9 % carried from décret exécutif 15-236 art. 1 (post-2015 decrees not searched, B)",
    families := familyYear,
    extra := [retainedExcise26, DzGlobal.Y2026.Req80WhtSurcharge.whtSurcharge26],
    absent := [],
    notes := ["Algeria 2026: kernel 2.10.0 dated model; family statuses in DzGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun _ g => retainedExciseNotes26 g ++ DzGlobal.Y2026.Vehicles.unsupported26 g ++ DzGlobal.Y2026.Req80WhtSurcharge.whtUnsupported26 g ++ DzGlobal.capitalUnsupported g ++ DzGlobal.socialUnsupported g }

/-- Check whether an adult JSON object indicates a resident (default true when unstated). -/
private def adultResident26 (hh : Lean.Json) (i : Nat) : Bool :=
  let a := (TaxKernel.K.«adults».arr hh).toList.getD i Lean.Json.null
  TaxKernel.K.«resident».bool a true && TaxKernel.K.«taxResident».bool a true && !(TaxKernel.K.«nonResident».bool a false)

/-- Check whether the household entity itself is resident (default true when unstated). -/
private def householdResident26 (g : CanonGlobal) : Bool :=
  TaxKernel.K.«resident».bool g.raw true && !(TaxKernel.K.«nonResident».bool g.raw false) &&
    TaxKernel.K.«resident».bool g.household.raw true && !(TaxKernel.K.«nonResident».bool g.household.raw false)

/-- Annual salaried wages of the claiming resident adult for CNAS family allowances.
Only salaried employees (`wages > 0`) of a resident household qualify (non-resident households,
company-only entities, and non-salaried households return `none`). Under CIDTA art. 128(6),
family allowances are claimed once per household (not duplicated across two salaried spouses);
taking the maximum resident adult wage is symmetric under swapping spouses. -/
def claimingSalariedWages26 (g : CanonGlobal) : Option Int :=
  if g.companyOnly || g.entity == .company || !householdResident26 g then none
  else
    let ws := g.household.adults.zipIdx.filterMap fun (a, i) =>
      if adultResident26 g.household.raw i && a.wages > 0 then some a.wages else none
    match ws with
    | [] => none
    | w :: rest => some (rest.foldl max w)

/-- CNAS *allocations familiales* for salaried employees with dependent children under 18 (2026).
- Base rate: 300 DA/month (3,600 DA/year) per dependent child (Décret exécutif n° 94-326 du 15.10.1994,
  JO n° 68 du 23.10.1994, art. 1er).
- Majoration: +300 DA/month (total 600 DA/month = 7,200 DA/year) for up to 5 children when monthly
  social-security wage does not exceed 15,000 DA (180,000 DA/year); 6th+ child and workers above
  15,000 DA/month receive 300 DA/month (Décret exécutif n° 95-289 du 26.09.1995, JO n° 56, arts. 2-3;
  Décret exécutif n° 96-298 du 08.09.1996, JO n° 52, art. 2).
- Dependent child age limit: under 18 (Loi n° 83-11 du 02.07.1983, JO n° 28, art. 67; extensions to
  age 21 for students/apprentices and for disabled children are not modelled because `HouseholdLine.Child`
  carries only `age`).
- Tax-exempt under CIDTA art. 68(g) (unchanged by LF 2026 Loi n° 25-17, JO n° 88 du 31.12.2025);
  non-cumulation between spouses under CIDTA art. 128(6).
- Paid 100% by the employer directly to the employee (Arrêté interministériel du 02.01.1999, JO n° 7).
- Post-30 April 1997 general wage increases excluded from the 15,000 DA cap (DE n° 97-330 art. 7 bis)
  and semi-annual wage evaluation (DE n° 95-289 art. 4) are not modelled. -/
def allocationsFamilialesRule26 : BenefitRule :=
  { name := "Allocations familiales (CNAS)",
    statute := "DE 94-326 art. 1 (300 DA/mois), DE 95-289 arts. 2-3 & DE 96-298 art. 2 (600 DA/mois <= 5 enfants si salaire <= 15 000 DA/mois), Loi 83-11 art. 67 (< 18 ans), CIDTA arts. 68(g) & 128(6)",
    amount := fun g =>
      match claimingSalariedWages26 g with
      | none => none
      | some w =>
        let n := (g.household.children.filter (fun c => c.age < 18)).length
        if n == 0 then none
        else if w ≤ 180000 then
          let maj := min n 5
          some (Int.ofNat maj * 7200 + Int.ofNat (n - maj) * 3600)
        else
          some (Int.ofNat n * 3600) }

/-- CNAS *prime de scolarité* for salaried employees with school-age children (2026).
- Flat annual allowance of 3,000 DA per schooled child, with no salary cap and no 5-child limit
  (Décret exécutif n° 19-239 du 04.09.2019, JO n° 53 du 04.09.2019, arts. 2-4, repealing DE 96-298
  arts. 5-7 and art. 7 bis on prime de scolarité conditions).
- Compulsory schooling age: 6 to 16 inclusive (Loi n° 08-04 du 23.01.2008, JO n° 04, art. 12;
  voluntary schooling at ages 17-20 is not modelled because `HouseholdLine.Child` carries only `age`).
- Tax-exempt under CIDTA art. 68(g); civil-service-only *indemnité pour salaire unique*
  (Décret n° 65-75, DE n° 07-292 art. 1) is excluded for generic salaried households. -/
def primeDeScolariteRule26 : BenefitRule :=
  { name := "Prime de scolarité (CNAS)",
    statute := "DE 19-239 arts. 2-4 (3 000 DA/an par enfant scolarisé), Loi 08-04 art. 12 (6-16 ans), CIDTA art. 68(g)",
    amount := fun g =>
      match claimingSalariedWages26 g with
      | none => none
      | some _ =>
        let nSchool := (g.household.children.filter (fun c => 6 ≤ c.age && c.age ≤ 16)).length
        if nSchool == 0 then none
        else some (Int.ofNat nSchool * 3000) }

def model : GlobalModel :=
  (DzGlobal.model.forYear plan).withBenefits [allocationsFamilialesRule26, primeDeScolariteRule26]

private def testHH (adults : List Adult) (children : List Child) (raw : Lean.Json := Lean.Json.mkObj []) : CanonGlobal :=
  { id := "t", household := { id := "t", adults := adults, children := children, raw := raw }, raw := raw }

-- 0 children: no benefits
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (model.computeGlobal [] (testHH [{ age := 35, wages := 1000000 }] [])).benefits == 0
-- 3 children (ages 5, 10, 15), wages 1,000,000 (> 180k): 3*3,600 AF + 2*3,000 scolarité = 16,800
#guard (model.computeGlobal [] (testHH [{ age := 35, wages := 1000000 }] [{ age := 5 }, { age := 10 }, { age := 15 }])).benefits == 16800
-- Low wage <= 180,000 with 6 children (ages 2, 4, 6, 10, 16, 17): 5*7,200 + 1*3,600 = 39,600 AF; 3 school-age (6,10,16)*3,000 = 9,000 => 48,600
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (model.computeGlobal [] (testHH [{ age := 35, wages := 180000 }] [{ age := 2 }, { age := 4 }, { age := 6 }, { age := 10 }, { age := 16 }, { age := 17 }])).benefits == 48600
-- Wage 180,001 (> 180,000) with 1 child age 5: 3,600 AF only
#guard (model.computeGlobal [] (testHH [{ age := 35, wages := 180001 }] [{ age := 5 }])).benefits == 3600
-- Child age 18 excluded from both AF and prime de scolarité
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (model.computeGlobal [] (testHH [{ age := 35, wages := 1000000 }] [{ age := 18 }])).benefits == 0
-- Self-employed only (no wages): 0 benefits
#guard (model.computeGlobal [] (testHH [{ age := 35, selfEmployment := 1000000 }] [{ age := 10 }])).benefits == 0
-- Dual-earner spouse-swap invariance and non-cumulation (CIDTA art. 128(6)): 1 child age 10 => 3,600 + 3,000 = 6,600 in both orders
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (model.computeGlobal [] (testHH [{ age := 35, wages := 150000 }, { age := 34, wages := 1000000 }] [{ age := 10 }])).benefits == 6600
#guard (model.computeGlobal [] (testHH [{ age := 34, wages := 1000000 }, { age := 35, wages := 150000 }] [{ age := 10 }])).benefits == 6600
-- Non-resident household: 0 benefits
#guard (model.computeGlobal [] (testHH [{ age := 35, wages := 1000000 }] [{ age := 10 }] (Lean.Json.mkObj [("resident", Lean.toJson false)]))).benefits == 0

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (DzGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

end DzGlobal.Y2026

namespace DzGlobal
open TaxKernel TaxKernel.Global

/-- Algeria with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end DzGlobal
