import CmGlobal.Model
import CmGlobal.Y2026.Model
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# CM: statutory corrections to the household and company lines (cover/MF, cover/MF2), 2025 and the 2026 key

* Business and rental income of individuals (MF2): Cameroon, Code général des impôts (éditions 2024 et 2026, `world/B08-central-africa-fr/cm/law/cgi2024.txt`, `cgi2026.txt`). Industrial, commercial and craft profits, non-commercial profits and rental income (revenus fonciers) of individuals are taxed by applying the rate of article 17 (art. 69 (2)): 30 % (art. 17 (1); the 25 % of art. 17 bis is the corporate tax rate of companies with a turnover of at most XAF 3 billion), increased by 10 % of communal additional centimes (art. 71): 33 % of the profit. Rental income under ordinary assessment: gross rent less the 30 % property allowance (arts. 46, 48 (2)), taxed at 33 %. Exception, art. 89 in both years: the declared private individual tenant outside art. 87 withholding gives final tax of 10 % of gross rent plus communal centimes equal to 10 % of that tax. The household payer declaration applies to the aggregate rentalIncome only; separate income records retain ordinary assessment. The ordinary-regime minimum of 2 % of turnover (art. 69 (2)) remains outside this correction. IGS replaces ordinary business IRPP for a resident commercial or craft sole proprietor whose per-adult input supplies turnover, one establishment, no real-regime classification or retention, and no CGA membership (Law 2024/020 arts. C38-C40; CGI 2026 arts. C38-C40, 93 quater, 93 quinquies). Turnover and eligibility are not inferred from selfEmployment profit. Same rules in the 2025 model and the 2026 key.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace CmGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + d)))) else c.raw }

/-- An adult's self-employment income raised by `d` (for models whose PIT taxes it at the scale). -/
def addSE (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with selfEmployment := a.selfEmployment + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«selfEmployment».name (toJson (TaxKernel.K.«selfEmployment».int a + d)))) else c.raw }

/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with
`prev` alone: the amounts taxed at the scale on top of the income already there. -/
def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (fld : String) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let add := fun (c : HouseholdLine) (p : Nat × Int) => if fld == "selfEmployment" then addSE c p.1 p.2 else addWages c p.1 p.2
  let c0 := prev.foldl add (m.route g)
  jsonIncomeTax (m.pit args (adds.foldl add c0)) - jsonIncomeTax (m.pit args c0)

/-- A household total split between the adults as the kernel splits investment income (half each for a couple). -/
def split (g : CanonGlobal) (x : Int) : List (Nat × Int) :=
  if 2 ≤ g.household.adults.length then [(0, half1 (pos x)), (1, half2 (pos x))] else [(0, pos x)]

/-- Each adult's self-employment income. -/
def seOf (g : CanonGlobal) : List (Nat × Int) := g.household.adults.zipIdx.map fun (a, i) => (i, pos a.selfEmployment)

/-- Who pays a household aggregate (`incomePayers.<k>.payer`: bank, company, government, fund, individual, privateIndividual, other;
"" when not given). -/
def payerOf (g : CanonGlobal) (k : String) : String :=
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => (match o.getObjVal? k with
      | .ok f => (match f.getObjVal? TaxKernel.K.«payer».name with | .ok (.str s) => s | _ => "")
      | _ => "")
  | _ => ""

/-- The aggregate is paid by someone other than a bank or the government (a company, an individual, a fund). -/
def otherPayer (g : CanonGlobal) (k : String) : Bool :=
  let p := payerOf g k
  p == "company" || p == "individual" || p == "fund" || p == "other"

/-- The year's own family of that name run on a household aggregate as one more `incomes` record of the kind: the
charges of that record (rates, bands and dates as the family applies them), booked under `event`. -/
def viaRecord (m : GlobalModel) (args : List String) (g : CanonGlobal) (name : String) (k : IncomeKind) (x : Int)
    (event : String) : List Charge :=
  if x ≤ 0 then [] else
  match m.families.find? (·.name == name) with
  | none => []
  | some f =>
    let n := g.incomes.length
    let g' : CanonGlobal := { g with incomes := g.incomes ++ [{ kind := k, amount := x }] }
    -- L057 (reviewer D10): the record's charges by the index the making rule tags (`Charge.record`), not by the event text
    ((f.run args g' []).filter (fun c => c.record == some n)).map fun c => { c with event := event, record := none }

/-- CGI arts. 46, 87, 89 (2025 and 2026): the privateIndividual payer declaration means a
nonprofessional tenant outside the art. 87 withholding class. An individual
operating an enterprise can belong to art. 87; individual alone does not qualify. Art. 89 provides
"au taux libératoire de 10%, majoré de 10 % au titre des centimes additionnels
communaux": 11 % of gross rent. Independent business receipts or expenses do
not reclassify this private rental income. Rental income records keep their
separate treatment because this payer declaration covers the aggregate only. -/
def rentalCharges (g : CanonGlobal) : List Charge :=
  let rent := g.household.rentalIncome
  let recordedRent := isum ((g.incomes.filter (·.kind == .rent)).map (·.amount))
  let ordinary := fun (x : Int) =>
    if 0 < x then
      [charge .pit "IRPP sur les revenus fonciers (30 % et CAC 10 %)" x
        (fun y => pct 7000 (pos y)) (fun y => pct 3300 y)
        (eventTag := some .householdRent)
        (statute := "CGI arts. 46, 48 (2), 69 (2), 17 (1), 71: net rental income subject to ordinary assessment")]
    else []
  if payerOf g "rentalIncome" == "privateIndividual" then
    (if 0 < rent then
      [charge .pit "IRPP sur les loyers hors retenue a la source (CAC compris)" rent
        pos (fun y => pct 1100 y) -- art. 89: 10 % principal plus 10 % of the principal.
        (eventTag := some .householdRent)
        (statute := "CGI arts. 46, 87, 89: private tenant outside withholding; final 10 % of gross rent plus CAC 10 % of principal")]
      else []) ++ ordinary recordedRent
  else ordinary (rent + recordedRent)

/-- Law 2024/020 art. C40(1), effective 2025, and CGI 2026 art. C40(1):
"assis sur le chiffre d'affaires annuel hors taxes"; annual XAF amounts:
"Inférieur à 500 mille": 20 000; "500 mille ... 1 million": 30 000;
"1 million ... 1,5 millions": 40 000; "1,5 millions ... 2 millions": 50 000;
"2 millions ... 2,5 millions": 60 000; "2,5 millions ... 5 millions": 150 000;
"5 millions ... 10 millions": 300 000; "10 millions ... 20 millions": 500 000;
"20 millions ... 30 millions": 1 000 000; "30 millions ... 50 millions": 2 000 000.
Each lower endpoint is included, each upper endpoint excluded. Cameroon communes;
the national statute fixes this schedule. Eligibility is checked separately. -/
def igsAmount (turnover : Int) : Int :=
  if turnover < 500000 then 20000
  else if turnover < 1000000 then 30000
  else if turnover < 1500000 then 40000
  else if turnover < 2000000 then 50000
  else if turnover < 2500000 then 60000
  else if turnover < 5000000 then 150000
  else if turnover < 10000000 then 300000
  else if turnover < 20000000 then 500000
  else if turnover < 30000000 then 1000000
  else 2000000

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [igsAmount 375000, igsAmount 499999, igsAmount 500000, igsAmount 1800000,
        igsAmount 18000000, igsAmount 29999999, igsAmount 30000000, igsAmount 49999999] ==
  [20000, 20000, 30000, 50000, 500000, 1000000, 2000000, 2000000]

/-- Explicit boolean fact in JSON; absent or malformed information is not affirmative. -/
def declaredBool (j : Json) (k : String) (value : Bool) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => b == value
  | _ => false

def seBusinessFacts? (g : CanonGlobal) (i : Nat) : Option Json :=
  let adults := TaxKernel.K.«adults».arr g.household.raw
  if i >= adults.size then none else (adults[i]!.getObjVal? TaxKernel.K.«selfEmploymentBusiness».name).toOption

/-- General statutory scope of the Impôt Général Synthétique (IGS), 2025 and 2026:
- 2025: Loi n° 2024/020 du 23 décembre 2024 portant fiscalité locale (reprinted in CGI 2026 pp. 361–370,
  held at `world/B08-central-africa-fr/cm/law/cgi2026.pdf`, SHA256 `374c1d95ba2843dc0d8288cda11b681aed0ebee00bb1730aa9a7d345026025c5`,
  URL `https://www.impots.cm/sites/default/files/documents/CODE%20GENERAL%20DES%20IMPOTS%202026%20SITE%20DGI%20VERSION%20FRANCAISE.pdf`),
  arts. C 38 (1), C 39 («Sont soumis au régime de l’impôt général synthétique, les contribuables exerçant une activité
  commerciale, industrielle, artisanale ou agropastorale ne relevant pas du régime du réel, et réalisant un chiffre
  d’affaires annuel hors taxes inférieur à cinquante millions (50 000 000) de francs CFA»), C 40 (1)-(2), C 42 (1), C 151.
- 2026: CGI édition 2026 (updated 1 January 2026, same DGI PDF), arts. 93 ter, 93 quater (1) («cinquante millions
  (50 000 000) de FCFA pour les activités commerciales, industrielles, artisanales ou agropastorales ; trente millions
  (30 000 000) de FCFA pour les professions libérales»), 93 quater (2), 93 quinquies, C 38 (1)-(2), C 39, C 40 (1), (4), C 42 (1).
Conditions:
- Annual ex-tax turnover below ceiling (< XAF 50,000,000; < XAF 30,000,000 for liberal professions in 2026): modelled;
  when `adults[i].selfEmploymentBusiness` is absent, positive `selfEmployment` enters the general statutory IGS regime
  below XAF 50,000,000 and remains on the ordinary 33 % régime réel at or above XAF 50,000,000.
- Mandatory real-regime sectors, DGI derogation, and two-year retention (arts. 93 quater (2), 93 quinquies): input flag
  `realRegime: true` (or an excluded `activity` string) keeps the taxpayer on the ordinary régime réel.
- Residence and single-establishment scope (art. C 42 (1)): input flags `resident` (default `true`) and
  `establishments` (default `1`).
- Liberal / non-commercial professions (excluded in 2025; ceiling XAF 30,000,000 in 2026): input `activity`.
- CGA 50 % abatement (art. C 40 (2) 2025; arts. C 38 (2), C 40 (4) 2026): input flag `cgaMember` (default `false`). -/
def igsTurnover? (g : CanonGlobal) (i : Nat) : Option Int :=
  if g.year != 2025 && g.year != 2026 then none else
  let se := (g.household.adults[i]?.map (·.selfEmployment)).getD 0
  match seBusinessFacts? g i with
  | none =>
    if 0 < se && se < 50000000 then some se else none
  | some facts =>
    let ceiling? : Option Int :=
      match facts.getObjVal? TaxKernel.K.«activity».name with
      | .error _ => some 50000000
      | .ok (.str s) =>
        if s == "commercial" || s == "industrial" || s == "craft" ||
           s == "artisanal" || s == "agropastoral" then some 50000000
        else if (s == "liberal" || s == "nonCommercial") && g.year == 2026 then some 30000000
        else none
      | .ok _ => none
    let turnover? : Option Int :=
      match facts.getObjVal? TaxKernel.K.«turnover».name with
      | .ok _ =>
        let t := TaxKernel.K.«turnover».int facts (-1)
        if 0 <= t then some t else none
      | .error _ =>
        if 0 < se then some se else none
    let singleEst := TaxKernel.K.«establishments».int facts 1 == 1
    let resident := !declaredBool facts "resident" false
    let notReal := !declaredBool facts "realRegime" true
    match ceiling?, turnover? with
    | some ceiling, some turnover =>
      if singleEst && resident && notReal && turnover < ceiling then some turnover else none
    | _, _ => none

/-- Art. C 40 (2) (Law 2024/020, 2025) and arts. C 38 (2), C 40 (4) (CGI 2026):
50 % abatement on IGS due for members of a Centre de Gestion Agréé (CGA). -/
def igsCgaMember (g : CanonGlobal) (i : Nat) : Bool :=
  match seBusinessFacts? g i with
  | some facts => declaredBool facts "cgaMember" true
  | none => false

def igsDue (cga : Bool) (turnover : Int) : Int :=
  if cga then igsAmount turnover / 2 else igsAmount turnover

/-- C38(1): IGS is "libératoire ... de l'Impôt sur le Revenu des Personnes
Physiques au titre des Bénéfices Industriels et Commerciaux" (and BA; also BNC in 2026);
no ordinary business IRPP or additional CAC is added for the qualifying establishment. -/
def businessCharges (g : CanonGlobal) : List Charge :=
  let adults := g.household.adults.zipIdx
  let ordinary := sumInts (adults.map fun (a, i) =>
    if (igsTurnover? g i).isSome then 0 else pos a.selfEmployment)
  let normal := if 0 < ordinary then
    [charge .pit "IRPP sur les bénéfices industriels, commerciaux et non commerciaux (30 % et CAC 10 %)"
      ordinary (fun y => pct 10000 (pos y)) (fun y => pct 3300 y)
      (event := "business income") (statute := "CGI art. 50, 56, 69 (2), 17 (1) (30 %), 71 (CAC 10 %)")]
    else []
  normal ++ adults.filterMap (fun (_, i) =>
    (igsTurnover? g i).map fun turnover =>
      let cga := igsCgaMember g i
      charge .pit "Impôt général synthétique" turnover pos (igsDue cga)
        (event := s!"business income adult {i + 1}") (level := .local)
        (statute := "Law 2024/020 arts. C38-C40, C42 (2025); CGI 2026 arts. C38-C40, 93 quater, 93 quinquies: Impôt général synthétique (IGS) on qualifying annual turnover below XAF 50,000,000 (XAF 30,000,000 for liberal professions in 2026)"))

/-- OWN4 2026-11-29 (inbox CM_20261129T0438Z_lh23b_0). Contribution des patentes on an individual's business.
CGI édition 2026 (DGI), Livre II (world/B08-central-africa-fr/cm/law/cgi2026.txt), art. C 8: «Toute personne physique ou
morale de nationalité camerounaise ou étrangère, qui exerce dans une commune une activité économique, commerciale ou
industrielle, ou toute autre profession non comprise dans les exemptions déterminées par la présente loi, est assujettie
à la contribution des patentes»; art. C 10 (1): «La contribution des patentes est assise sur le chiffre d'affaires du
dernier exercice clos déclaré par le redevable»; art. C 11: «Ne sont pas assujettis à la contribution des patentes :
... 9) les cultivateurs, les planteurs et/ou éleveurs réalisant un chiffre d'affaires inférieur à 50 millions de FCFA
... 15) les personnes assujetties à l'impôt général synthétique»; art. C 13 (nouveau): the tariff, the same figures as
the company family `patente` (Other.lean). 2025: CGI 2024 edition C 8, C 10 (1), C 13 read (same words); the IGS
exemption is carried from the 2026 text (the 2024 edition's C 11 15) names the impôt libératoire, which Law 2024/020
replaced by the IGS). Conditions: an activity carried on (C 8, C 9), a supplied turnover, modelled; the turnover of
the last closed year, input adults[i].selfEmploymentBusiness.turnover (absent: no figure, an unsupported note with the
lower bound on a turnover of at least the profit); IGS (C 11 15)), modelled (igsTurnover?); farmers below 50 m
(C 11 9)), modelled on activity "agropastoral"; the other C 11 exemptions and the 12 months of a new business (C 12),
not modelled. Premises and centimes: C 13 (2) folds them into the rate. -/
def patenteTariff : R4.Licence :=
  { tiers := [{ ceil := 49999999, ppm := 4940, floor := 50000, cap := 140000, add := 0 },
              { ceil := 2999999999, ppm := 2830, floor := 141500, cap := 4500000, add := 0 }],
    top := { ceil := 0, ppm := 1590, floor := 5000000, cap := 2500000000, add := 0 } }

def patenteDue (turnover : Int) : Int :=
  sumInts ((patenteTariff.parts turnover 0 false 0).map (·.2.2))

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [patenteDue 3000000000, patenteDue 12000000000, patenteDue 1000000000, patenteDue 20000000] ==
  [5000000, 19080000, 2830000, 98800]

def seTurnover? (g : CanonGlobal) (i : Nat) : Option Int :=
  (seBusinessFacts? g i).bind fun f => let t := TaxKernel.K.«turnover».int f (-1); if 0 < t then some t else none

def patenteExempt (g : CanonGlobal) (i : Nat) (t : Int) : Bool :=
  let agro := match (seBusinessFacts? g i).map (fun f => f.getObjVal? TaxKernel.K.«activity».name) with
    | some (.ok (.str s)) => s == "agropastoral"
    | _ => false
  (igsTurnover? g i).isSome || (agro && t < 50000000)

def patenteCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  g.household.adults.zipIdx.filterMap fun (_, i) =>
    (seTurnover? g i).bind fun t =>
      if patenteExempt g i t then none else
      some (flatCharge .useOfGoods "Contribution des patentes (individual's business)" (patenteDue t)
        (event := s!"business adult {i + 1}") (level := .local) (base := t)
        (statute := "CGI 2026 Livre II art. C 8, C 10 (1), C 11 (9) (15), C 13 (2025: CGI 2024 edition, same words): rate on the last closed year's turnover"))

def patenteNotes (g : CanonGlobal) : List String :=
  if g.companyOnly || g.entity == .company then [] else
  g.household.adults.zipIdx.filterMap fun (a, i) =>
    if (seTurnover? g i).isNone && (igsTurnover? g i).isNone && 0 < a.selfEmployment then
      some s!"Contribution des patentes (CGI Livre II art. C 8, C 10 (1), C 13) on adult {i + 1}'s business not computed: the last closed year's turnover is not given (adults[{i}].selfEmploymentBusiness.turnover); on a turnover at least equal to the profit it is at least {patenteDue a.selfEmployment} XAF"
    else none

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  rentalCharges g
  ++ businessCharges g
  ++ patenteCharges g

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

def withMF (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++ [family m],
           unsupported := fun args g => m.unsupported args g ++ patenteNotes g }

-- base: CmGlobal.dated
def before : DatedModel := CmGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end CmGlobal.MF
