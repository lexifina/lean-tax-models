import TaxKernel.Global
import DzGlobal.Corporate

/-!
# Algeria (DZ) 2026: 25 % withholding-failure surcharge & immediate exigibility rule
(CIDTA arts. 134-2, 354, 104, 121, 122, and abrogated art. 54)

Tax year: **2026 only** (wired into `DzGlobal.Y2026.plan.extra` and `plan.unsupported`; 2025 unchanged).

## Official primary sources verified (held on the build server)
1. **DGI CIDTA 2023 (French official edition)**: `global/R5/dz/law/dgi_cidta_2023_fr.pdf`
   (SHA-256 `3733654f081d9bd47de725bfcca8115665bb86248e3961f4c9da1303b572ceec`).
2. **DGI CIDTA 2025 (Arabic official edition)**: `global/R5/dz/law/dgi_cidta_2025_ar.pdf`
   (SHA-256 `8086fdc85990f46d05f0163a0d66d7f5a7e899ae7dd9c9a014f5cf10c0332f22`).
3. **LF 2024 — Loi n° 23-22, JO n° 86 of 24 Dec 2023**: `joradp.dz/ftp/jo-francais/2023/f2023086.pdf`
   (held `exchange/law/DZ/F2023086.pdf`, SHA-256 `b7d03bc0b7fbd13554dc7cec527379c3a6c0f13391368a71f72c26fe44cd8faa`):
   - **Art. 7**: amends CIDTA **art. 121** to replace `l'article 54` with `l'article 104 du présent code`;
     does not amend arts. 54, 122, 134-2, or 354.
4. **LF 2025 — Loi n° 24-08, JO n° 84 of 2024**: `joradp.dz/ftp/jo-francais/2024/f2024084.pdf`
   (held `exchange/law/DZ/F2024084.exchange.pdf`, SHA-256 `d0da2a51d5375e4ebe15e7aa6faf99b9606039c307feb5a7f8758a1431cf2ba1`):
   - **Art. 8**: amends CIDTA art. 104-II-5 only; arts. 54, 122, 134-2, 354 unchanged.
5. **LF 2026 — Loi n° 25-17 of 14 Dec 2025, JO n° 88 of 31 Dec 2025**: `joradp.dz/ftp/jo-francais/2025/f2025088.pdf`
   (held `exchange/law/DZ/F2025088.pdf`, SHA-256 `e1f074005b7b3504029f06e972dd1f2550f2f1bf1fdc845dc7bfaaf81e977be2`):
   - **Art. 11**: amends CIDTA **art. 104-II-4-a** to reduce resident dividend withholding (`produits des actions ou
     parts sociales et revenus assimilés, visés aux articles 45 à 48 du présent code`) from 15 % to **10 % libératoire
     d'impôt** for 2026; art. 104-II-4-b and art. 104-III restated `sans changement`.
   - Does NOT amend CIDTA arts. 54, 122, 134-2, or 354.

## Verbatim operative statutory text (in force 2026)
- **CIDTA art. 54**: `"Art. 54. − Abrogé."` (fn: `"abrogé par l'article 7/LF 2021"`).
- **CIDTA art. 121** (LF 2024 art. 7): `"Les débiteurs qui distribuent des revenus des valeurs mobilières sont tenus
  d'effectuer au moment de leur paiement, la retenue à la source prévue à l'article 104 du présent code. Les retenues
  afférentes aux paiements effectués pendant un mois déterminé doivent être versées dans les vingt (20) premiers jours
  du mois suivant..."`
- **CIDTA art. 122**: `"Les débiteurs qui n'ont pas effectué dans le délai visé à l'article 121 les versements dont ils
  sont responsables ou qui n'ont fait que des versements insuffisants sont passibles des sanctions prévues par
  l'article 134-2."`
- **CIDTA art. 134-2 al. 1**: `"Tout débiteur et employeur qui n'a pas fait les retenues prévues aux articles 33, 54,
  60 et 74 ou qui n'a opéré que les retenues insuffisantes, doit verser le montant des retenues non effectuées,
  majoré de 25%."`
- **CIDTA art. 134-2 al. 2**: `"Le défaut de dépôt du bordereau avis de versement et du paiement des droits
  correspondant dans les délais prescrits, donne lieu à la charge, du débiteur, à une pénalité de 10%."`
- **CIDTA art. 134-2 al. 3**: `"Cette pénalité est portée à 25% après que l'administration ait mis en demeure le
  redevable par lettre recommandée avec avis de réception, de régulariser sa situation dans un délai d'un mois."`
- **CIDTA art. 134-2 al. 4**: fraudulent manoeuvres subject to arts. 193-2 and 303 (flagged in `unsupported`, not modelled).
- **CIDTA art. 354 al. 1**: `"Les impôts directs produits et taxes assimilées visés par le présent code sont exigibles
  le premier jour du troisième mois suivant celui de la mise en recouvrement du rôle."`
- **CIDTA art. 354 al. 5**: `"L'émission complémentaire ou supplémentaire d'un rôle d'impôts directs et taxes
  assimilées est exigible à compter du trentième (30ème) jour après sa date de mise en recouvrement."`
- **CIDTA art. 354 last al.**: `"Sont également exigibles immédiatement pour la totalité, les droits visés aux
  articles 33, 34, 54, 60 et 74 ainsi que les amendes fiscales sanctionnant les infractions à la réglementation
  relative aux impôts directs et taxes assimilées."`
- **CIDTA art. 104 (2026 rates, LF 2026 art. 11)**:
  - art. 104-II-4-a (resident dividends, arts. 45–48): **10 %** libératoire.
  - art. 104-II-4-b (interest, arts. 55 & 60): **10 %** creditable; **50 %** libératoire on anonymous/bearer securities;
    household savings accounts: **1 %** libératoire on slice `≤ 50,000 DA` and **10 %** creditable on excess `> 50,000 DA`.
  - art. 104-III (non-resident individuals): **24 %** on art. 33 payments (services/royalties/non-commercial fees);
    **15 %** on arts. 45–48 dividends.

## Statutory conditions & modelling status
- Withholding agent (`débiteur` or `employeur`, company or household): **modelled** (reads `company` object when
  `entity == "company"`, falling back to top-level JSON; reads top-level JSON for non-company entities).
- Statutory WHT article (`art33`, `art54`/`art104_div`/`dividends`, `art60`, `art74`): **input flag** `whtArticle`.
- Statutory WHT required vs withheld (`shortfall = pos (required - withheld)`): **modelled** (`whtRequired` or
  derived from `whtGrossPayment` + `whtPayeeResident` / `whtInterestKind`; minus `whtWithheld`).
- Cross-reference interpretation for abrogated art. 54 (`whtCitationBasis`): **input flag**
  - `"purposive"` (default): applies CIDTA art. 134-2 al. 1 (25 % surcharge) and art. 354 last al. (immediate
    exigibility) to art. 104 dividend withholding via arts. 121 & 122.
  - `"literal"`: applies the verbatim text of arts. 134-2 al. 1 and 354 last al. (which still cite abrogated art. 54,
    repealed by LF 2021 art. 7): for `art54`/`art104_div`/`dividends`, the 25 % non-withholding surcharge does not
    attach (0 DZD) and principal exigibility falls back to art. 354 al. 1 (1st day of 3rd month) or al. 5 (30th day
    for supplementary roles), while the unwithheld dividend WHT principal remains due under art. 121 (LF 2024 art. 7
    -> art. 104) and late remittance penalties remain governed by art. 122 -> art. 134-2 al. 2-3. Active articles 33,
    60, and 74 are unaffected.
- Late filing/remittance past the 20-day deadline & formal notice (`mise en demeure`, 1-month cure): **input flags**
  `whtLateRemittance`, `whtMiseEnDemeure`, `whtLateAmount` (10 % / 25 % under art. 134-2 al. 2-3).
- Fraudulent manoeuvres (art. 134-2 al. 4 -> arts. 193-2, 303): **not modelled** (input flag `whtFraudulent` emits an
  explicit `unsupported` note).
- Monthly payroll IRG barème for art. 74: **not re-derived** from gross wages here; caller supplies `whtRequired` for
  `art74`.

## Optional JSON input keys (all default to inactive/0; baseline inputs emit `[]`)
Read from `company.<key>` (for `entity == "company"`, falling back to top-level `<key>`) or top-level `<key>`:
- `whtArticle` : String (`""` | `"art33"` | `"art54"` | `"art104_div"` | `"dividends"` | `"art60"` | `"art74"`)
- `whtGrossPayment` : Int (default `0`, DZD)
- `whtPayeeResident` : Bool (default `true`; affects dividend rate: 10 % resident vs 15 % non-resident)
- `whtInterestKind` : String (default `"ordinary"`: `"ordinary"` 10 % | `"bearer"` 50 % | `"savings"` 1 % ≤ 50k / 10 % > 50k)
- `whtRequired` : Int (default `0`, DZD; overrides derived WHT when `> 0`; required for `art74`)
- `whtWithheld` : Int (default `0`, DZD; WHT actually withheld by reviewer)
- `whtIncludePrincipal` : Bool (default `true`; include unwithheld principal alongside surcharge per art. 134-2 al. 1)
- `whtLateRemittance` : Bool (default `false`; late bordereau/payment past 20th of following month, art. 134-2 al. 2)
- `whtMiseEnDemeure` : Bool (default `false`; formal notice with 1-month cure served, art. 134-2 al. 3 -> 25 %)
- `whtLateAmount` : Int (default `0`, DZD; base for late remittance penalty; defaults to `whtWithheld` if `> 0`, else
  `required` when `shortfall == 0`)
- `whtCitationBasis` : String (default `"purposive"`; `"literal"` applies abrogated art. 54 literally)
- `whtRoleType` : String (default `"initial"`; `"supplementary"` annotates art. 354 al. 5 30-day rule when non-immediate)
- `whtFraudulent` : Bool (default `false`; emits `unsupported` note for art. 134-2 al. 4 / arts. 193-2 & 303)
-/

namespace DzGlobal.Y2026.Req80WhtSurcharge
open TaxKernel TaxKernel.Global Lean

private def hasField (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok Json.null => false | .ok _ => true | .error _ => false

private def pickInt (g : CanonGlobal) (k : String) (dflt : Int := 0) : Int :=
  if g.entity == .company && hasField (DzGlobal.coRaw g) k then intField (DzGlobal.coRaw g) k dflt
  else intField g.raw k dflt

private def pickBool (g : CanonGlobal) (k : String) (dflt : Bool := false) : Bool :=
  if g.entity == .company && hasField (DzGlobal.coRaw g) k then boolField (DzGlobal.coRaw g) k dflt
  else boolField g.raw k dflt

private def pickStr (g : CanonGlobal) (k : String) (dflt : String := "") : String :=
  if g.entity == .company && hasField (DzGlobal.coRaw g) k then strField (DzGlobal.coRaw g) k dflt
  else strField g.raw k dflt

inductive WhtArticle where
  | none
  | art33
  | art54Div
  | art60
  | art74
  deriving Repr, DecidableEq, BEq

def parseArticle (s : String) : WhtArticle :=
  match s.toLower with
  | "art33" | "33" | "nonresident_services" => .art33
  | "art54" | "54" | "art104_div" | "104_div" | "dividends" => .art54Div
  | "art60" | "60" | "interest" => .art60
  | "art74" | "74" | "payroll" | "wages" => .art74
  | _ => .none

/-- Statutory 2026 withholding tax on gross payment under CIDTA art. 104 (LF 2026 art. 11). -/
def statutoryWht26 (art : WhtArticle) (gross : Int) (payeeResident : Bool) (interestKind : String) : Int :=
  let b := pos gross
  if b <= 0 then 0 else
  match art with
  | .none => 0
  | .art33 =>
    -- CIDTA art. 33 & art. 104-III: 24 % on non-resident services/royalties/non-commercial income
    divR .down (b * 2400) 10000
  | .art54Div =>
    -- CIDTA art. 104-II-4-a (LF 2026 art. 11): 10 % libératoire resident dividends;
    -- CIDTA art. 104-III: 15 % non-resident individual dividends
    let rateBp : Int := if payeeResident then 1000 else 1500
    divR .down (b * rateBp) 10000
  | .art60 =>
    -- CIDTA art. 60 & art. 104-II-4-b: 50 % bearer/anonymous; savings 1 % <= 50,000 DA + 10 % excess; ordinary 10 %
    match interestKind.toLower with
    | "bearer" | "anonymous" => divR .down (b * 5000) 10000
    | "savings" | "livret" =>
      let low := min b 50000
      let high := pos (b - 50000)
      divR .down (low * 100) 10000 + divR .down (high * 1000) 10000
    | _ => divR .down (b * 1000) 10000
  | .art74 => 0

structure WhtInput where
  article : WhtArticle
  grossPayment : Int
  payeeResident : Bool
  interestKind : String
  explicitRequired : Int
  withheld : Int
  includePrincipal : Bool
  lateRemittance : Bool
  miseEnDemeure : Bool
  explicitLateAmount : Int
  literalCitation : Bool
  supplementaryRole : Bool
  fraudulent : Bool
  deriving Repr, DecidableEq

def readWhtInput (g : CanonGlobal) : WhtInput :=
  { article := parseArticle (pickStr g "whtArticle" "")
    grossPayment := pos (pickInt g "whtGrossPayment" 0)
    payeeResident := pickBool g "whtPayeeResident" true
    interestKind := pickStr g "whtInterestKind" "ordinary"
    explicitRequired := pos (pickInt g "whtRequired" 0)
    withheld := pos (pickInt g "whtWithheld" 0)
    includePrincipal := pickBool g "whtIncludePrincipal" true
    lateRemittance := pickBool g "whtLateRemittance" false
    miseEnDemeure := pickBool g "whtMiseEnDemeure" false
    explicitLateAmount := pos (pickInt g "whtLateAmount" 0)
    literalCitation := (pickStr g "whtCitationBasis" "purposive").toLower == "literal"
    supplementaryRole := (pickStr g "whtRoleType" "initial").toLower == "supplementary"
    fraudulent := pickBool g "whtFraudulent" false }

/-- Statutory required withholding (explicit `whtRequired` overrides gross-derived amount). -/
def requiredWht (inp : WhtInput) : Int :=
  if inp.explicitRequired > 0 then inp.explicitRequired
  else statutoryWht26 inp.article inp.grossPayment inp.payeeResident inp.interestKind

/-- Whether CIDTA art. 134-2 al. 1's 25 % surcharge and art. 354 last al.'s immediate exigibility attach.
    Under `"literal"`, abrogated art. 54 (repealed by LF 2021 art. 7) prevents attachment to art. 104 dividends. -/
def art134And354Attach (inp : WhtInput) : Bool :=
  match inp.article with
  | .art54Div => !inp.literalCitation
  | .art33 | .art60 | .art74 => true
  | .none => inp.explicitRequired > 0

def exigibilityLabel (immediate : Bool) (supplementary : Bool) : String :=
  if immediate then
    "immediate exigibility (CIDTA art. 354 last al.)"
  else if supplementary then
    "30-day supplementary role exigibility (CIDTA art. 354 al. 5; art. 54 abrogated)"
  else
    "general role exigibility: 1st day of 3rd month (CIDTA art. 354 al. 1; art. 54 abrogated)"

def articleStatuteRef (art : WhtArticle) (payeeResident : Bool) (interestKind : String) : String :=
  match art with
  | .art33 => "CIDTA art. 33 & art. 104-III (24%)"
  | .art54Div =>
    if payeeResident then
      "CIDTA art. 104-II-4-a (10% resident dividends, LF 2026 art. 11) / art. 121 (LF 2024 art. 7) / abrogated art. 54 (LF 2021 art. 7)"
    else
      "CIDTA art. 104-III (15% non-resident dividends) / art. 121 (LF 2024 art. 7) / abrogated art. 54 (LF 2021 art. 7)"
  | .art60 =>
    match interestKind.toLower with
    | "bearer" | "anonymous" => "CIDTA art. 60 & art. 104-II-4-b (50% bearer securities)"
    | "savings" | "livret" => "CIDTA art. 60 & art. 104-II-4-b (1% <=50,000 DA / 10% excess savings)"
    | _ => "CIDTA art. 60 & art. 104-II-4-b (10% ordinary interest)"
  | .art74 => "CIDTA art. 74 & art. 104-II-3 (payroll IRG withholding)"
  | .none => "CIDTA art. 134-2"

def whtChargesOf (inp : WhtInput) : List Charge :=
  let req := requiredWht inp
  let shortfall := pos (req - inp.withheld)
  let attaches := art134And354Attach inp
  let artRef := articleStatuteRef inp.article inp.payeeResident inp.interestKind
  let exigPrincipal := exigibilityLabel attaches inp.supplementaryRole
  let principalCharge : List Charge :=
    if shortfall > 0 && inp.includePrincipal then
      [charge .other
        "Retenue à la source non effectuée (principal)"
        shortfall id id
        (event := s!"withholding shortfall — {exigPrincipal}")
        (level := .central)
        (bearer := .entity)
        (statute :=
          if attaches then
            s!"CIDTA art. 134-2 al. 1 & art. 354 last al. (immediate exigibility); {artRef}"
          else
            s!"CIDTA art. 121 (LF 2024 art. 7 -> art. 104) & {exigPrincipal}; art. 134-2 al. 1 and art. 354 last al. still cite abrogated art. 54 (LF 2021 art. 7); {artRef}")]
    else []
  let surchargeCharge : List Charge :=
    if shortfall > 0 && attaches then
      [charge .other
        "Majoration de 25 % pour défaut ou insuffisance de retenue à la source"
        shortfall id (fun b => divR .down (b * 2500) 10000)
        (event := "withholding-failure surcharge 25% — immediate exigibility (CIDTA art. 354 last al.)")
        (level := .central)
        (bearer := .entity)
        (statute := s!"CIDTA art. 134-2 al. 1 (25% surcharge) & art. 354 last al. (immediate exigibility); {artRef}")]
    else []
  let lateBase : Int :=
    if !inp.lateRemittance then 0
    else if inp.explicitLateAmount > 0 then inp.explicitLateAmount
    else if inp.withheld > 0 then inp.withheld
    else if shortfall == 0 && req > 0 then req
    else 0
  let latePenaltyCharge : List Charge :=
    if lateBase > 0 then
      let rateBp : Int := if inp.miseEnDemeure then 2500 else 1000
      let name :=
        if inp.miseEnDemeure then
          "Pénalité de retard de versement de retenue à la source (25 % après mise en demeure)"
        else
          "Pénalité de retard de versement de retenue à la source (10 %)"
      let clause :=
        if inp.miseEnDemeure then
          "CIDTA art. 134-2 al. 3 (25% after registered formal notice and 1-month cure)"
        else
          "CIDTA art. 134-2 al. 2 (10% late bordereau/payment past 20-day deadline)"
      [charge .other
        name
        lateBase id (fun b => divR .down (b * rateBp) 10000)
        (event := "late withholding remittance — immediate exigibility of fiscal penalty (CIDTA art. 354 last al.)")
        (level := .central)
        (bearer := .entity)
        (statute := s!"{clause}, art. 122, & art. 354 last al. (immediate exigibility of fiscal penalties); {artRef}")]
    else []
  principalCharge ++ surchargeCharge ++ latePenaltyCharge

def whtCharges26 (g : CanonGlobal) : List Charge :=
  whtChargesOf (readWhtInput g)

def whtUnsupported26 (g : CanonGlobal) : List String :=
  let inp := readWhtInput g
  let fraudNote :=
    if inp.fraudulent then
      ["CIDTA art. 134-2 al. 4: fraudulent-manoeuvre penalties (arts. 193-2 and 303) are not modelled"]
    else []
  let art74Note :=
    if inp.article == .art74 && inp.explicitRequired == 0 && inp.grossPayment > 0 then
      ["CIDTA art. 74: payroll IRG withholding required is not derived from whtGrossPayment; supply whtRequired"]
    else []
  fraudNote ++ art74Note

def whtSurcharge26 : Family :=
  { name := "6000 retenues à la source non effectuées, majoration 25 % et exigibilité immédiate (CIDTA arts. 134-2, 354, 104)",
    covers := [.other],
    run := fun _ g _ => whtCharges26 g }

-- Unit guards covering all statutory branches (2026)

private def sumDue (cs : List Charge) : Int :=
  cs.foldl (fun acc c => acc + c.due) 0

private def baseInp : WhtInput :=
  { article := .none, grossPayment := 0, payeeResident := true, interestKind := "ordinary",
    explicitRequired := 0, withheld := 0, includePrincipal := true, lateRemittance := false,
    miseEnDemeure := false, explicitLateAmount := 0, literalCitation := false,
    supplementaryRole := false, fraudulent := false }

-- 1. Inactive baseline emits no charges
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (whtChargesOf baseInp).isEmpty

-- 2. Art. 54 / Art. 104-II-4-a resident dividends (2026 10% rate, LF 2026 art. 11): 2,000,000 DA gross
--    Purposive: 200,000 principal + 50,000 (25% surcharge) = 250,000 DA (immediate exigibility)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sumDue (whtChargesOf { baseInp with article := .art54Div, grossPayment := 2000000 }) == 250000
--    Literal (abrogated art. 54): 200,000 principal + 0 surcharge = 200,000 DA (delta = 50,000 DA)
#guard sumDue (whtChargesOf { baseInp with article := .art54Div, grossPayment := 2000000, literalCitation := true }) == 200000
--    Literal with whtIncludePrincipal := false -> 0 DA vs purposive 50,000 DA
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sumDue (whtChargesOf { baseInp with article := .art54Div, grossPayment := 2000000, includePrincipal := false }) == 50000
#guard sumDue (whtChargesOf { baseInp with article := .art54Div, grossPayment := 2000000, includePrincipal := false, literalCitation := true }) == 0

-- 3. Art. 54 / Art. 104-III non-resident individual dividends (15% rate): 2,000,000 DA gross
--    Purposive: 300,000 + 75,000 = 375,000 DA; Literal: 300,000 DA (delta = 75,000 DA)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sumDue (whtChargesOf { baseInp with article := .art54Div, grossPayment := 2000000, payeeResident := false }) == 375000
#guard sumDue (whtChargesOf { baseInp with article := .art54Div, grossPayment := 2000000, payeeResident := false, literalCitation := true }) == 300000

-- 4. Art. 33 / Art. 104-III non-resident services/royalties (24% rate): 1,000,000 DA gross -> 240,000 + 60,000 = 300,000 DA (active in both modes)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sumDue (whtChargesOf { baseInp with article := .art33, grossPayment := 1000000 }) == 300000
#guard sumDue (whtChargesOf { baseInp with article := .art33, grossPayment := 1000000, literalCitation := true }) == 300000

-- 5. Art. 60 / Art. 104-II-4-b interest: ordinary 10%, bearer 50%, household savings 1% <=50k + 10% excess
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sumDue (whtChargesOf { baseInp with article := .art60, grossPayment := 1000000 }) == 125000
#guard sumDue (whtChargesOf { baseInp with article := .art60, grossPayment := 1000000, interestKind := "bearer" }) == 625000
#guard sumDue (whtChargesOf { baseInp with article := .art60, grossPayment := 200000, interestKind := "savings" }) == 19375
#guard sumDue (whtChargesOf { baseInp with article := .art60, grossPayment := 50000, interestKind := "savings" }) == 625

-- 6. Art. 74 payroll IRG partial withholding: required 400,000, withheld 100,000 -> shortfall 300,000 + 75,000 = 375,000 DA
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sumDue (whtChargesOf { baseInp with article := .art74, explicitRequired := 400000, withheld := 100000 }) == 375000

-- 7. Full withholding remitted late (art. 134-2 al. 2: 10%; al. 3 mise en demeure: 25%)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sumDue (whtChargesOf { baseInp with article := .art54Div, grossPayment := 2000000, withheld := 200000, lateRemittance := true }) == 20000
#guard sumDue (whtChargesOf { baseInp with article := .art54Div, grossPayment := 2000000, withheld := 200000, lateRemittance := true, miseEnDemeure := true }) == 50000

-- 8. Combined under-withholding + late remittance of withheld portion (no double counting):
--    req 200,000, withheld 80,000 -> shortfall 120,000 + 30,000 (25%) + late 80,000 * 10% (8,000) = 158,000 DA
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sumDue (whtChargesOf { baseInp with article := .art54Div, grossPayment := 2000000, withheld := 80000, lateRemittance := true }) == 158000
--    Same under literal art. 54: shortfall 120,000 + 0 (no 25% surcharge) + late 8,000 = 128,000 DA
#guard sumDue (whtChargesOf { baseInp with article := .art54Div, grossPayment := 2000000, withheld := 80000, lateRemittance := true, literalCitation := true }) == 128000

-- 9. Art. 354 exigibility labels
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard exigibilityLabel true false == "immediate exigibility (CIDTA art. 354 last al.)"
#guard exigibilityLabel false false == "general role exigibility: 1st day of 3rd month (CIDTA art. 354 al. 1; art. 54 abrogated)"
#guard exigibilityLabel false true == "30-day supplementary role exigibility (CIDTA art. 354 al. 5; art. 54 abrogated)"

end DzGlobal.Y2026.Req80WhtSurcharge
