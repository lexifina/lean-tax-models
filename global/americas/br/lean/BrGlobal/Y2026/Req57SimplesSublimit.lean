import BrGlobal.Model
import TaxKernel.Global2

/-!
# Brazil 2026: Simples Nacional state ICMS/ISS sublimit excess regularisation (LC nº 123/2006)


Tax year in force: **2026 only** (wired exclusively into `BrGlobal.Y2026.Model`; 2025 untouched).

## Official held statutory sources (verified SHA-256)

1. **Lei Complementar nº 123, de 14 de dezembro de 2006** (Estatuto Nacional da Microempresa e da Empresa de Pequeno Porte)
   - Official source: Câmara dos Deputados compiled text (`https://www2.camara.leg.br/legin/fed/leicom/2006/leicomplementar-123-14-dezembro-2006-548099-normaatualizada-pl.html`), fetched `2026-11-30T13:31Z`.
   - Held copy: `exchange/law/BR/br_lcp123_camara_current.txt`, SHA-256 `ae49a6aa8ac85c14fb123da52b6895aadd2acbc408a63b55616f072cf8ce2013`.
   - 2026 continuity verified: LC nº 238/2026 (`br_lcp238_2026_planalto.txt`) amends only MEI arts. 18-A/18-C; LC nº 214/2025 art. 544 III keeps the ICMS/ISS Simples Nacional sublimit regime in force throughout 2026.
   - **Art. 3º I–II** (LC 155/2016, eff. 1/1/2018): ME `<= R$ 360.000,00`; EPP `> R$ 360.000,00` e `<= R$ 4.800.000,00`.
   - **Art. 3º § 11** (cites revoked art. 19 I–II): *"Na hipótese de o Distrito Federal, os Estados e os respectivos Municípios adotarem um dos limites previstos nos incisos I e II do caput do art. 19 e no art. 20, caso a receita bruta auferida pela empresa durante o ano-calendário de início de atividade ultrapasse 1/12 (um doze avos) do limite estabelecido multiplicado pelo número de meses de funcionamento nesse período, a empresa não poderá recolher o ICMS e o ISS na forma do Simples Nacional, relativos ao estabelecimento localizado na unidade da federação que os houver adotado, com efeitos retroativos ao início de suas atividades."*
   - **Art. 3º § 13**: *"O impedimento de que trata o § 11 não retroagirá ao início das atividades se o excesso verificado em relação à receita bruta não for superior a 20% (vinte por cento) dos respectivos limites referidos naquele parágrafo, hipótese em que os efeitos do impedimento ocorrerão no ano-calendário subsequente."*
   - **Art. 3º §§ 14–15**: domestic market (`mercado interno`) and export (`exportação`) gross receipts are tested separately against the same limits.
   - **Art. 13-A** (LC 155/2016, eff. 1/1/2018): *"Para efeito de recolhimento do ICMS e do ISS no Simples Nacional, o limite máximo de que trata o inciso II do caput do art. 3º será de R$ 3.600.000,00 (três milhões e seiscentos mil reais), observado o disposto nos §§ 11, 13, 14 e 15 do mesmo artigo, nos §§ 17 e 17-A do art. 18 e no § 4º do art. 19."*
   - **Art. 19 caput** (LC 155/2016, eff. 1/1/2018): States with GDP share <= 1% may opt for an ICMS sublimit of **`R$ 1.800.000,00`** (*"para empresas com receita bruta anual de até R$ 1.800.000,00 (um milhão e oitocentos mil reais)"*).
   - **Art. 19 incisos I, II, III**: ALL REVOKED by LC 155/2016 eff. 1/1/2018 (*"Revogado pela Lei Complementar nº 155, de 27/10/2016, produzindo efeitos a partir de 1/1/2018"*).
   - **Art. 19 § 4º** (LC 155/2016, eff. 1/1/2018): mandatory **`R$ 3.600.000,00`** ICMS/ISS sublimit for non-opting States, States with GDP share > 1%, and the Federal District.
   - **Art. 20 caput, §§ 1º & 1º-A** (LC 155/2016): State option extends to municipal ISS; existing EPP exceeding `o caput e o § 4º do art. 19` is automatically impeded from collecting ICMS/ISS in Simples Nacional from the month following the excess (§ 1º), deferred to the following calendar year if the excess does not exceed `20%` (§ 1º-A).
   - **Art. 32 §§ 1º & 3º** (§ 3º cites revoked art. 19 I–II):
     - § 1º: *"ficará sujeita ao pagamento da totalidade ou diferença dos respectivos impostos e contribuições, devidos de conformidade com as normas gerais de incidência, acrescidos, tão-somente, de juros de mora, quando efetuado antes do início de procedimento de ofício."*
     - § 3º: *"Aplica-se o disposto no caput e no § 1º em relação ao ICMS e ao ISS à empresa impedida de recolher esses impostos na forma do Simples Nacional, em face da ultrapassagem dos limites a que se referem os incisos I e II do caput do art. 19, relativamente ao estabelecimento localizado na unidade da Federação que os houver adotado."*
   - **Art. 35**: *"Aplicam-se aos impostos e contribuições devidos pela microempresa e pela empresa de pequeno porte, inscritas no Simples Nacional, as normas relativas aos juros e multa de mora e de ofício previstas para o imposto de renda, inclusive, quando for o caso, em relação ao ICMS e ao ISS."*

2. **Lei nº 9.430, de 27 de dezembro de 1996** (juros de mora, multa de mora, multa de ofício)
   - Official source: Senado Federal Legis (`https://legis.senado.leg.br/norma/551306/publicacao/34619666`).
   - Held copy: `exchange/law/BR/lei9430_senado_current.html`, SHA-256 `15eeee383e4da122eb85611afa5944ecd6722d508dce8b052d7b5a6c801aa758`.
   - **Art. 61 caput, §§ 1º–3º**: `multa de mora` = `0,33%` per day (*"trinta e três centésimos por cento, por dia de atraso"*), capped at `20%` (§ 2º: *"limitado a vinte por cento"*); `juros de mora` = accumulated Selic rate plus `1%` in the month of payment (§ 3º -> art. 5º § 3º).
   - **Art. 44 I** (Lei 11.488/2007): `multa de ofício` = `75%` (*"de 75% (setenta e cinco por cento) sobre a totalidade ou diferença de imposto ou contribuição"*).

3. **Sub-national general-regime default rates (São Paulo state and municipality, held texts)**
   - **ICMS — Estado de São Paulo**: Lei SP nº 6.374/1989 art. 34 I (`18%` internal general rate), held copy `global/americas/br/law/sp_lei6374_icms.txt`, SHA-256 `b3870d0e119a3624f2179868616e98b1b9d6012ccae576be1a6f56b909023713`.
   - **ISS — Município de São Paulo / National ceiling**: LC nº 116/2003 art. 8º II (`5%` max) and Lei SP nº 13.701/2003 art. 16 (`2%`–`5%`), held copy `global/americas/br/law/sp_lei13701_iss.txt`, SHA-256 `d7a1bc51b9cf33dbb5fbbd4c166a4b9148383bf13290f3acff8a5ba8dd9cf2de`.

## Conditions modelled vs input flags vs not modelled
| Statutory condition | Status |
|---|---|
| Entity is company with `simplesSublimitRegularisation` / `simplesSublimit` input (or flag `"simplesSublimitRegularisation"`) | Input flag (silent otherwise; bare inputs unchanged) |
| State ICMS/ISS sublimit R$ 3,600,000 (art. 13-A, art. 19 § 4º) or R$ 1,800,000 (art. 19 caput, opting <=1% GDP state) | Modelled (`stateSublimit` or `sublimitOpted1800k`) |
| Start-up proportional sublimit `1/12 * sublimit * startUpMonths` and retroactive impediment (art. 3º § 11) | Modelled (`isStartUp`, `startUpMonths`) |
| 20% excess tolerance band deferring impediment to next calendar year (art. 3º § 13, art. 20 § 1º-A) | Modelled (emits 0 regularisation + note on art. 18 §§ 17/17-A) |
| Prior-year <=20% excess carrying impediment into full 2026 (art. 20 § 1º-A, art. 3º § 13) | Input flag (`priorYearSublimitExceeded`) |
| Separate domestic vs export gross receipt ceilings (art. 3º §§ 14–15) | Modelled (`grossRevenue` / `revenue` vs `exportRevenue`; exports immune from ICMS/ISS) |
| General-regime ICMS (5111, state) and ISS (5112, local) net differential minus DAS ICMS/ISS paid (art. 32 § 1º) | Modelled (`taxKind`, `impededRevenue`, `impededMonths`, `icmsRateBp`, `icmsInputCredits`, `issRateBp`, `icmsRegularDue`, `issRegularDue`, `dasIcmsPaid`, `dasIssPaid`, `dasIcmsIssPaid`) |
| Selic interest + 1% payment-month rule (art. 32 §§ 1º/3º, art. 35; Lei 9.430/1996 art. 61 § 3º) | Modelled (`selicBp`, `includePaymentMonthOnePct`) |
| Before vs after initiation of official audit (`multa de ofício` 75%, Lei 9.430/1996 art. 44 I) | Input flag (`afterAuditStart`) |
| Statutory cross-reference reading (`purposive` interest-only vs `literal` revoked art. 19 I–II -> Lei 9.430/1996 art. 61 `multa de mora` 0.33%/day capped at 20%) | Input flag (`citationMode`: `"purposive"` | `"literal"`, or `literalArt19Citation: true`; `daysLate`) |
| Full DAS Annex I–V progressive tax calculation, monthly Selic time-series lookup, state-specific ICMS-ST/DIFAL/substitution, CGSN Resolution 140/2018 procedural deadlines | Not modelled (explicit principal/credit/Selic inputs supported; noted in `unsupported` when relevant) |

## Input keys (under `company.simplesSublimitRegularisation`, `company.simplesSublimit`, or top-level `simplesSublimitRegularisation` / `simplesSublimit`)
- `grossRevenue` / `revenue` (Int, R$): annual domestic gross receipts (`receita bruta no mercado interno`); falls back to `company.turnover`, raw `company.revenue`, or top-level `revenue`.
- `exportRevenue` (Int, R$, default `0`): annual export gross receipts tested separately against `effSublimit` (art. 3º §§ 14–15).
- `stateSublimit` (Int, R$, default `3600000`, or `1800000` if `sublimitOpted1800k = true`): state ICMS/ISS sublimit in R$.
- `sublimitOpted1800k` (Bool, default `false`): state with GDP share <= 1% opting for R$ 1,800,000 sublimit (art. 19 caput).
- `isStartUp` (Bool, default `false`): calendar year of commencement of activities (art. 3º § 11).
- `startUpMonths` (Nat, 1..12, default `12`): active months in start-up year (`1/12` per month).
- `priorYearSublimitExceeded` (Bool, default `false`): prior calendar year exceeded sublimit by <= 20%, causing full-year 2026 impediment (art. 20 § 1º-A / art. 3º § 13).
- `impededRevenue` (Int, R$, optional): explicit domestic revenue subject to general-regime ICMS/ISS regularisation.
- `impededMonths` (Nat, 1..12, optional): number of impeded months in 2026 for an existing EPP exceeding > 20% mid-year (art. 20 § 1º).
- `taxKind` (String, `"icms"` | `"iss"` | `"both"`, default `"icms"`): tax(es) being regularised.
- `icmsRateBp` (Int, bp, default `1800`): general-regime ICMS rate in basis points (default 18% SP Lei 6.374/1989 art. 34 I).
- `icmsInputCredits` (Int, R$, default `0`): non-cumulative ICMS input tax credits under general regime (CF art. 155 § 2º I; LC 87/1996 art. 20).
- `icmsRegularDue` (Int, R$, optional): explicit general-regime ICMS due before deducting DAS ICMS paid.
- `issRateBp` (Int, bp, default `500`): general-regime ISS rate in basis points (default 5% LC 116/2003 art. 8º II / SP Lei 13.701/2003 art. 16).
- `issRegularDue` (Int, R$, optional): explicit general-regime ISS due before deducting DAS ISS paid.
- `dasIcmsPaid` (Int, R$, default `0`): ICMS already collected inside Simples Nacional DAS for impeded periods.
- `dasIssPaid` (Int, R$, default `0`): ISS already collected inside Simples Nacional DAS for impeded periods.
- `dasIcmsIssPaid` (Int, R$, default `0`): combined ICMS/ISS already collected inside DAS (applied when separate fields are 0).
- `selicBp` (Int, bp, default `0`): accumulated Selic rate over the delay period in basis points.
- `includePaymentMonthOnePct` (Bool, default `true`): add 1% (`100` bp) for the payment month whenever `daysLate > 0 || selicBp > 0` (Lei 9.430/1996 art. 61 § 3º & art. 5º § 3º).
- `daysLate` (Nat, default `0`): days past statutory due date for `multa de mora` (Lei 9.430/1996 art. 61: 0.33%/day capped at 20% at day 61).
- `afterAuditStart` (Bool, default `false`): true if payment occurs after initiation of official audit (`procedimento de ofício`), triggering 75% `multa de ofício` (Lei 9.430/1996 art. 44 I).
- `citationMode` (String, `"purposive"` | `"literal"`, default `"purposive"`) or `literalArt19Citation` (Bool, default `false`):
  - `"purposive"`: art. 32 § 3º read as referring to active art. 19 caput / § 4º / art. 13-A -> interest-only regularisation (`multa de mora = 0`) before audit.
  - `"literal"`: art. 32 § 3º literally cites revoked art. 19 incisos I–II (revoked by LC 155/2016 eff. 1/1/2018) -> penalty waiver has no active target -> Lei 9.430/1996 art. 61 `multa de mora` (0.33%/day, cap 20%) applies before audit.
- `includePrincipal` (Bool, default `true`): include the principal ICMS/ISS differential charge alongside interest and applicable penalties.
-/

namespace BrGlobal.Y2026.Req57SimplesSublimit
open TaxKernel TaxKernel.Global

/-- Statutory constants (LC nº 123/2006, 2026 in force). -/
def sublimitMandatory : Int := 3600000  -- LC 123/2006 art. 13-A; art. 19 § 4º
def sublimitOptIn     : Int := 1800000  -- LC 123/2006 art. 19 caput (states <= 1% GDP)
def eppCeiling        : Int := 4800000  -- LC 123/2006 art. 3º II (general EPP ceiling)
def defaultIcmsBp     : Int := 1800     -- SP Lei 6.374/1989 art. 34 I (18%)
def defaultIssBp      : Int := 500      -- LC 116/2003 art. 8º II / SP Lei 13.701/2003 art. 16 (5%)
def multaMoraDayBp    : Int := 33       -- Lei 9.430/1996 art. 61 caput (0.33%/day)
def multaMoraCapBp    : Int := 2000     -- Lei 9.430/1996 art. 61 § 2º (20% cap)
def multaOficioBp     : Int := 7500     -- Lei 9.430/1996 art. 44 I (75%)
def paymentMonthBp    : Int := 100      -- Lei 9.430/1996 art. 61 § 3º / art. 5º § 3º (+1%)

inductive TaxKind where
  | icms | iss | both
  deriving Repr, DecidableEq, BEq, Inhabited

inductive CitationMode where
  | purposive | literal
  deriving Repr, DecidableEq, BEq, Inhabited

inductive ImpedimentStatus where
  | none
  | deferredNextYear      -- art. 3º § 13 or art. 20 § 1º-A (excess <= 20%)
  | retroactiveStartUp    -- art. 3º § 11 (start-up excess > 20%)
  | midYearExisting       -- art. 20 § 1º (existing EPP excess > 20%)
  | priorYearCarryover    -- art. 20 § 1º-A / art. 3º § 13 (prior year <= 20% excess)
  deriving Repr, DecidableEq, BEq, Inhabited

structure Input where
  grossRevenue              : Int := 0
  exportRevenue             : Int := 0
  stateSublimit             : Int := sublimitMandatory
  isStartUp                 : Bool := false
  startUpMonths             : Nat := 12
  priorYearSublimitExceeded : Bool := false
  impededRevenue?           : Option Int := none
  impededMonths?            : Option Nat := none
  taxKind                   : TaxKind := .icms
  icmsRateBp                : Int := defaultIcmsBp
  icmsInputCredits          : Int := 0
  icmsRegularDue?           : Option Int := none
  issRateBp                 : Int := defaultIssBp
  issRegularDue?            : Option Int := none
  dasIcmsPaid               : Int := 0
  dasIssPaid                : Int := 0
  dasIcmsIssPaid            : Int := 0
  selicBp                   : Int := 0
  includePaymentMonthOnePct : Bool := true
  daysLate                  : Nat := 0
  afterAuditStart           : Bool := false
  citationMode              : CitationMode := .purposive
  includePrincipal          : Bool := true
  deriving Repr, Inhabited

structure Result where
  effSublimit    : Int
  status         : ImpedimentStatus
  impededRevenue : Int
  icmsDiff       : Int
  issDiff        : Int
  interestBp     : Int
  icmsInterest   : Int
  issInterest    : Int
  penaltyBp      : Int
  isAuditPenalty : Bool
  icmsPenalty    : Int
  issPenalty     : Int
  exceedsEppCap  : Bool
  deriving Repr, DecidableEq, BEq, Inhabited

/-- Clamp active months to 1..12 for art. 3º § 11 proportional sublimit. -/
def clampMonths (m : Nat) : Nat :=
  if m == 0 then 1 else if m > 12 then 12 else m

/-- Effective sublimit: `stateSublimit * startUpMonths / 12` for a start-up (art. 3º § 11),
    otherwise `stateSublimit` (art. 13-A / art. 19 caput & § 4º). -/
def effectiveSublimit (inp : Input) : Int :=
  let base := pos inp.stateSublimit
  if inp.isStartUp then
    base * Int.ofNat (clampMonths inp.startUpMonths) / 12
  else
    base

/-- Effective EPP general ceiling (art. 3º II & § 10: R$ 4,800,000, proportional for start-up). -/
def effectiveEppCeiling (inp : Input) : Int :=
  if inp.isStartUp then
    eppCeiling * Int.ofNat (clampMonths inp.startUpMonths) / 12
  else
    eppCeiling

/-- Exact integer test for > 20% excess over `lim`: `rev * 100 > lim * 120`. -/
def exceedsByMoreThan20Pct (rev lim : Int) : Bool :=
  lim > 0 && rev * 100 > lim * 120

/-- Exact integer test for > 0% and <= 20% excess over `lim`. -/
def within20PctBand (rev lim : Int) : Bool :=
  lim > 0 && rev > lim && rev * 100 ≤ lim * 120

/-- Determine statutory impediment status from domestic and export gross receipts (art. 3º §§ 11, 13–15; art. 20 §§ 1º, 1º-A). -/
def classifyStatus (inp : Input) (effLim : Int) : ImpedimentStatus :=
  let dom := pos inp.grossRevenue
  let exp := pos inp.exportRevenue
  let over20 := exceedsByMoreThan20Pct dom effLim || exceedsByMoreThan20Pct exp effLim
  let in20   := within20PctBand dom effLim || within20PctBand exp effLim
  if over20 then
    if inp.isStartUp then .retroactiveStartUp else .midYearExisting
  else if inp.priorYearSublimitExceeded then
    .priorYearCarryover
  else if in20 then
    .deferredNextYear
  else
    .none

/-- Lei 9.430/1996 art. 61 caput & § 2º: `multa de mora` = 0.33%/day, capped at 20% (reached at day 61). -/
def multaMoraBp (daysLate : Nat) : Int :=
  let raw := Int.ofNat daysLate * multaMoraDayBp
  if raw > multaMoraCapBp then multaMoraCapBp else raw

/-- Total interest rate in basis points: accumulated Selic + 1% in payment month (Lei 9.430/1996 art. 61 § 3º & art. 5º § 3º). -/
def totalInterestBp (inp : Input) : Int :=
  let s := pos inp.selicBp
  let add1 := if inp.includePaymentMonthOnePct && (inp.daysLate > 0 || s > 0) then paymentMonthBp else 0
  s + add1

/-- Compute ICMS/ISS sublimit excess regularisation under LC 123/2006 arts. 3 §§ 11/13–15, 13-A, 19, 20, 32 §§ 1/3, 35
    and Lei 9.430/1996 arts. 61 & 44 I. -/
def compute (inp : Input) : Result :=
  let effLim := effectiveSublimit inp
  let st := classifyStatus inp effLim
  let dom := pos inp.grossRevenue
  let exp := pos inp.exportRevenue
  let eppLim := effectiveEppCeiling inp
  let exceedsEpp := dom > eppLim || exp > eppLim
  match st with
  | .none | .deferredNextYear =>
    { effSublimit := effLim, status := st, impededRevenue := 0,
      icmsDiff := 0, issDiff := 0, interestBp := 0,
      icmsInterest := 0, issInterest := 0, penaltyBp := 0,
      isAuditPenalty := false, icmsPenalty := 0, issPenalty := 0,
      exceedsEppCap := exceedsEpp }
  | .retroactiveStartUp | .midYearExisting | .priorYearCarryover =>
    let impRev : Int :=
      match inp.impededRevenue? with
      | some r => pos r
      | none =>
        match st with
        | .retroactiveStartUp => dom
        | .priorYearCarryover =>
          match inp.impededMonths? with
          | some m => dom * Int.ofNat (clampMonths m) / 12
          | none   => dom
        | .midYearExisting =>
          match inp.impededMonths? with
          | some m => dom * Int.ofNat (clampMonths m) / 12
          | none   => pos (dom - effLim)
        | _ => 0
    let wantIcms := inp.taxKind == .icms || inp.taxKind == .both
    let wantIss  := inp.taxKind == .iss  || inp.taxKind == .both
    let icmsGross : Int :=
      match inp.icmsRegularDue? with
      | some d => pos d
      | none =>
        if wantIcms then pos (divR .down (impRev * pos inp.icmsRateBp) BP - pos inp.icmsInputCredits)
        else 0
    let issGross : Int :=
      match inp.issRegularDue? with
      | some d => pos d
      | none =>
        if wantIss then divR .down (impRev * pos inp.issRateBp) BP
        else 0
    -- Deduct ICMS/ISS already paid inside Simples Nacional DAS for impeded periods (art. 32 § 1º "diferença")
    let (dasIcms, dasIss) : Int × Int :=
      if inp.dasIcmsPaid > 0 || inp.dasIssPaid > 0 then
        (pos inp.dasIcmsPaid, pos inp.dasIssPaid)
      else
        let comb := pos inp.dasIcmsIssPaid
        match inp.taxKind with
        | .icms => (comb, 0)
        | .iss  => (0, comb)
        | .both =>
          let toIcms := if comb ≤ icmsGross then comb else icmsGross
          (toIcms, pos (comb - toIcms))
    let icmsDiff := pos (icmsGross - dasIcms)
    let issDiff  := pos (issGross - dasIss)
    let intBp    := totalInterestBp inp
    let icmsInt  := divR .down (icmsDiff * intBp) BP
    let issInt   := divR .down (issDiff  * intBp) BP
    let (penBp, isAudit) : Int × Bool :=
      if inp.afterAuditStart then
        (multaOficioBp, true)
      else
        match inp.citationMode with
        | .purposive => (0, false)
        | .literal   => (multaMoraBp inp.daysLate, false)
    let icmsPen := divR .down (icmsDiff * penBp) BP
    let issPen  := divR .down (issDiff  * penBp) BP
    { effSublimit := effLim, status := st, impededRevenue := impRev,
      icmsDiff, issDiff, interestBp := intBp,
      icmsInterest := icmsInt, issInterest := issInt,
      penaltyBp := penBp, isAuditPenalty := isAudit,
      icmsPenalty := icmsPen, issPenalty := issPen,
      exceedsEppCap := exceedsEpp }

/-! ### Private JSON parsing helpers (reading company record + optional regularisation object) -/

private def objField? (j : Lean.Json) (k : String) : Option Lean.Json :=
  match j.getObjVal? k with
  | .ok v => match v with | .null => none | _ => some v
  | .error _ => none

private def asInt? (j : Lean.Json) : Option Int :=
  match j with
  | .num n => some (n.mantissa / (10 ^ n.exponent))
  | _ => none

private def asBool? (j : Lean.Json) : Option Bool :=
  match j with
  | .bool b => some b
  | _ => none

private def asStr? (j : Lean.Json) : Option String :=
  match j with
  | .str s => some s
  | _ => none

private def optInt? (j : Lean.Json) (k : String) : Option Int :=
  objField? j k >>= asInt?

private def optNat? (j : Lean.Json) (k : String) : Option Nat :=
  (optInt? j k).bind fun i => if i ≥ 0 then some i.toNat else none

private def optBool? (j : Lean.Json) (k : String) : Option Bool :=
  objField? j k >>= asBool?

private def optStr? (j : Lean.Json) (k : String) : Option String :=
  objField? j k >>= asStr?

private def parseTaxKind (s : String) : TaxKind :=
  match s.toLower with
  | "iss"  => .iss
  | "both" | "icms_iss" | "icms+iss" => .both
  | _      => .icms

private def parseCitationMode (cfg : Lean.Json) : CitationMode :=
  match optBool? cfg "literalArt19Citation" with
  | some true => .literal
  | _ =>
    match (optStr? cfg "citationMode").map String.toLower with
    | some "literal" | some "strict" | some "revoked_art19" => .literal
    | _ => .purposive

private def companyJson (g : CanonGlobal) : Lean.Json :=
  match objField? g.raw "company" with
  | some c => c
  | none => Lean.Json.mkObj []

/-- Locate explicit Simples Nacional sublimit regularisation payload, if any.
    Returns `none` for bare company lines (such as `BR_simp123` without regularisation keys)
    so existing BR corporate models remain completely unaffected. -/
private def cfgJson? (g : CanonGlobal) : Option Lean.Json :=
  if g.entity != .company then none
  else
    let coJ := companyJson g
    let hasFlag := g.company.flags.any (fun f =>
      let lf := f.toLower
      lf == "simplessublimitregularisation" || lf == "simplessublimit")
    let rawCfg? :=
      objField? coJ "simplesSublimitRegularisation"
        <|> objField? coJ "simplesSublimit"
        <|> objField? g.raw "simplesSublimitRegularisation"
        <|> objField? g.raw "simplesSublimit"
    match rawCfg? with
    | some (.bool false) => none
    | some (.bool true)  => some coJ
    | some v             => some v
    | none               => if hasFlag then some coJ else none

private def parseInput? (g : CanonGlobal) : Option Input :=
  match cfgJson? g with
  | none => none
  | some cfg =>
    let coJ := companyJson g
    let grossRev : Int :=
      (optInt? cfg "grossRevenue")
        <|> (optInt? cfg "revenue")
        <|> (if g.company.turnover > 0 then some g.company.turnover else none)
        <|> (optInt? coJ "revenue")
        <|> (optInt? g.raw "revenue")
        |>.getD 0
    let opted1800 := (optBool? cfg "sublimitOpted1800k").getD false
    let subLim : Int :=
      (optInt? cfg "stateSublimit").getD (if opted1800 then sublimitOptIn else sublimitMandatory)
    let stMonths? := optNat? cfg "startUpMonths"
    let isSU : Bool := (optBool? cfg "isStartUp").getD (match stMonths? with | some m => m < 12 | none => false)
    let stMonths : Nat := stMonths?.getD 12
    some {
      grossRevenue              := grossRev,
      exportRevenue             := (optInt? cfg "exportRevenue").getD 0,
      stateSublimit             := subLim,
      isStartUp                 := isSU,
      startUpMonths             := stMonths,
      priorYearSublimitExceeded := (optBool? cfg "priorYearSublimitExceeded").getD false,
      impededRevenue?           := optInt? cfg "impededRevenue",
      impededMonths?            := optNat? cfg "impededMonths",
      taxKind                   := parseTaxKind ((optStr? cfg "taxKind").getD "icms"),
      icmsRateBp                := (optInt? cfg "icmsRateBp").getD defaultIcmsBp,
      icmsInputCredits          := (optInt? cfg "icmsInputCredits").getD 0,
      icmsRegularDue?           := optInt? cfg "icmsRegularDue",
      issRateBp                 := (optInt? cfg "issRateBp").getD defaultIssBp,
      issRegularDue?            := optInt? cfg "issRegularDue",
      dasIcmsPaid               := (optInt? cfg "dasIcmsPaid").getD 0,
      dasIssPaid                := (optInt? cfg "dasIssPaid").getD 0,
      dasIcmsIssPaid            := (optInt? cfg "dasIcmsIssPaid").getD 0,
      selicBp                   := (optInt? cfg "selicBp").getD 0,
      includePaymentMonthOnePct := (optBool? cfg "includePaymentMonthOnePct").getD true,
      daysLate                  := (optNat? cfg "daysLate").getD 0,
      afterAuditStart           := (optBool? cfg "afterAuditStart").getD false,
      citationMode              := parseCitationMode cfg,
      includePrincipal          := (optBool? cfg "includePrincipal").getD true
    }

private def statusCitation (st : ImpedimentStatus) (effLim : Int) : String :=
  match st with
  | .retroactiveStartUp => s!"LC 123/2006 art. 3º § 11 (retroactive start-up excess > 20% over proportional sublimit R$ {effLim})"
  | .midYearExisting    => s!"LC 123/2006 art. 20 § 1º (mid-year excess > 20% over sublimit R$ {effLim})"
  | .priorYearCarryover => s!"LC 123/2006 art. 20 § 1º-A / art. 3º § 13 (prior-year excess <= 20% over sublimit R$ {effLim}; impeded in 2026)"
  | .deferredNextYear   => s!"LC 123/2006 art. 3º § 13 / art. 20 § 1º-A (excess <= 20% over sublimit R$ {effLim}; deferred to 2027)"
  | .none               => s!"LC 123/2006 arts. 13-A, 19 (within sublimit R$ {effLim})"

private def taxCharges (inp : Input) (res : Result) (oecd : Oecd) (level : Level) (label : String)
    (diff intAmt penAmt : Int) : List Charge :=
  if diff ≤ 0 then []
  else
    let stCit := statusCitation res.status res.effSublimit
    let prinCh : List Charge :=
      if inp.includePrincipal then
        [flatCharge oecd
          s!"Simples Nacional — regularização {label} (diferença principal)"
          diff
          (event := "year") (level := level) (bearer := .entity) (base := res.impededRevenue)
          (statute := s!"{stCit}; LC 123/2006 arts. 13-A, 19, 20, 32 §§ 1º e 3º (general-regime {label} differential net of DAS {label} paid)")]
      else []
    let intCh : List Charge :=
      if intAmt > 0 then
        [flatCharge oecd
          s!"Simples Nacional — regularização {label} (juros de mora Selic)"
          intAmt
          (event := "year") (level := level) (bearer := .entity) (base := diff)
          (statute := s!"LC 123/2006 arts. 32 §§ 1º e 3º, 35; Lei 9.430/1996 art. 61 § 3º e art. 5º § 3º (juros de mora {res.interestBp} bp on {label} differential)")]
      else []
    let penCh : List Charge :=
      if penAmt > 0 then
        if res.isAuditPenalty then
          [flatCharge oecd
            s!"Simples Nacional — regularização {label} (multa de ofício 75%)"
            penAmt
            (event := "year") (level := level) (bearer := .entity) (base := diff)
            (statute := s!"LC 123/2006 arts. 32 § 1º (post-audit), 35; Lei 9.430/1996 art. 44 I (multa de ofício 75% = {res.penaltyBp} bp on {label} differential)")]
        else
          [flatCharge oecd
            s!"Simples Nacional — regularização {label} (multa de mora, remissão revogada art. 19 I-II)"
            penAmt
            (event := "year") (level := level) (bearer := .entity) (base := diff)
            (statute := s!"LC 123/2006 art. 32 § 3º literal reading (cites revoked art. 19 incisos I e II, LC 155/2016) & art. 35; Lei 9.430/1996 art. 61 caput e §§ 1º-2º (multa de mora 0.33%/day capped at 20%: {res.penaltyBp} bp for {inp.daysLate} days)")]
      else []
    prinCh ++ intCh ++ penCh

def charges (_args : List String) (g : CanonGlobal) (_prev : List Charge) : List Charge :=
  match parseInput? g with
  | none => []
  | some inp =>
    let res := compute inp
    taxCharges inp res .vat .state "ICMS" res.icmsDiff res.icmsInterest res.icmsPenalty
      ++ taxCharges inp res .salesTax .local "ISS" res.issDiff res.issInterest res.issPenalty

/-- Family wired into `BrGlobal.Y2026.Model.plan.extra` (2026 only). -/
def family : Family :=
  { name := "5111/5112 Simples Nacional state ICMS/ISS sublimit excess regularisation (LC 123/2006 arts. 3 § 11, 13-A, 19, 20, 32 § 3)",
    covers := [],
    run := charges }

/-- Statutory notes emitted in `unsupported` when deferred tolerance band, literal revoked-citation mode,
    or federal EPP ceiling excess applies. -/
def unsupported (g : CanonGlobal) : List String :=
  match parseInput? g with
  | none => []
  | some inp =>
    let res := compute inp
    let n1 :=
      if res.status == .deferredNextYear then
        [s!"LC 123/2006 art. 3º § 13 / art. 20 § 1º-A: excess over sublimit R$ {res.effSublimit} is <= 20% (impediment deferred to 2027); art. 18 §§ 17 e 17-A maximum Anexo I-V ICMS/ISS bracket rate inside DAS is not modelled"]
      else []
    let n2 :=
      if inp.citationMode == .literal then
        ["LC 123/2006 arts. 3º § 11 & 32 § 3º literal statutory reading: both provisions cite revoked incisos I e II do caput do art. 19 (revoked by LC 155/2016, eff. 1/1/2018); under literal reading art. 32 § 3º interest-only waiver has no active target, subjecting pre-audit ICMS/ISS regularisation to Lei 9.430/1996 art. 61 multa de mora (0.33%/day, cap 20%)"]
      else []
    let n3 :=
      if res.exceedsEppCap then
        [s!"LC 123/2006 art. 3º II / art. 30 IV: gross receipts exceed general Simples Nacional EPP ceiling R$ {effectiveEppCeiling inp}; federal Simples exclusion (IRPJ/CSLL/PIS/COFINS/CPP) is separate from ICMS/ISS sublimit regularisation"]
      else []
    n1 ++ n2 ++ n3

/-! ### Unit tests (`#guard`) verifying statutory figures against LC 123/2006 and Lei 9.430/1996 -/

-- 1. Within mandatory R$ 3,600,000 sublimit: no impediment, 0 due
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (compute { grossRevenue := 3600000 }).status == .none
#guard (compute { grossRevenue := 3600000 }).icmsDiff == 0

-- 2. R$ 4,000,000 existing EPP under mandatory R$ 3,600,000 sublimit: +11.11% <= 20% tolerance (art. 20 § 1º-A -> deferred)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (compute { grossRevenue := 4000000 }).status == .deferredNextYear
#guard (compute { grossRevenue := 4000000 }).icmsDiff == 0
-- Boundary: exactly +20% (R$ 4,320,000) stays deferred; R$ 4,320,001 triggers mid-year impediment
#guard (compute { grossRevenue := 4320000 }).status == .deferredNextYear
#guard (compute { grossRevenue := 4320001 }).status == .midYearExisting

-- 3. Purposive vs Literal revoked art. 19 I-II on R$ 100,000 ICMS differential (61 days late, 10% Selic + 1% = 11%)
--    Purposive (art. 32 §§ 1 & 3 interest-only): principal 100,000 + interest 11,000 + penalty 0 = 111,000
--    Literal (revoked art. 19 I-II -> Lei 9.430 art. 61 20% cap): principal 100,000 + interest 11,000 + penalty 20,000 = 131,000
--    Delta = R$ 20,000 (~USD 3,800/yr)
private def casePurposive : Result := compute {
  grossRevenue := 4000000, stateSublimit := sublimitOptIn,
  impededRevenue? := some 1000000, icmsRateBp := 1800, icmsInputCredits := 80000,
  selicBp := 1000, daysLate := 61, citationMode := .purposive }
private def caseLiteral : Result := compute {
  grossRevenue := 4000000, stateSublimit := sublimitOptIn,
  impededRevenue? := some 1000000, icmsRateBp := 1800, icmsInputCredits := 80000,
  selicBp := 1000, daysLate := 61, citationMode := .literal }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard casePurposive.status == .midYearExisting
#guard casePurposive.icmsDiff == 100000
#guard casePurposive.interestBp == 1100
#guard casePurposive.icmsInterest == 11000
#guard casePurposive.icmsPenalty == 0

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard caseLiteral.icmsDiff == 100000
#guard caseLiteral.icmsInterest == 11000
#guard caseLiteral.penaltyBp == 2000
#guard caseLiteral.icmsPenalty == 20000
#guard caseLiteral.icmsPenalty - casePurposive.icmsPenalty == 20000

-- 4. Lei 9.430/1996 art. 61 daily accrual before 20% cap: 30 days = 990 bp (9.90%), 60 days = 1980 bp, 61 days = 2000 bp cap
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard multaMoraBp 0 == 0
#guard multaMoraBp 30 == 990
#guard multaMoraBp 60 == 1980
#guard multaMoraBp 61 == 2000
#guard multaMoraBp 120 == 2000

-- 5. Post-audit regularisation (art. 32 § 1 "antes do início de procedimento de ofício"; Lei 9.430/1996 art. 44 I): 75% multa de ofício
private def caseAudit : Result := compute {
  grossRevenue := 4000000, stateSublimit := sublimitOptIn,
  icmsRegularDue? := some 100000, selicBp := 1000, daysLate := 61, afterAuditStart := true }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard caseAudit.isAuditPenalty == true
#guard caseAudit.penaltyBp == 7500
#guard caseAudit.icmsPenalty == 75000

-- 6. Start-up proportional sublimit (art. 3º § 11): 6 active months -> R$ 3,600,000 * 6/12 = R$ 1,800,000; 20% ceiling = R$ 2,160,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard effectiveSublimit { stateSublimit := 3600000, isStartUp := true, startUpMonths := 6 } == 1800000
#guard (compute { grossRevenue := 2160000, isStartUp := true, startUpMonths := 6 }).status == .deferredNextYear
#guard (compute { grossRevenue := 2160001, isStartUp := true, startUpMonths := 6 }).status == .retroactiveStartUp
-- Retroactive start-up defaults impededRevenue to full grossRevenue (from start of activities)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (compute { grossRevenue := 4000000, isStartUp := true, startUpMonths := 6, taxKind := .iss, issRateBp := 500, dasIssPaid := 100000 }).issDiff == 100000

-- 7. Separate export ceiling (art. 3º §§ 14-15): R$ 3,000,000 domestic + R$ 3,000,000 export both <= R$ 3,600,000 -> no impediment
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (compute { grossRevenue := 3000000, exportRevenue := 3000000 }).status == .none
-- Export exceeding > 20% (R$ 4,500,000) triggers impediment on domestic operations (exports themselves not taxed)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (compute { grossRevenue := 1000000, exportRevenue := 4500000, impededMonths? := some 6 }).status == .midYearExisting
#guard (compute { grossRevenue := 1000000, exportRevenue := 4500000, impededMonths? := some 6 }).impededRevenue == 500000

-- 8. Combined ICMS + ISS regularisation (taxKind := .both) with combined DAS credit
private def caseBoth : Result := compute {
  grossRevenue := 4500000, priorYearSublimitExceeded := false, impededRevenue? := some 1000000,
  taxKind := .both, icmsRateBp := 1800, icmsInputCredits := 100000, issRateBp := 500,
  dasIcmsIssPaid := 30000, selicBp := 900, daysLate := 61, citationMode := .literal }
-- ICMS gross = 180,000 - 100,000 = 80,000; minus 30,000 DAS = 50,000; ISS gross = 50,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard caseBoth.icmsDiff == 50000
#guard caseBoth.issDiff == 50000
#guard caseBoth.interestBp == 1000
#guard caseBoth.icmsInterest == 5000 && caseBoth.issInterest == 5000
#guard caseBoth.icmsPenalty == 10000 && caseBoth.issPenalty == 10000

-- 9. Prior-year <=20% excess carrying full-year impediment into 2026 (art. 20 § 1º-A)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (compute { grossRevenue := 3000000, priorYearSublimitExceeded := true, taxKind := .iss, issRateBp := 500 }).status == .priorYearCarryover
#guard (compute { grossRevenue := 3000000, priorYearSublimitExceeded := true, taxKind := .iss, issRateBp := 500 }).issDiff == 150000


-- 10. Opt-in R$ 1,800,000 sublimit boundary (art. 19 caput): +20% = R$ 2,160,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (compute { grossRevenue := 2160000, stateSublimit := sublimitOptIn }).status == .deferredNextYear
#guard (compute { grossRevenue := 2160001, stateSublimit := sublimitOptIn }).status == .midYearExisting

-- 11. EPP general ceiling check (art. 3º II: R$ 4,800,000) & includePaymentMonthOnePct := false
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (compute { grossRevenue := 4800000 }).exceedsEppCap == false
#guard (compute { grossRevenue := 4800001 }).exceedsEppCap == true
#guard totalInterestBp { selicBp := 1000, daysLate := 61, includePaymentMonthOnePct := false } == 1000
#guard totalInterestBp { selicBp := 0, daysLate := 0, includePaymentMonthOnePct := true } == 0

end BrGlobal.Y2026.Req57SimplesSublimit
