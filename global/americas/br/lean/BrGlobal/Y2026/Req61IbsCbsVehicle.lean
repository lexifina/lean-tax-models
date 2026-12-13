import TaxKernel.Global2
import BrGlobal.Consumption

/-!
# Brazil (2026): IBS and CBS Zero-Rate Vehicle Purchase Exemption for Disabled Buyers
(LC nº 214/2025 arts. 12, 149–155, 343, 346, 348, 544, as amended by LC nº 227/2026 arts. 174, 181, 182)

Tax year: **2026 only** (2025 model untouched; LC 214/2025 art. 544 VI
places arts. 149–155 and 343–348 in effect from 1 January 2026).

## Official Statutory Sources (fetched 2026-12-04, Senado Federal Legis)

1. **Lei Complementar nº 214, de 16 de janeiro de 2025** (DOU Edição Extra nº 11-B de 16/01/2025):
   - URL: `https://legis.senado.leg.br/norma/40180341/publicacao/40181429`
   - SHA-256 (fetched HTML): `cc78f94f664c5e1717da540582ca1907215867e285fa950f1534f49890ada8b0`
   - Veto Parcialmente Rejeitado (DOU 02/07/2025, `norma/40180341/publicacao/41101286`,
     SHA-256 `c9937426a111b78b93a0889ffe6966df38a2aeb3ad67e72cbad881e84f20537f`): affects art. 26 only.
2. **Lei Complementar nº 227, de 13 de janeiro de 2026** (DOU 14/01/2026):
   - URL: `https://legis.senado.leg.br/norma/42042119/publicacao/42256084`
   - SHA-256 (fetched HTML): `c1cfd9ee5e45e4130a5295cbf17744e8bb1d3b6c4c507fce37fdae0889e99408`
   - Republicação parcial (DOU 15/01/2026, `publicacao/42528971`,
     SHA-256 `9fa04f9fd141b1bf6a62c0484cc8efa2273a3f72bcde0567d29c7b63b735f0c1`, art. 293 § 4º I only) and
     Retificação (DOU 23/01/2026, `publicacao/42694069`,
     SHA-256 `456567db6457eb570d0afdc718fe9116509554cde289f12ba64228bb34a3e1f2`, art. 172 only).

## Verbatim Statutory Provisions & Figures (in force in 2026)

- **Zero-rate vehicle purchase (LC 214/2025 art. 149 caput & II, eff. 01/01/2026 per art. 544 VI)**:
  *"Ficam reduzidas a zero as alíquotas do IBS e da CBS incidentes sobre a venda de automóveis de passageiros de
  fabricação nacional de, no mínimo, 4 (quatro) portas, inclusive a de acesso ao bagageiro, quando adquiridos por:
  ... II – pessoas com: a) deficiência física, visual ou auditiva; b) deficiência mental severa ou profunda; ou
  c) transtorno do espectro autista, com prejuízos na comunicação social e em padrões restritos ou repetitivos de
  comportamento de nível moderado ou grave, nos termos da legislação relativa à matéria."*
- **Price ceiling R$ 200,000.00 & benefit cap R$ 100,000.00 (LC 214/2025 art. 149 § 2º II, amended by LC 227/2026
  art. 174, eff. 14/01/2026 per LC 227/2026 art. 182 III)**:
  *"II – na hipótese do inciso II do caput deste artigo, a automóvel cujo preço de venda ao consumidor, incluídos os
  tributos incidentes caso não houvesse as reduções e não incluídos os custos necessários para a adaptação a que se
  refere o § 3º deste artigo, não seja superior a R$ 200.000,00 (duzentos mil reais), limitado o benefício ao valor
  da operação de até R$ 100.000,00 (cem mil reais)."*
  (Annual indexation: LC 214/2025 art. 149 § 6º provides Jan 1 FIPE index updates via joint MF/CGIBS act; for 2026
  LC 227/2026 enacted on 13/01/2026 directly sets R$ 200,000.00 and R$ 100,000.00.)
- **Revoked cross-reference (LC 227/2026 art. 174 & art. 181 V "h", eff. 14/01/2026)**:
  *"§ 3º (Revogado)."* / *"Art. 181. Revogam-se: ... V – os seguintes dispositivos da Lei Complementar nº 214, de 16
  de janeiro de 2025: ... h) o § 3º do art. 149;"*
  Original LC 214/2025 art. 149 § 3º defined *"adaptações aquelas necessárias para viabilizar a condução e não
  ofertadas ao público em geral"*. Because LC 227/2026 revoked § 3º while keeping the text *"a adaptação a que se
  refere o § 3º deste artigo"* in § 2º II, the cross-reference points to a revoked paragraph. Both readings are
  explicitly modelled via `citationMode` (`"purposive"` vs `"literal"`).
- **3-year interval & total-loss waiver (LC 214/2025 art. 152 II, amended by LC 227/2026 art. 174, & par. único)**:
  *"II – na hipótese do inciso II do caput do art. 149 desta Lei Complementar, em intervalos não inferiores a 3
  (três) anos."* / *"Parágrafo único. Nas hipóteses de perda total ou desaparecimento por furto ou roubo do
  automóvel, as reduções de alíquotas podem ser usufruídas a qualquer tempo."*
- **Prior recognition (LC 214/2025 art. 153)**:
  *"O direito às reduções de alíquotas de que trata o art. 149 desta Lei Complementar será reconhecido pela
  administração tributária estadual ou distrital de domicílio do requerente e pela RFB, mediante prévia verificação
  de que o adquirente preenche os requisitos previstos nesta Seção."*
- **Optional accessories taxed normally (LC 214/2025 art. 154)**:
  *"Os tributos incidirão normalmente sobre quaisquer acessórios opcionais que não sejam equipamentos originais do
  automóvel adquirido."*
- **Early resale recapture (LC 214/2025 art. 155)**:
  *"A alienação do automóvel adquirido nos termos desta Seção que ocorrer em intervalos inferiores aos definidos no
  art. 152, contados da data de sua aquisição, a pessoas que não tenham o reconhecimento do direito de que trata o
  art. 153 desta Lei Complementar acarretará o pagamento pelo alienante dos tributos dispensados, atualizados na
  forma prevista na legislação tributária."* (§ 2º exempts insurer transfer on total loss/theft, death, and fiduciary
  guarantee.)
- **Tax base excluding IBS/CBS/ICMS/ISS/PIS/COFINS/IPI (LC 214/2025 art. 12 caput & § 2º I, II, V)**:
  *"A base de cálculo do IBS e da CBS é o valor da operação..."* / *"§ 2º Não integram a base de cálculo do IBS e da
  CBS: I – o montante do IBS e da CBS incidentes sobre a operação; II – o montante do Imposto sobre Produtos
  Industrializados (IPI); ... V – o montante incidente na operação dos tributos a que se referem o inciso II do caput
  do art. 155 [ICMS], o inciso III do caput do art. 156 [ISS] e a alínea 'b' do inciso I e o inciso IV do caput do
  art. 195 da Constituição Federal [COFINS], e da Contribuição para o PIS/Pasep ... de 1º de janeiro de 2026 a 31 de
  dezembro de 2032;"*
- **2026 transition rates (LC 214/2025 arts. 343, 346, 348 III "a"/"c", § 1º)**:
  - Art. 343 (state-level IBS, `level := .state`): *"Em relação aos fatos geradores ocorridos de 1º de janeiro a 31
    de dezembro de 2026, o IBS será cobrado mediante aplicação da alíquota estadual de 0,1% (um décimo por cento)."*
  - Art. 346 (federal CBS, `level := .federal`): *"Em relação aos fatos geradores ocorridos de 1º de janeiro a 31 de
    dezembro de 2026, a CBS será cobrada mediante aplicação da alíquota de 0,9% (nove décimos por cento)."*
  - Art. 348 III "a": *"serão aplicadas com a respectiva redução no caso das operações sujeitas a alíquota reduzida,
    no âmbito de regimes diferenciados de tributação;"* (zero-rate applies in 2026).
  - Art. 348 III "c": *"não serão aplicadas em relação às operações dos contribuintes optantes pelo Simples Nacional."*
  - Art. 348 § 1º: *"Fica dispensado o recolhimento do IBS e da CBS relativo aos fatos geradores ocorridos no período
    indicado no caput em relação aos sujeitos passivos que cumprirem as obrigações acessórias previstas na
    legislação."*

## Conditions Matrix (Law Check #4)

- Domestic manufacture (`fabricação nacional`, art. 149 caput): **input flag** (`domesticManufactured`, default `true`)
- Passenger car with ≥ 4 doors incl. tailgate (art. 149 caput): **input flag** (`doors`, default `4`)
- Qualifying disability / autism category (arts. 149 II, 150, 151): **input flag** (`disabledBuyer` / adult `"disabled"` / `"pcd"` / `"disability"`)
- Consumer price ≤ R$ 200,000.00 incl. ordinary taxes, excl. § 3º adaptation costs (art. 149 § 2º II): **modelled** (both `purposive` and `literal` § 3º modes)
- Benefit cap of R$ 100,000.00 on `valor da operação` (art. 149 § 2º II, LC 227/2026): **modelled**
- Taxi driver zero-rate & 2,000 cm³ / electric / renewable condition (art. 149 I, § 2º I): **input flag** (`taxiDriver`, `taxiVehicleEligible`)
- 3-year acquisition interval (2-year for taxi) & total-loss/theft exception (art. 152, LC 227/2026): **modelled** (`yearsSincePriorUse`, `priorTotalLossOrTheft`)
- Prior tax-authority recognition by State/DF & RFB (art. 153): **input flag** (`priorRecognition`, default `true`)
- Optional non-original accessories taxed normally (art. 154): **modelled** (`optionalAccessories`)
- Early resale recapture of exempted IBS/CBS & § 2º exceptions (art. 155): **modelled** (principal recapture; § 1º monetary restatement, interest and penalty **not modelled**, emitted in `unsupported`)
- Legacy tax exclusion from 2026 IBS/CBS base (art. 12 § 2º V): **modelled** (deducts SP ICMS 18% and PIS/COFINS 9.25% from consumer price unless explicit `operationValue` supplied; IPI deduction **not modelled** unless reflected in `operationValue`)
- Simples Nacional seller exclusion (art. 348 III "c"): **input flag** (`simplesSeller`, default `false`)
- 2026 accessory-obligation collection waiver & PIS/COFINS offset (art. 348 I & § 1º): **input flag** (`collectionDispensed`, default `false` when explicitly invoked; bare consumption lines without IBS/CBS or disability keys return `[]`, consistent with art. 348 § 1º waiver and preserving existing BR household rows)
- Legal representative joint liability (art. 149 §§ 4º–5º): **not modelled**

## New Input Keys (Optional — bare vehicle lines remain unchanged)

Activated when ANY of the following is supplied on a 2026 JSON input:
1. Top-level object `"ibsCbsVehicle"` (aliases `"vehicleIbsCbs"`, `"ibsCbsVehicleExemption"`).
2. Extra art. 149 / IBS-CBS keys on a `"consumption"` item with `"good": "vehicle"` (any of: `"disabledBuyer"`,
   `"taxiDriver"`, `"adaptationCosts"`, `"citationMode"`, `"literalPar3Citation"`, `"ibsRateBp"`, `"cbsRateBp"`,
   `"operationValue"`, `"optionalAccessories"`, `"yearsSincePriorUse"`, `"priorRecognition"`, `"earlyResale"`,
   `"simplesSeller"`, `"collectionDispensed"`, `"domesticManufactured"`, `"doors"`).
3. Top-level `"disabledBuyer": true` / `"ibsCbsVehicleActive": true`, or an adult in `"household.adults"` with
   `"disabled": true`, `"pcd": true`, or `"disability"` (non-empty string other than `"none"`), paired with a
   `"consumption"` item having `"good": "vehicle"`.

Fields inside `"ibsCbsVehicle"` (or directly on the `"consumption"` vehicle item):
- `consumerPrice` (Int): consumer sale price incl. ordinary taxes (defaults to sum of `"good": "vehicle"` amounts in
  `consumption`).
- `operationValue` (Option Int): explicit `valor da operação` net of excluded taxes (art. 12). When absent and
  `excludeLegacyTaxesFromBase = true` (default), derived from the vehicle consumer price net of SP ICMS (18%) and
  non-cumulative PIS/COFINS (9.25% on price net of ICMS) per art. 12 § 2º V.
- `excludeLegacyTaxesFromBase` (Bool, default `true`): subtract SP ICMS and PIS/COFINS when deriving `operationValue`.
- `disabledBuyer` (Bool, default `false` unless adult disability flag present): buyer qualifies under art. 149 II.
- `taxiDriver` (Bool, default `false`): buyer qualifies under art. 149 I; `taxiVehicleEligible` (Bool, default `true`).
- `domesticManufactured` (Bool, default `true`): vehicle is domestically manufactured (art. 149 caput).
- `doors` (Nat, default `4`): number of doors including tailgate (minimum 4 per art. 149 caput).
- `adaptationCosts` (Int, default `0`): disability adaptation costs.
- `adaptationIncludedInPrice` (Bool, default `false`): `true` if `consumerPrice` already includes `adaptationCosts`;
  `false` if `adaptationCosts` are charged in addition to `consumerPrice`.
- `citationMode` (`"purposive"` | `"literal"`, default `"purposive"`) or `literalPar3Citation` (Bool, default `false`):
  - `"purposive"`: excludes `adaptationCosts` from the R$ 200,000 consumer-price cap.
  - `"literal"`: because LC 227/2026 art. 181 V "h" revoked art. 149 § 3º, no adaptation satisfies the § 3º
    cross-reference, so `adaptationCosts` remain included in the R$ 200,000 consumer-price cap.
- `optionalAccessories` (Int, default `0`): non-original optional accessories (`valor da operação`, art. 154).
- `yearsSincePriorUse` (Option Nat, default `none`): years since prior art. 149 acquisition (must be ≥ 3 for disabled
  buyers per art. 152 II / LC 227/2026; ≥ 2 for taxi per art. 152 I).
- `priorTotalLossOrTheft` (Bool, default `false`): waives the interval rule (art. 152 parágrafo único).
- `priorRecognition` (Bool, default `true`): prior State/DF & RFB recognition obtained (art. 153).
- `earlyResale` (Bool, default `false`): resale before the 3-year/2-year interval to a non-eligible buyer (art. 155).
- `resaleExemptTransfer` (Bool, default `false`): insurer transfer on total loss/theft, death, or fiduciary guarantee
  (art. 155 § 2º).
- `simplesSeller` (Bool, default `false`): supplier is a Simples Nacional optant (art. 348 III "c").
- `collectionDispensed` (Bool, default `false`): 2026 accessory-obligation collection waiver applied (art. 348 § 1º).
- `ibsRateBp` (Int, default `10` = 0.1%, art. 343): IBS rate in basis points (overrideable for reference-rate runs).
- `cbsRateBp` (Int, default `90` = 0.9%, art. 346): CBS rate in basis points (overrideable for reference-rate runs).
-/

namespace BrGlobal.Y2026.Req61IbsCbsVehicle
open TaxKernel TaxKernel.Global

/-- Statutory constants (LC nº 214/2025 as amended by LC nº 227/2026, tax year 2026). -/
def ibs2026RateBp          : Int := 10      -- LC 214/2025 art. 343 (0.1% state IBS in 2026)
def cbs2026RateBp          : Int := 90      -- LC 214/2025 art. 346 (0.9% federal CBS in 2026)
def disabledPriceCap       : Int := 200000  -- LC 214/2025 art. 149 § 2º II (R$ 200,000.00 consumer price ceiling)
def disabledBenefitCap     : Int := 100000  -- LC 214/2025 art. 149 § 2º II, LC 227/2026 art. 174 (R$ 100,000.00 cap)
def minDoors               : Nat := 4       -- LC 214/2025 art. 149 caput (at least 4 doors incl. tailgate)
def disabledIntervalYears  : Nat := 3       -- LC 214/2025 art. 152 II, LC 227/2026 art. 174 (3 years)
def taxiIntervalYears      : Nat := 2       -- LC 214/2025 art. 152 I (2 years)

inductive CitationMode where
  | purposive
  | literal
  deriving Repr, DecidableEq, BEq, Inhabited

inductive ExemptionStatus where
  | notApplicable         -- ordinary buyer (neither disabled nor taxi)
  | disabledEligible      -- art. 149 II & § 2º II: zero-rate up to R$ 100,000 of operation value
  | taxiEligible          -- art. 149 I & § 2º I: full zero-rate on eligible taxi vehicle
  | disqualifiedPriceCap  -- consumer price tested against R$ 200,000 exceeds ceiling
  | disqualifiedVehicle   -- not domestic or < 4 doors (or taxi powertrain ineligible)
  | disqualifiedInterval  -- prior art. 149 use within 3 years (disabled) / 2 years (taxi) without total loss/theft
  | disqualifiedNoRecog   -- lacks art. 153 prior State/DF & RFB recognition
  deriving Repr, DecidableEq, BEq, Inhabited

structure Input where
  consumerPrice              : Int := 0
  operationValue?            : Option Int := none
  excludeLegacyTaxesFromBase : Bool := true
  disabledBuyer              : Bool := false
  taxiDriver                 : Bool := false
  taxiVehicleEligible        : Bool := true
  domesticManufactured       : Bool := true
  doors                      : Nat := minDoors
  adaptationCosts            : Int := 0
  adaptationIncludedInPrice  : Bool := false
  citationMode               : CitationMode := .purposive
  optionalAccessories        : Int := 0
  yearsSincePriorUse?        : Option Nat := none
  priorTotalLossOrTheft      : Bool := false
  priorRecognition           : Bool := true
  earlyResale                : Bool := false
  resaleExemptTransfer       : Bool := false
  simplesSeller              : Bool := false
  collectionDispensed        : Bool := false
  ibsRateBp                  : Int := ibs2026RateBp
  cbsRateBp                  : Int := cbs2026RateBp
  deriving Repr, Inhabited

structure Result where
  status                : ExemptionStatus
  priceTestedAgainstCap : Int
  operationValue        : Int
  exemptBase            : Int
  taxableVehicleBase    : Int
  accessoriesBase       : Int
  totalTaxableBase      : Int
  ibsDue                : Int
  cbsDue                : Int
  ibsRecapture          : Int
  cbsRecapture          : Int
  par3CliffTriggered    : Bool
  deriving Repr, DecidableEq, BEq, Inhabited

/-- Net operation value derived from consumer sale price under LC 214/2025 art. 12 § 2º V
    (excluding São Paulo ICMS 18% and non-cumulative PIS/COFINS 9.25% on price net of ICMS). -/
def netOperationValueFromPrice (consumerPrice : Int) : Int :=
  let sp : Spend := { good := .other, amount := pos consumerPrice }
  pos (pos consumerPrice - BrGlobal.Consumption.icms sp - BrGlobal.Consumption.pisCofins sp)

/-- Pure statutory calculation for LC 214/2025 arts. 12, 149–155, 343, 346, 348 (as amended by LC 227/2026). -/
def compute (inp : Input) : Result :=
  let rawPrice := pos inp.consumerPrice
  let adapt    := pos inp.adaptationCosts
  let vehiclePriceExclAdapt :=
    if inp.adaptationIncludedInPrice then pos (rawPrice - adapt) else rawPrice
  let totalPriceInclAdapt :=
    if inp.adaptationIncludedInPrice then rawPrice else rawPrice + adapt
  let priceForCap :=
    match inp.citationMode with
    | .purposive => vehiclePriceExclAdapt
    | .literal   => totalPriceInclAdapt
  let opVal :=
    match inp.operationValue? with
    | some v => pos v
    | none =>
      if inp.excludeLegacyTaxesFromBase then netOperationValueFromPrice vehiclePriceExclAdapt
      else vehiclePriceExclAdapt
  let intervalOk (minYrs : Nat) : Bool :=
    if inp.priorTotalLossOrTheft then true
    else
      match inp.yearsSincePriorUse? with
      | none   => true
      | some y => y ≥ minYrs
  let basicVehicleOk : Bool := inp.domesticManufactured && inp.doors ≥ minDoors
  let st : ExemptionStatus :=
    if inp.disabledBuyer then
      if !basicVehicleOk then .disqualifiedVehicle
      else if !inp.priorRecognition then .disqualifiedNoRecog
      else if !intervalOk disabledIntervalYears then .disqualifiedInterval
      else if priceForCap > disabledPriceCap then .disqualifiedPriceCap
      else .disabledEligible
    else if inp.taxiDriver then
      if !basicVehicleOk || !inp.taxiVehicleEligible then .disqualifiedVehicle
      else if !inp.priorRecognition then .disqualifiedNoRecog
      else if !intervalOk taxiIntervalYears then .disqualifiedInterval
      else .taxiEligible
    else
      .notApplicable
  let par3Cliff : Bool :=
    inp.disabledBuyer && inp.citationMode == .literal && adapt > 0
      && vehiclePriceExclAdapt ≤ disabledPriceCap && totalPriceInclAdapt > disabledPriceCap
  let exempt : Int :=
    match st with
    | .disabledEligible => min opVal disabledBenefitCap
    | .taxiEligible     => opVal
    | _                 => 0
  let taxVeh : Int := pos (opVal - exempt)
  let accBase : Int := pos inp.optionalAccessories
  let totTaxBase : Int := taxVeh + accBase
  let rateActive : Bool := !inp.simplesSeller && !inp.collectionDispensed
  let ibs : Int := if rateActive then divR .down (totTaxBase * pos inp.ibsRateBp) BP else 0
  let cbs : Int := if rateActive then divR .down (totTaxBase * pos inp.cbsRateBp) BP else 0
  let doRecapture : Bool := rateActive && inp.earlyResale && !inp.resaleExemptTransfer && exempt > 0
  let ibsRec : Int := if doRecapture then divR .down (exempt * pos inp.ibsRateBp) BP else 0
  let cbsRec : Int := if doRecapture then divR .down (exempt * pos inp.cbsRateBp) BP else 0
  { status                := st,
    priceTestedAgainstCap := priceForCap,
    operationValue        := opVal,
    exemptBase            := exempt,
    taxableVehicleBase    := taxVeh,
    accessoriesBase       := accBase,
    totalTaxableBase      := totTaxBase,
    ibsDue                := ibs,
    cbsDue                := cbs,
    ibsRecapture          := ibsRec,
    cbsRecapture          := cbsRec,
    par3CliffTriggered    := par3Cliff }

/-! ### Private JSON parsing helpers -/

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

private def parseCitationMode (cfg : Lean.Json) : CitationMode :=
  match optBool? cfg "literalPar3Citation" with
  | some true => .literal
  | _ =>
    match (optStr? cfg "citationMode").map String.toLower with
    | some "literal" | some "strict" | some "revoked_par3" => .literal
    | _ => .purposive

private def vehicleItemKeys : List String :=
  ["disabledBuyer", "taxiDriver", "adaptationCosts", "citationMode", "literalPar3Citation",
   "ibsRateBp", "cbsRateBp", "operationValue", "optionalAccessories", "yearsSincePriorUse",
   "priorRecognition", "earlyResale", "simplesSeller", "collectionDispensed",
   "domesticManufactured", "doors", "excludeLegacyTaxesFromBase", "adaptationIncludedInPrice"]

private def hasAnyKey (j : Lean.Json) (ks : List String) : Bool :=
  ks.any (fun k => (objField? j k).isSome)

private def adultHasDisability (a : Lean.Json) : Bool :=
  (optBool? a "disabled").getD false
    || (optBool? a "pcd").getD false
    || (optBool? a "disabledBuyer").getD false
    || match (optStr? a "disability").map String.toLower with
       | some s => !s.isEmpty && s != "none" && s != "false"
       | none   => false

private def householdHasDisabledAdult (raw : Lean.Json) : Bool :=
  let adultsArr? :=
    (objField? raw "household" >>= fun h => objField? h "adults")
      <|> objField? raw "adults"
  match adultsArr? with
  | some (.arr arr) => arr.any adultHasDisability
  | _ => false

private def vehicleConsumptionItems (raw : Lean.Json) : List Lean.Json :=
  match objField? raw "consumption" with
  | some (.arr arr) =>
    arr.toList.filter (fun item =>
      match (optStr? item "good").map String.toLower with
      | some "vehicle" => true
      | _ => false)
  | _ => []

private def vehicleConsumptionTotal (g : CanonGlobal) : Int :=
  isum ((vehicleConsumptionItems g.raw).map (fun item => pos ((optInt? item "amount").getD 0)))

private def parseFromJson (cfg : Lean.Json) (fallbackPrice : Int) (fallbackDisabled : Bool) : Input :=
  { consumerPrice              := (optInt? cfg "consumerPrice" <|> optInt? cfg "amount").getD fallbackPrice,
    operationValue?            := optInt? cfg "operationValue",
    excludeLegacyTaxesFromBase := (optBool? cfg "excludeLegacyTaxesFromBase").getD true,
    disabledBuyer              := (optBool? cfg "disabledBuyer").getD fallbackDisabled,
    taxiDriver                 := (optBool? cfg "taxiDriver").getD false,
    taxiVehicleEligible        := (optBool? cfg "taxiVehicleEligible").getD true,
    domesticManufactured       := (optBool? cfg "domesticManufactured").getD true,
    doors                      := (optNat? cfg "doors").getD minDoors,
    adaptationCosts            := (optInt? cfg "adaptationCosts").getD 0,
    adaptationIncludedInPrice  := (optBool? cfg "adaptationIncludedInPrice").getD false,
    citationMode               := parseCitationMode cfg,
    optionalAccessories        := (optInt? cfg "optionalAccessories").getD 0,
    yearsSincePriorUse?        := optNat? cfg "yearsSincePriorUse",
    priorTotalLossOrTheft      := (optBool? cfg "priorTotalLossOrTheft").getD false,
    priorRecognition           := (optBool? cfg "priorRecognition").getD true,
    earlyResale                := (optBool? cfg "earlyResale").getD false,
    resaleExemptTransfer       := (optBool? cfg "resaleExemptTransfer").getD false,
    simplesSeller              := (optBool? cfg "simplesSeller").getD false,
    collectionDispensed        := (optBool? cfg "collectionDispensed").getD false,
    ibsRateBp                  := (optInt? cfg "ibsRateBp").getD ibs2026RateBp,
    cbsRateBp                  := (optInt? cfg "cbsRateBp").getD cbs2026RateBp }

/-- Locate explicit IBS/CBS vehicle purchase input, if any.
    Returns `none` for bare consumption lines without IBS/CBS or disability keys, preserving all
    existing BR household rows (consistent with LC 214/2025 art. 348 § 1º collection waiver). -/
def parseInput? (g : CanonGlobal) : Option Input :=
  let vehTot := vehicleConsumptionTotal g
  let hhDis  := householdHasDisabledAdult g.raw || (optBool? g.raw "disabledBuyer").getD false
  match objField? g.raw "ibsCbsVehicle"
      <|> objField? g.raw "vehicleIbsCbs"
      <|> objField? g.raw "ibsCbsVehicleExemption" with
  | some cfg =>
    let inp := parseFromJson cfg vehTot hhDis
    if inp.consumerPrice ≤ 0 && inp.operationValue?.isNone && inp.optionalAccessories ≤ 0 then none
    else some inp
  | none =>
    let vehItems := vehicleConsumptionItems g.raw
    match vehItems.find? (fun item => hasAnyKey item vehicleItemKeys) with
    | some itemCfg =>
      let inp := parseFromJson itemCfg vehTot hhDis
      if inp.consumerPrice ≤ 0 && inp.operationValue?.isNone && inp.optionalAccessories ≤ 0 then none
      else some inp
    | none =>
      let activeFlag := (optBool? g.raw "ibsCbsVehicleActive").getD false
      if vehTot > 0 && (hhDis || activeFlag) then
        some (parseFromJson g.raw vehTot hhDis)
      else
        none

private def statusNote (res : Result) : String :=
  match res.status with
  | .disabledEligible =>
    s!"LC 214/2025 art. 149 caput II & § 2º II (LC 227/2026 art. 174): zero-rate up to R$ {disabledBenefitCap} of operation value (exempt R$ {res.exemptBase} of R$ {res.operationValue}; consumer price tested R$ {res.priceTestedAgainstCap} <= R$ {disabledPriceCap})"
  | .taxiEligible =>
    s!"LC 214/2025 art. 149 caput I & § 2º I: zero-rate taxi vehicle purchase (exempt R$ {res.exemptBase})"
  | .disqualifiedPriceCap =>
    let modeStr := if res.par3CliffTriggered then " [literal § 3º revoked by LC 227/2026 art. 181 V 'h': adaptation costs not excluded]" else ""
    s!"LC 214/2025 art. 149 § 2º II (LC 227/2026): consumer price tested R$ {res.priceTestedAgainstCap} exceeds R$ {disabledPriceCap} ceiling; zero-rate does not apply{modeStr}"
  | .disqualifiedVehicle =>
    "LC 214/2025 art. 149 caput / § 2º I: vehicle does not meet domestic manufacture, >= 4 doors, or taxi powertrain requirement"
  | .disqualifiedInterval =>
    "LC 214/2025 art. 152 (LC 227/2026 art. 174): minimum acquisition interval (3 years disabled / 2 years taxi) not met"
  | .disqualifiedNoRecog =>
    "LC 214/2025 art. 153: prior recognition by State/DF tax authority and RFB not met"
  | .notApplicable =>
    "LC 214/2025 arts. 12, 343, 346, 348: standard IBS/CBS vehicle purchase (no art. 149 zero-rate)"

def charges (_args : List String) (g : CanonGlobal) (_prev : List Charge) : List Charge :=
  match parseInput? g with
  | none => []
  | some inp =>
    let res := compute inp
    let stNote := statusNote res
    let accSuffix := if res.accessoriesBase > 0 then s!"; art. 154 optional accessories R$ {res.accessoriesBase} taxed normally" else ""
    let waiverSuffix :=
      if inp.simplesSeller then "; art. 348 III 'c' Simples Nacional seller excluded"
      else if inp.collectionDispensed then "; art. 348 § 1º 2026 collection dispensed"
      else ""
    let mainCharges : List Charge :=
      [flatCharge .vat "IBS — aquisição de automóvel (LC 214/2025 art. 149)"
         res.ibsDue (eventTag := some .basket) (level := .state) (bearer := .consumer) (base := res.totalTaxableBase)
         (statute := s!"LC 214/2025 art. 343 (IBS {inp.ibsRateBp} bp), art. 348 III 'a'; {stNote}{accSuffix}{waiverSuffix}"),
       flatCharge .vat "CBS — aquisição de automóvel (LC 214/2025 art. 149)"
         res.cbsDue (eventTag := some .basket) (level := .central) (bearer := .consumer) (base := res.totalTaxableBase)
         (statute := s!"LC 214/2025 art. 346 (CBS {inp.cbsRateBp} bp), art. 348 III 'a'; {stNote}{accSuffix}{waiverSuffix}")]
    let recaptureCharges : List Charge :=
      if res.ibsRecapture > 0 || res.cbsRecapture > 0 then
        [flatCharge .vat "IBS — recolhimento por alienação antecipada (LC 214/2025 art. 155)"
           res.ibsRecapture (eventTag := some .basket) (level := .state) (bearer := .consumer) (base := res.exemptBase)
           (statute := s!"LC 214/2025 art. 155 caput & art. 152 II (LC 227/2026): recapture of exempted IBS ({inp.ibsRateBp} bp on R$ {res.exemptBase}) on resale within 3 years to non-eligible buyer"),
         flatCharge .vat "CBS — recolhimento por alienação antecipada (LC 214/2025 art. 155)"
           res.cbsRecapture (eventTag := some .basket) (level := .central) (bearer := .consumer) (base := res.exemptBase)
           (statute := s!"LC 214/2025 art. 155 caput & art. 152 II (LC 227/2026): recapture of exempted CBS ({inp.cbsRateBp} bp on R$ {res.exemptBase}) on resale within 3 years to non-eligible buyer")]
      else []
    mainCharges ++ recaptureCharges

/-- Family wired into `BrGlobal.Y2026.Model.plan.extra` (2026 only). -/
def family : Family :=
  { name := "5111 IBS/CBS vehicle purchase zero-rate exemption for disabled buyers (LC 214/2025 art. 149 § 2º II, LC 227/2026)",
    covers := [],
    run := charges }

/-- Statutory notes emitted in `unsupported` when § 3º literal reading, early resale interest/penalty,
    or 2026 art. 348 PIS/COFINS offset applies. -/
def unsupported (g : CanonGlobal) : List String :=
  match parseInput? g with
  | none => []
  | some inp =>
    let res := compute inp
    let n1 :=
      if res.par3CliffTriggered then
        ["LC 214/2025 art. 149 § 2º II literal reading (LC 227/2026 art. 174 & art. 181 V 'h'): § 2º II excludes adaptation costs 'a que se refere o § 3º deste artigo', while § 3º was revoked; under literal reading adaptation costs are not excluded from the R$ 200,000.00 ceiling, disqualifying the entire R$ 100,000.00 zero-rate benefit"]
      else []
    let n2 :=
      if inp.earlyResale && !inp.resaleExemptTransfer && res.exemptBase > 0 then
        ["LC 214/2025 art. 155 § 1º: monetary restatement, late-payment interest, and statutory penalty on early-resale recapture are not modelled beyond the principal IBS/CBS recapture"]
      else []
    let n3 :=
      if !inp.simplesSeller && !inp.collectionDispensed && inp.ibsRateBp == ibs2026RateBp && inp.cbsRateBp == cbs2026RateBp then
        ["LC 214/2025 art. 348 I & § 1º: in 2026, collected 0.1% IBS and 0.9% CBS are offset against PIS/COFINS (or cash collection is dispensed upon accessory-obligation compliance under § 1º)"]
      else []
    n1 ++ n2 ++ n3

/-! ### Unit tests (`#guard`) verifying LC 214/2025 & LC 227/2026 figures -/

-- 1. Net operation value from R$ 100,000 consumer price (art. 12 § 2º V):
--    100,000 - ICMS 18,000 - PIS/COFINS 7,585 = 74,415
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard netOperationValueFromPrice 100000 == 74415

-- 2. Non-disabled buyer on R$ 100,000 vehicle (2026 test rates 0.1% IBS + 0.9% CBS):
--    base = 74,415 -> IBS = 74, CBS = 669 (total 743)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (compute { consumerPrice := 100000, disabledBuyer := false }).ibsDue == 74
#guard (compute { consumerPrice := 100000, disabledBuyer := false }).cbsDue == 669

-- 3. Disabled buyer on R$ 100,000 vehicle (art. 149 II & § 2º II):
--    price 100,000 <= 200,000, opVal 74,415 <= 100,000 -> IBS = 0, CBS = 0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (compute { consumerPrice := 100000, disabledBuyer := true }).status == .disabledEligible
#guard (compute { consumerPrice := 100000, disabledBuyer := true }).ibsDue == 0
#guard (compute { consumerPrice := 100000, disabledBuyer := true }).cbsDue == 0

-- 4. Benefit cap at R$ 100,000 of operation value (LC 227/2026 art. 174):
--    consumerPrice = 200,000 (at ceiling), explicit operationValue = 150,000
--    -> exempt = 100,000, taxable = 50,000 -> 2026 IBS = 50, CBS = 450
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (compute { consumerPrice := 200000, operationValue? := some 150000, disabledBuyer := true }).exemptBase == 100000
#guard (compute { consumerPrice := 200000, operationValue? := some 150000, disabledBuyer := true }).taxableVehicleBase == 50000
#guard (compute { consumerPrice := 200000, operationValue? := some 150000, disabledBuyer := true }).ibsDue == 50
#guard (compute { consumerPrice := 200000, operationValue? := some 150000, disabledBuyer := true }).cbsDue == 450

-- 5. Cliff above R$ 200,000 consumer price: consumerPrice = 200,001 -> disqualified, full base 150,000 taxed
--    -> 2026 IBS = 150, CBS = 1,350
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (compute { consumerPrice := 200001, operationValue? := some 150000, disabledBuyer := true }).status == .disqualifiedPriceCap
#guard (compute { consumerPrice := 200001, operationValue? := some 150000, disabledBuyer := true }).exemptBase == 0
#guard (compute { consumerPrice := 200001, operationValue? := some 150000, disabledBuyer := true }).ibsDue == 150
#guard (compute { consumerPrice := 200001, operationValue? := some 150000, disabledBuyer := true }).cbsDue == 1350

-- 6. Broken § 3º cross-reference (LC 227/2026 art. 174 & art. 181 V "h"):
--    vehicle price R$ 195,000 + adaptation costs R$ 15,000 (total R$ 210,000), explicit opVal = 150,000:
--    - purposive: priceForCap = 195,000 <= 200,000 -> eligible, taxable = 50,000 (2026: IBS 50 + CBS 450 = 500)
--    - literal (§ 3º revoked): priceForCap = 210,000 > 200,000 -> disqualified, taxable = 150,000 (2026: IBS 150 + CBS 1,350 = 1,500)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (compute { consumerPrice := 195000, operationValue? := some 150000, disabledBuyer := true,
                  adaptationCosts := 15000, citationMode := .purposive }).status == .disabledEligible
#guard (compute { consumerPrice := 195000, operationValue? := some 150000, disabledBuyer := true,
                  adaptationCosts := 15000, citationMode := .purposive }).cbsDue == 450
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (compute { consumerPrice := 195000, operationValue? := some 150000, disabledBuyer := true,
                  adaptationCosts := 15000, citationMode := .literal }).status == .disqualifiedPriceCap
#guard (compute { consumerPrice := 195000, operationValue? := some 150000, disabledBuyer := true,
                  adaptationCosts := 15000, citationMode := .literal }).par3CliffTriggered == true
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (compute { consumerPrice := 195000, operationValue? := some 150000, disabledBuyer := true,
                  adaptationCosts := 15000, citationMode := .literal }).cbsDue == 1350

-- 7. Optional accessories taxed normally even when vehicle is fully exempt (art. 154)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (compute { consumerPrice := 100000, disabledBuyer := true, optionalAccessories := 10000 }).ibsDue == 10
#guard (compute { consumerPrice := 100000, disabledBuyer := true, optionalAccessories := 10000 }).cbsDue == 90

-- 8. 3-year interval (art. 152 II, LC 227/2026) & total-loss waiver (art. 152 par. único)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (compute { consumerPrice := 100000, disabledBuyer := true, yearsSincePriorUse? := some 2 }).status == .disqualifiedInterval
#guard (compute { consumerPrice := 100000, disabledBuyer := true, yearsSincePriorUse? := some 3 }).status == .disabledEligible
#guard (compute { consumerPrice := 100000, disabledBuyer := true, yearsSincePriorUse? := some 1, priorTotalLossOrTheft := true }).status == .disabledEligible

-- 9. Early resale recapture (art. 155) & insurer transfer exception (art. 155 § 2º I "a")
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (compute { consumerPrice := 100000, operationValue? := some 100000, disabledBuyer := true, earlyResale := true }).ibsRecapture == 100
#guard (compute { consumerPrice := 100000, operationValue? := some 100000, disabledBuyer := true, earlyResale := true }).cbsRecapture == 900
#guard (compute { consumerPrice := 100000, operationValue? := some 100000, disabledBuyer := true, earlyResale := true, resaleExemptTransfer := true }).cbsRecapture == 0

-- 10. Simples Nacional seller (art. 348 III "c") & 2026 collection waiver (art. 348 § 1º)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (compute { consumerPrice := 100000, disabledBuyer := false, simplesSeller := true }).cbsDue == 0
#guard (compute { consumerPrice := 100000, disabledBuyer := false, collectionDispensed := true }).cbsDue == 0

end BrGlobal.Y2026.Req61IbsCbsVehicle
