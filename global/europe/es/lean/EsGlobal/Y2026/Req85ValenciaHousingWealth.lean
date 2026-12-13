import TaxKernel.Global.Master
import EsGlobal.Y2026.PitLine
import TaxKernel.Keys

/-!
# Spain (Comunitat Valenciana) 2026 — IRPF regional housing/energy deductions and net-wealth growth test (Ley 13/1997 arts. 4.Uno.j, k, l, m, o, 4.Dos, 4.Cuatro, 4.Cinco.1, DA 16.ª)

Worker: 4 Neon (job mfx85).
Sub-national jurisdiction: Comunitat Valenciana (region `ES-VC` / `VC` / `Valencia` / `Comunitat Valenciana`).
Tax year in force: 2026.

## Official statutory source
- **Ley 13/1997, de 23 de diciembre**, por la que se regula el tramo autonómico del Impuesto sobre la Renta de las
  Personas Físicas y restantes tributos cedidos (Comunitat Valenciana).
- Official consolidated text (BOE): `https://www.boe.es/buscar/act.php?id=BOE-A-1998-8202`
- Version date: `2026-08-10` («Última actualización publicada el 10/08/2026», incorporating `Ley 3/2026, de 29 de junio`,
  `BOE-A-2026-15683`, art. 82.1 amending art. 4.Uno.l; `Ley 27/2018` art. 28 amending art. 4.Uno.j; `Ley 3/2020` art. 51
  amending DA 16.ª).
- Verified copy SHA-256 (fetched text): `4ac47c65f58b27c7c1b39e72d90e9eb4e3b6b7b925711469cb46f8dd3b22f0ab`.
- State IRPF cap on regional deductions: **Ley 35/2006 (LIRPF) art. 77.1 b)** (regional deductions reduce the
  `cuota íntegra autonómica` without making `cuota líquida autonómica` negative).

## Verbatim statutory provisions & figures (in force for 2026)

1. **Art. 4.Dos — Net-wealth growth requirement and obsolete `letra j` cross-reference**:
   - «Dos. La aplicación de las deducciones recogidas en las letras j, k, l, m y o del apartado uno precedente requerirá
     que el importe comprobado del patrimonio del contribuyente al finalizar el periodo impositivo exceda del valor que
     arrojase su comprobación al comienzo del mismo en, al menos, la cuantía de las inversiones realizadas. A estos
     efectos, no se computarán los incrementos o disminuciones de valor experimentados durante el citado periodo
     impositivo por los bienes que al final del mismo sigan formando parte del patrimonio del contribuyente.»
   - **Drafting mismatch**: `art. 4.Dos` still cites `letra j` alongside investment deductions `k, l, m, o`. Since
     `Ley 27/2018` (art. 28), `letra j` is a landlord rental-income deduction (max `165 EUR`) with no investment outlay,
     and `DA 16.ª` (amended by `Ley 3/2020` art. 51) already removed `j)` from the payment-method list (`e, k, l, m, n,
     ñ, o, p, q, r, s, v, w, x, y, z`). Under the default `"purposive"` reading, `letra j` is exempt from `art. 4.Dos`;
     under `vcArt4DosReading = "literal"` (or `vcStrictArt4DosLiteral = true`), `art. 4.Dos` is applied literally to
     `letra j`, requiring adjusted net wealth to strictly exceed start-of-year net wealth (and cover any `k, l, m, o`
     investments), otherwise denying up to `165 EUR/yr`.

2. **Art. 4.Uno.j) — Landlord housing rental income (no art. 4.Cuatro income cap; no DA 16.ª requirement)**:
   - «j) Por obtención de rentas derivadas de arrendamientos de vivienda, cuya renta no supere el precio de referencia
     de los alquileres privados de la Comunitat Valenciana: el 5 % de los rendimientos íntegros en el periodo
     impositivo... La base máxima anual de esta deducción se establece en 3.300 euros.»
   - Rate: `5 %` (`500 bp`); max annual base: `3,300 EUR`; max deduction: `165 EUR`.

3. **Art. 4.Uno.k) — First acquisition of habitual residence by taxpayers aged ≤ 35**:
   - «k) Por cantidades destinadas a la primera adquisición de su vivienda habitual por contribuyentes de edad igual o
     inferior a 35 años a la fecha de devengo del impuesto: el 5 % de las cantidades satisfechas durante el período
     impositivo por la primera adquisición de vivienda que constituya o vaya a constituir la residencia habitual del
     contribuyente, excepción hecha de la parte de las mismas correspondiente a intereses.»
   - Rate: `5 %`; age ≤ `35`; subject to art. 4.Cuatro para 1 & art. 4.Cinco.1 base-liquidable limits, DA 16.ª, art. 4.Dos.
   - «La aplicación de esta deducción resultará compatible con la de las recogidas en las letras j) y l) de este apartado Uno.»

4. **Art. 4.Uno.l) — Acquisition of habitual residence by persons with disability (Ley 3/2026 art. 82.1)**:
   - «l) Por cantidades destinadas a la adquisición de vivienda habitual por personas con un grado de discapacidad igual
     o superior al 65 %; o un grado de discapacidad intelectual o mental reconocido de manera permanente igual o superior
     al 33 %: el 5 % de las cantidades satisfechas, durante el período impositivo, por la adquisición de la vivienda que
     constituya o vaya a constituir la residencia habitual del contribuyente, excepción hecha de la parte de las mismas
     correspondiente a intereses.»
   - Rate: `5 %`; disability ≥ `65 %` (general) or ≥ `33 %` (permanent intellectual/mental); subject to art. 4.Cuatro
     para 1 & art. 4.Cinco.1 limits, DA 16.ª, art. 4.Dos. Compatible with `j)` and `k)`.

5. **Art. 4.Uno.m) — Acquisition/rehabilitation of habitual residence from public grants (no art. 4.Cuatro cap)**:
   - «m) Por cantidades destinadas a la adquisición o rehabilitación de vivienda habitual, procedentes de ayudas públicas,
     la cantidad que proceda de entre las siguientes:
     – 112 euros por cada contribuyente... el importe de la deducción se prorrateará entre los ejercicios en que se
       produzca tal imputación.
     – La cantidad que resulte de aplicar el tipo medio de gravamen general autonómico sobre la cuantía de la ayuda
       pública... en el ámbito de la rehabilitación edificatoria y regeneración y renovación urbana...
     En ningún caso podrán ser beneficiarios de esta deducción los contribuyentes que se hubieran aplicado por dichas
     cantidades procedentes de ayudas públicas alguna de las deducciones contempladas en las letras k y l de este mismo
     apartado.»
   - Subject to DA 16.ª and art. 4.Dos.

6. **Art. 4.Uno.o) — Energy self-consumption and renewable installations in Comunitat Valenciana housing (no art. 4.Cuatro cap)**:
   - «o) Los contribuyentes podrán deducirse un 40 % del importe de las cantidades invertidas en instalaciones realizadas
     en la vivienda habitual del contribuyente o en instalaciones colectivas del edificio donde este figure...»
   - «Esta deducción podrá aplicarse a las inversiones realizadas en las viviendas que constituyan segundas residencias,
     siempre que estas no se encuentren relacionadas con el ejercicio de una actividad económica... el porcentaje de
     deducción será del 20 %.»
   - «No darán derecho a practicar esta deducción aquellas instalaciones que sean de carácter obligatorio en virtud de la
     aplicación del Real decreto 314/2006, de 17 de marzo, por el que se aprueba el Código técnico de la edificación (CTE).»
   - «La base máxima anual de esta deducción se establece en 8.800 euros por vivienda y ejercicio. La parte de la
     inversión apoyada, en su caso, con subvenciones públicas no dará derecho a deducción.»
   - «Las cantidades correspondientes al periodo impositivo no deducidas por insuficiencia de cuota íntegra podrán
     aplicarse en las liquidaciones de los periodos impositivos que concluyan en los cuatro años inmediatos y sucesivos.»
   - Subject to DA 16.ª and art. 4.Dos. Max annual deduction: `3,520 EUR` (habitual, 40%) or `1,760 EUR` (second home, 20%).

7. **Art. 4.Cuatro para 1 & Art. 4.Cinco.1 — Base liquidable limits & linear phase-out (applies to `k` and `l`)**:
   - Individual: full deduction if `BL < 27,000 EUR`; phase-out `100 × (1 − (BL − 27,000)/3,000)` % for
     `27,000 ≤ BL ≤ 30,000 EUR`; `0` if `BL > 30,000 EUR`.
   - Joint: full deduction if `BL < 44,000 EUR`; phase-out `100 × (1 − (BL − 44,000)/3,000)` % for
     `44,000 ≤ BL ≤ 47,000 EUR`; `0` if `BL > 47,000 EUR`.

8. **Disposición adicional decimosexta (DA 16.ª)** — Payment-method condition (`k, l, m, o`; NOT `j`):
   - «La aplicación de las deducciones... a las que se refieren las letras e), k), l), m), n), ñ), o)... queda
     condicionada a que la entrega de los importes dinerarios... se realice mediante tarjeta de crédito o débito,
     transferencia bancaria, cheque nominativo o ingreso en cuentas en entidades de crédito.»

## Conditions table
| Provision & condition | Status | Input key / source |
|---|---|---|
| Taxpayer resident in Comunitat Valenciana (IRPF) | modelled | `region` (`ES-VC`, `VC`, `Valencia`, `Comunitat Valenciana`); resident adults |
| `art. 4.Dos` net-wealth growth ≥ investments excl. unrealized valuation changes | modelled | `vcNetWealthStart`, `vcNetWealthEnd`, `vcNetWealthGrowth`, `vcUnrealizedValuationChange`, `vcOtherArt4DosInvestments`, `vcNetWealthTestMet` |
| `art. 4.Dos` reading for obsolete `letra j` citation | modelled | `vcArt4DosReading` (`"purposive"` [default] \| `"literal"`), `vcStrictArt4DosLiteral` |
| `art. 4.Uno.j` 5 %, max base 3,300 EUR (max 165 EUR) | modelled | `vcRentalGrossIncomeJ` |
| `art. 4.Uno.j` reqs 1–4 (new lease, tenant rule, ref price, Generalitat deposit) | input flags | `vcLeaseStartedInYear`, `vcDifferentTenantIfUnder3Y`, `vcRentWithinRefPrice`, `vcDepositWithGeneralitat` (default `true`) |
| `art. 4.Uno.k` 5 % first habitual residence, age ≤ 35, non-interest | modelled | `vcFirstHomeYoungK`, `household.adults[].age` |
| `art. 4.Uno.l` 5 % habitual residence, disability ≥ 65 % or permanent mental/intellectual ≥ 33 % | modelled | `vcDisabledHomeL`, `vcDisabilityPct`, `vcIntellectualMentalDisabilityPct`, `vcPermanentMentalDisability33`, `vcDisabilityQualifies` |
| `art. 4.Cuatro` & `4.Cinco.1` BL limits (27k–30k / 44k–47k) for `k`, `l` | modelled | Computed from `ESTax26.assess` (`blg + bla`, `filing`) |
| `art. 4.Uno.m` 112 EUR prorated or urban-regen autonomic avg rate; k/l incompatibility | modelled | `vcHousingGrantM`, `vcGrantKind` (`"general"` \| `"urbanRegen"`), `vcGrantTaxpayers`, `vcGrantImputationYears`, `vcGrantAlsoClaimedKL` |
| `art. 4.Uno.o` 40 % habitual / 20 % second home, 8,800 EUR base cap, grant exclusion, ownership share | modelled | `vcEnergyInstallO`, `vcEnergyIsSecondHome`, `vcEnergyPublicGrant`, `vcEnergyOwnershipSharePct` |
| `art. 4.Uno.o` CTE exclusion, non-business second home, CV location, registration | input flags | `vcEnergyMandatoryCte` (`false`), `vcEnergyBusinessUse` (`false`), `vcEnergyInValencia` (`true`), `vcEnergyRegistered` (`true`) |
| `DA 16.ª` bank/card/transfer/cheque payment method (`k, l, m, o`) | input flag | `vcPaidViaDa16` (default `true`) |
| `LIRPF art. 77.1 b)` cap at available autonomic cuota | modelled | `prev` autonomic PIT charge (`localIncomeTax`) |
| `art. 4.Uno.o` 4-year carryforward of unused deduction | not modelled (multi-year) | Reported in `unsupported` when triggered |
| Comunitat Valenciana own Ley 13/1997 art. 2 autonomic rate table | not modelled in base PIT | Base ES PIT uses Madrid autonomic scale; noted for `m` urbanRegen |

## Input keys (accepted in `household`, top-level JSON, or `household.valenciaDeductions`)
- Amounts (EUR, integer): `vcRentalGrossIncomeJ`, `vcFirstHomeYoungK`, `vcDisabledHomeL`, `vcHousingGrantM`,
  `vcEnergyInstallO`, `vcEnergyPublicGrant`, `vcOtherArt4DosInvestments`, `vcNetWealthStart`, `vcNetWealthEnd`,
  `vcNetWealthGrowth`, `vcUnrealizedValuationChange`.
- Mode / reading: `vcArt4DosReading` (`"purposive"` default | `"literal"`), `vcStrictArt4DosLiteral` (`Bool`, default `false`),
  `vcGrantKind` (`"general"` default | `"urbanRegen"`).
- Counts / percentages: `vcGrantTaxpayers` (`Nat`, default `1`), `vcGrantImputationYears` (`Nat`, default `1`),
  `vcEnergyOwnershipSharePct` (`Int`, default `100`), `vcDisabilityPct` (`Option Int`),
  `vcIntellectualMentalDisabilityPct` (`Option Int`).
- Condition flags: `vcNetWealthTestMet` (`Option Bool`), `vcPaidViaDa16` (`Bool`, default `true`),
  `vcLeaseStartedInYear` (`Bool`, default `true`), `vcDifferentTenantIfUnder3Y` (`Bool`, default `true`),
  `vcRentWithinRefPrice` (`Bool`, default `true`), `vcDepositWithGeneralitat` (`Bool`, default `true`),
  `vcPermanentMentalDisability33` (`Bool`, default `false`), `vcDisabilityQualifies` (`Bool`, default `true`),
  `vcGrantAlsoClaimedKL` (`Bool`, default `false`), `vcEnergyIsSecondHome` (`Bool`, default `false`),
  `vcEnergyMandatoryCte` (`Bool`, default `false`), `vcEnergyBusinessUse` (`Bool`, default `false`),
  `vcEnergyInValencia` (`Bool`, default `true`), `vcEnergyRegistered` (`Bool`, default `true`).

Zero-key neutrality: when none of the five deduction amounts (`vcRentalGrossIncomeJ`, `vcFirstHomeYoungK`,
`vcDisabledHomeL`, `vcHousingGrantM`, `vcEnergyInstallO`) is positive, `charges` returns `[]` and `unsupported`
returns `[]`, leaving bare `ES_vc4` and every existing ES row byte-identical.
-/

namespace EsGlobal.Y2026.Req85ValenciaHousingWealth
open TaxKernel TaxKernel.Global Lean

/-! ## Statutory constants (2026, Ley 13/1997) -/

def rentalRateBpJ : Int := 500            -- art. 4.Uno.j): «el 5 %»
def rentalMaxBaseEurJ : Int := 3300       -- art. 4.Uno.j): «3.300 euros» (max deduction 165 EUR)
def firstHomeRateBpK : Int := 500         -- art. 4.Uno.k): «el 5 %»
def firstHomeMaxAgeK : Nat := 35          -- art. 4.Uno.k): «edad igual o inferior a 35 años»
def disabledHomeRateBpL : Int := 500      -- art. 4.Uno.l): «el 5 %»
def disabledGeneralMinPctL : Int := 65    -- art. 4.Uno.l): «igual o superior al 65 %»
def disabledMentalMinPctL : Int := 33     -- art. 4.Uno.l): «intelectual o mental ... permanente igual o superior al 33 %»
def grantGeneralCentsM : Int := 11200     -- art. 4.Uno.m): «112 euros por cada contribuyente»
def energyHabitualRateBpO : Int := 4000   -- art. 4.Uno.o): «un 40 %»
def energySecondRateBpO : Int := 2000     -- art. 4.Uno.o): «del 20 %»
def energyMaxBaseEurO : Int := 8800       -- art. 4.Uno.o): «8.800 euros por vivienda y ejercicio»

-- art. 4.Cuatro para 1 & art. 4.Cinco.1 (in cents):
def blIndivFullCents : Int := 2700000     -- 27,000 EUR
def blIndivCapCents : Int := 3000000      -- 30,000 EUR
def blJointFullCents : Int := 4400000     -- 44,000 EUR
def blJointCapCents : Int := 4700000      -- 47,000 EUR
def blPhaseBandCents : Int := 300000      -- 3,000 EUR

/-! ## Region matching -/

def trimStr (s : String) : String :=
  let cs := s.toList
  let cs := cs.dropWhile Char.isWhitespace
  let cs := cs.reverse.dropWhile Char.isWhitespace |>.reverse
  String.ofList cs

def isValenciaRegion (s : String) : Bool :=
  let u := (trimStr s).toUpper
  u == "ES-VC" || u == "VC" || u == "VALENCIA" ||
  u == "COMUNITAT VALENCIANA" || u == "COMUNIDAD VALENCIANA" || u == "VALENCIAN COMMUNITY"

/-! ## Configuration & JSON parsing -/

/-- The Valencian housing grant's kind: the general grant or the urban regeneration one (`vcGrantKind`; any other text
reads as general, as before). -/
inductive VcGrantKind where
  | general | urbanRegen
  deriving Repr, BEq, Inhabited

structure Config where
  region : String := ""
  -- Deduction claim amounts (EUR)
  rentalGrossIncomeJ : Int := 0
  firstHomeYoungK : Int := 0
  disabledHomeL : Int := 0
  housingGrantM : Int := 0
  energyInstallO : Int := 0
  energyPublicGrant : Int := 0
  otherArt4DosInvestments : Int := 0
  -- Art. 4.Dos net-wealth inputs (EUR)
  hasWealthFigures : Bool := false
  netWealthStart : Int := 0
  netWealthEnd : Int := 0
  netWealthGrowthOverride : Option Int := none
  unrealizedValuationChange : Int := 0
  netWealthTestMet : Option Bool := none
  -- Art. 4.Dos drafting-fault reading for obsolete letra j citation
  strictArt4DosLiteral : Bool := false
  -- DA 16.ª payment method (k, l, m, o)
  paidViaDa16 : Bool := true
  -- Art. 4.Uno.j conditions
  leaseStartedInYear : Bool := true
  differentTenantIfUnder3Y : Bool := true
  rentWithinRefPrice : Bool := true
  depositWithGeneralitat : Bool := true
  -- Art. 4.Uno.l disability conditions
  disabilityPct : Option Int := none
  intellectualMentalDisabilityPct : Option Int := none
  permanentMentalDisability33 : Bool := false
  disabilityQualifiesFlag : Bool := true
  -- Art. 4.Uno.m grant parameters
  /-- L057 (reviewer D4 2026-12-12): a closed type (was a String, `"general"` or `"urbanRegen"`) -/
  grantKind : VcGrantKind := .general
  grantTaxpayers : Nat := 1
  grantImputationYears : Nat := 1
  grantAlsoClaimedKL : Bool := false
  -- Art. 4.Uno.o energy parameters
  energyIsSecondHome : Bool := false
  energyOwnershipSharePct : Int := 100
  energyMandatoryCte : Bool := false
  energyBusinessUse : Bool := false
  energyInValencia : Bool := true
  energyRegistered : Bool := true
  deriving Repr, Inhabited

private def lookupObj (objs : List Json) (k : String) : Option Json :=
  objs.findSome? fun o =>
    match o.getObjVal? k with
    | .ok v => if v.isNull then none else some v
    | .error _ => none

private def getInt? (objs : List Json) (keys : List String) : Option Int :=
  keys.findSome? fun k =>
    match lookupObj objs k with
    | some (.num n) =>
      if n.exponent == 0 then some n.mantissa
      else
        -- Round to nearest integer EUR if fractional number supplied
        let scaled := (n.toFloat + (if n.toFloat >= 0.0 then 0.5 else -0.5)).toInt64.toInt
        some scaled
    | _ => none

private def getBool? (objs : List Json) (keys : List String) : Option Bool :=
  keys.findSome? fun k =>
    match lookupObj objs k with
    | some (.bool b) => some b
    | _ => none

private def getStr? (objs : List Json) (keys : List String) : Option String :=
  keys.findSome? fun k =>
    match lookupObj objs k with
    | some (.str s) => some s
    | _ => none

def parseConfig? (g : CanonGlobal) : Option Config :=
  if g.entity == .company then none else
  let sub := match g.household.raw.getObjVal? TaxKernel.K.«valenciaDeductions».name with
    | .ok j => [j]
    | .error _ => []
  let subTop := match g.raw.getObjVal? TaxKernel.K.«valenciaDeductions».name with
    | .ok j => [j]
    | .error _ => []
  let objs := sub ++ subTop ++ [g.household.raw, g.raw]
  let jAmt := max 0 ((getInt? objs ["vcRentalGrossIncomeJ"]).getD 0)
  let kAmt := max 0 ((getInt? objs ["vcFirstHomeYoungK"]).getD 0)
  let lAmt := max 0 ((getInt? objs ["vcDisabledHomeL"]).getD 0)
  let mAmt := max 0 ((getInt? objs ["vcHousingGrantM"]).getD 0)
  let oAmt := max 0 ((getInt? objs ["vcEnergyInstallO"]).getD 0)
  if jAmt == 0 && kAmt == 0 && lAmt == 0 && mAmt == 0 && oAmt == 0 then none else
  let region := (getStr? objs ["region"]).getD ""
  let nwStart? := getInt? objs ["vcNetWealthStart", "netWealthStart"]
  let nwEnd? := getInt? objs ["vcNetWealthEnd", "netWealthEnd"]
  let nwGrowth? := getInt? objs ["vcNetWealthGrowth", "netWealthGrowth"]
  let hasWealth := nwStart?.isSome || nwEnd?.isSome || nwGrowth?.isSome
  let readingStr := (trimStr ((getStr? objs ["vcArt4DosReading"]).getD "purposive")).toLower
  let strictBool := (getBool? objs ["vcStrictArt4DosLiteral"]).getD false
  let strictLiteral := strictBool || readingStr == "literal"
  let grantKindRaw := (trimStr ((getStr? objs ["vcGrantKind"]).getD "general")).toLower
  let grantKind := if grantKindRaw == "urbanregen" || grantKindRaw == "urban_regen" || grantKindRaw == "urban" then VcGrantKind.urbanRegen else VcGrantKind.general
  let grantTaxpayers := max 1 ((getInt? objs ["vcGrantTaxpayers"]).getD 1).toNat
  let grantYears := max 1 ((getInt? objs ["vcGrantImputationYears"]).getD 1).toNat
  let sharePct := max 0 (min 100 ((getInt? objs ["vcEnergyOwnershipSharePct"]).getD 100))
  some {
    region := region
    rentalGrossIncomeJ := jAmt
    firstHomeYoungK := kAmt
    disabledHomeL := lAmt
    housingGrantM := mAmt
    energyInstallO := oAmt
    energyPublicGrant := max 0 ((getInt? objs ["vcEnergyPublicGrant"]).getD 0)
    otherArt4DosInvestments := max 0 ((getInt? objs ["vcOtherArt4DosInvestments"]).getD 0)
    hasWealthFigures := hasWealth
    netWealthStart := nwStart?.getD 0
    netWealthEnd := nwEnd?.getD 0
    netWealthGrowthOverride := nwGrowth?
    unrealizedValuationChange := (getInt? objs ["vcUnrealizedValuationChange", "unrealizedValuationChange"]).getD 0
    netWealthTestMet := getBool? objs ["vcNetWealthTestMet"]
    strictArt4DosLiteral := strictLiteral
    paidViaDa16 := (getBool? objs ["vcPaidViaDa16"]).getD true
    leaseStartedInYear := (getBool? objs ["vcLeaseStartedInYear"]).getD true
    differentTenantIfUnder3Y := (getBool? objs ["vcDifferentTenantIfUnder3Y"]).getD true
    rentWithinRefPrice := (getBool? objs ["vcRentWithinRefPrice"]).getD true
    depositWithGeneralitat := (getBool? objs ["vcDepositWithGeneralitat"]).getD true
    disabilityPct := getInt? objs ["vcDisabilityPct", "disabilityPct"]
    intellectualMentalDisabilityPct := getInt? objs ["vcIntellectualMentalDisabilityPct"]
    permanentMentalDisability33 := (getBool? objs ["vcPermanentMentalDisability33"]).getD false
    disabilityQualifiesFlag := (getBool? objs ["vcDisabilityQualifies"]).getD true
    grantKind := grantKind
    grantTaxpayers := grantTaxpayers
    grantImputationYears := grantYears
    grantAlsoClaimedKL := (getBool? objs ["vcGrantAlsoClaimedKL"]).getD false
    energyIsSecondHome := (getBool? objs ["vcEnergyIsSecondHome"]).getD false
    energyOwnershipSharePct := sharePct
    energyMandatoryCte := (getBool? objs ["vcEnergyMandatoryCte"]).getD false
    energyBusinessUse := (getBool? objs ["vcEnergyBusinessUse"]).getD false
    energyInValencia := (getBool? objs ["vcEnergyInValencia"]).getD true
    energyRegistered := (getBool? objs ["vcEnergyRegistered"]).getD true
  }

/-! ## Tax-context extraction from 2026 PIT assessment -/

structure TaxCtx where
  isJoint : Bool := false
  blCents : Int := 0          -- blg + bla (cents)
  blgCents : Int := 0         -- base liquidable general (cents)
  ciaGeneralCents : Int := 0  -- autonomic general cuota íntegra (cents)
  minResidentAge : Nat := 40
  hasResidentAdult : Bool := true
  multiReturnSeparate : Bool := false
  deriving Repr, Inhabited

def extractTaxCtx (args : List String) (g : CanonGlobal) : TaxCtx :=
  let rawAdults := ((g.household.raw.getObjValD TaxKernel.K.«adults».name).getArr?.toOption.getD #[]).toList
  let residentRaw := rawAdults.filter (fun a => !EsGlobal.Y2026.adultNonresident a)
  if rawAdults.isEmpty || residentRaw.isEmpty then
    { hasResidentAdult := false }
  else
    let ages : List Nat := residentRaw.map fun a =>
      match a.getObjValAs? Nat "age" with
      | .ok age => age
      | .error _ => 40
    let minAge := ages.foldl min (ages.headD 40)
    let j26 := EsGlobal.Y2026.at2026 g.household.raw
    let force := if args.contains "--separate" then some ESTax26.Filing.separate
      else if args.contains "--joint" then some ESTax26.Filing.joint else none
    match parseCanon (EsGlobal.withResidentialRent j26) with
    | .error _ => { minResidentAge := minAge, hasResidentAdult := true }
    | .ok c =>
      let f := match force with
        | some f => some f
        | none => match c.str? "filing" with
          | some "joint" => some ESTax26.Filing.joint
          | some "separate" => some ESTax26.Filing.separate
          | _ => none
      let h := ESTax26.toHH c
      let res := ESTax26.assess h f
      let isJoint := res.filing == .joint
      let multiSep := !isJoint && res.liqs.length > 1
      match res.liqs.head? with
      | none => { isJoint, minResidentAge := minAge, hasResidentAdult := true, multiReturnSeparate := multiSep }
      | some liq =>
        let ciaGeneral :=
          if liq.bla <= 0 then max 0 liq.cia
          else
            -- Estimate general autonomic cuota by subtracting savings scale on bla
            let ahor := ESTax26.cuotaMinusMin ESTax26.yp2026.escalaAhorro liq.bla 0
            max 0 (liq.cia - ahor)
        { isJoint := isJoint
          blCents := max 0 (liq.blg + liq.bla)
          blgCents := max 0 liq.blg
          ciaGeneralCents := ciaGeneral
          minResidentAge := minAge
          hasResidentAdult := true
          multiReturnSeparate := multiSep }

/-! ## Statutory computation helpers -/

/-- Half-up integer division for non-negative numerator and positive denominator. -/
def divRoundHalfUp (num den : Int) : Int :=
  if den <= 0 || num <= 0 then 0 else (num + den / 2) / den

/-- Cents to EUR rounded half-up. -/
def centsToEur (c : Int) : Int := divRoundHalfUp c 100

/-- Art. 4.Cuatro para 1 & art. 4.Cinco.1 base-liquidable phase-out applied to a deduction in cents. -/
def applyBlPhaseOutCents (dedCents blCents : Int) (isJoint : Bool) : Int :=
  if dedCents <= 0 then 0 else
  let fullLim := if isJoint then blJointFullCents else blIndivFullCents
  let capLim := if isJoint then blJointCapCents else blIndivCapCents
  if blCents < fullLim then dedCents
  else if blCents > capLim then 0
  else
    -- 100 × (1 − (BL − fullLim) / 3,000) % = (capLim − BL) / 3,000
    divRoundHalfUp (dedCents * (capLim - blCents)) blPhaseBandCents

/-- Art. 4.Uno.l disability qualification (Ley 3/2026 art. 82.1: ≥ 65 % general OR ≥ 33 % permanent intellectual/mental). -/
def qualifiesDisabilityL (c : Config) : Bool :=
  match c.disabilityPct, c.intellectualMentalDisabilityPct with
  | some p, some m => p >= disabledGeneralMinPctL || m >= disabledMentalMinPctL || c.permanentMentalDisability33
  | some p, none => p >= disabledGeneralMinPctL || c.permanentMentalDisability33
  | none, some m => m >= disabledMentalMinPctL || c.permanentMentalDisability33
  | none, none => c.permanentMentalDisability33 || c.disabilityQualifiesFlag

/-- Net out-of-pocket energy investment after public grant exclusion and ownership share (EUR). -/
def energyNetShareEur (c : Config) : Int :=
  let net := max 0 (c.energyInstallO - c.energyPublicGrant)
  divRoundHalfUp (net * c.energyOwnershipSharePct) 100

/-- Total investment outlay entering the art. 4.Dos net-wealth growth threshold (EUR).
Note: `letra j` involves no investment outlay. -/
def requiredInvestmentEur (c : Config) : Int :=
  max 0 c.firstHomeYoungK +
  max 0 c.disabledHomeL +
  max 0 c.housingGrantM +
  energyNetShareEur c +
  max 0 c.otherArt4DosInvestments

/-- Art. 4.Dos adjusted net-wealth growth (EUR), excluding unrealized valuation changes on still-held assets. -/
def adjustedNetWealthGrowthEur (c : Config) : Int :=
  let rawGrowth := match c.netWealthGrowthOverride with
    | some g => g
    | none => c.netWealthEnd - c.netWealthStart
  rawGrowth - c.unrealizedValuationChange

structure Outcome where
  -- Pre-art.4.Dos substantive deduction amounts (cents)
  preJ : Int := 0
  preK : Int := 0
  preL : Int := 0
  preM : Int := 0
  preO : Int := 0
  -- Art. 4.Dos net-wealth check results
  requiredInvEur : Int := 0
  adjustedGrowthEur : Int := 0
  wealthOkInvestment : Bool := true
  wealthOkJ : Bool := true
  jDeniedByLiteralArt4Dos : Bool := false
  wealthAssumedWhenOmitted : Bool := false
  -- Post-art.4.Dos deduction amounts (cents)
  dedJ : Int := 0
  dedK : Int := 0
  dedL : Int := 0
  dedM : Int := 0
  dedO : Int := 0
  -- Totals and LIRPF art. 77.1 b) cuota cap (EUR)
  totalClaimedBaseEur : Int := 0
  totalEligibleBaseEur : Int := 0
  rawTotalEur : Int := 0
  availableAutonomicCuotaEur : Int := 0
  appliedEur : Int := 0
  energyCarryforwardEur : Int := 0
  deriving Repr, Inhabited

def evaluate (c : Config) (ctx : TaxCtx) (availableAutonomicCuotaEur : Int) : Outcome :=
  -- 1. Art. 4.Uno.j): 5 % of gross housing rental income, max base 3,300 EUR (max 165 EUR).
  --    No art. 4.Cuatro income cap; no DA 16.ª requirement.
  let jConds := c.leaseStartedInYear && c.differentTenantIfUnder3Y && c.rentWithinRefPrice && c.depositWithGeneralitat
  let jBaseEur := if jConds then min (max 0 c.rentalGrossIncomeJ) rentalMaxBaseEurJ else 0
  let preJ := divRoundHalfUp (jBaseEur * 100 * rentalRateBpJ) 10000

  -- 2. Art. 4.Uno.k): 5 % of first habitual residence payments (excl. interest), age ≤ 35,
  --    art. 4.Cuatro/4.Cinco.1 BL limits, DA 16.ª payment method.
  let kEligible := c.firstHomeYoungK > 0 && ctx.minResidentAge <= firstHomeMaxAgeK && c.paidViaDa16
  let kRaw := if kEligible then divRoundHalfUp (c.firstHomeYoungK * 100 * firstHomeRateBpK) 10000 else 0
  let preK := applyBlPhaseOutCents kRaw ctx.blCents ctx.isJoint

  -- 3. Art. 4.Uno.l): 5 % of habitual residence payments (excl. interest), disability ≥ 65 % or
  --    permanent intellectual/mental ≥ 33 %, art. 4.Cuatro/4.Cinco.1 BL limits, DA 16.ª.
  let lEligible := c.disabledHomeL > 0 && qualifiesDisabilityL c && c.paidViaDa16
  let lRaw := if lEligible then divRoundHalfUp (c.disabledHomeL * 100 * disabledHomeRateBpL) 10000 else 0
  let preL := applyBlPhaseOutCents lRaw ctx.blCents ctx.isJoint

  -- 4. Art. 4.Uno.m): public-grant habitual residence acquisition/rehab (112 EUR prorated or
  --    urbanRegen autonomic avg general rate). Incompatible with k/l on same grant amounts; DA 16.ª.
  let mIncompatible := c.grantAlsoClaimedKL
  let mEligible := c.housingGrantM > 0 && c.paidViaDa16 && !mIncompatible
  let preM :=
    if !mEligible then 0
    else if c.grantKind == .urbanRegen then
      if ctx.blgCents <= 0 then 0
      else divRoundHalfUp (c.housingGrantM * 100 * ctx.ciaGeneralCents) ctx.blgCents
    else
      divRoundHalfUp (grantGeneralCentsM * (c.grantTaxpayers : Int)) (c.grantImputationYears : Int)

  -- 5. Art. 4.Uno.o): energy self-consumption / renewable installations (40 % habitual / 20 % second home),
  --    max base 8,800 EUR after grant exclusion and ownership share, DA 16.ª, CTE/business/CV/registry checks.
  let oShareEur := energyNetShareEur c
  let oConds :=
    oShareEur > 0 &&
    c.paidViaDa16 &&
    !c.energyMandatoryCte &&
    c.energyInValencia &&
    c.energyRegistered &&
    (!c.energyIsSecondHome || !c.energyBusinessUse)
  let oBaseEur := if oConds then min oShareEur energyMaxBaseEurO else 0
  let oRateBp := if c.energyIsSecondHome then energySecondRateBpO else energyHabitualRateBpO
  let preO := divRoundHalfUp (oBaseEur * 100 * oRateBp) 10000

  -- 6. Art. 4.Dos net-wealth growth test
  let reqInv := requiredInvestmentEur c
  let adjGrowth := adjustedNetWealthGrowthEur c
  let (wealthOkInv, wealthOkJLit, assumedOmitted) : Bool × Bool × Bool :=
    if c.hasWealthFigures then
      let okInv : Bool := decide (adjGrowth >= reqInv)
      let okJLit : Bool := if reqInv > 0 then decide (adjGrowth >= reqInv) else decide (adjGrowth > 0)
      (okInv, okJLit, false)
    else
      match c.netWealthTestMet with
      | some b => (b, b, false)
      | none => (true, false, decide (reqInv > 0))

  let wealthOkJ := if c.strictArt4DosLiteral then wealthOkJLit else true
  let jDeniedLit := c.strictArt4DosLiteral && preJ > 0 && !wealthOkJLit

  let dedJ := if wealthOkJ then preJ else 0
  let dedK := if wealthOkInv then preK else 0
  let dedL := if wealthOkInv then preL else 0
  let dedM := if wealthOkInv then preM else 0
  let dedO := if wealthOkInv then preO else 0

  -- 7. Sum & cap at available autonomic cuota (LIRPF art. 77.1 b))
  let rawTotalCents := dedJ + dedK + dedL + dedM + dedO
  let rawTotalEur := centsToEur rawTotalCents
  let avail := max 0 availableAutonomicCuotaEur
  let applied := min rawTotalEur avail

  -- Excess of art. 4.Uno.o) over remaining cuota after j, k, l, m carries forward 4 years
  let otherEur := centsToEur (dedJ + dedK + dedL + dedM)
  let oEur := centsToEur dedO
  let remainingForO := max 0 (avail - min otherEur avail)
  let carryO := max 0 (oEur - remainingForO)

  let claimedBase :=
    max 0 c.rentalGrossIncomeJ + max 0 c.firstHomeYoungK + max 0 c.disabledHomeL +
    max 0 c.housingGrantM + max 0 c.energyInstallO
  let eligibleBase :=
    (if dedJ > 0 then jBaseEur else 0) +
    (if dedK > 0 then max 0 c.firstHomeYoungK else 0) +
    (if dedL > 0 then max 0 c.disabledHomeL else 0) +
    (if dedM > 0 then max 0 c.housingGrantM else 0) +
    (if dedO > 0 then oBaseEur else 0)

  { preJ, preK, preL, preM, preO
    requiredInvEur := reqInv
    adjustedGrowthEur := adjGrowth
    wealthOkInvestment := wealthOkInv
    wealthOkJ := wealthOkJ
    jDeniedByLiteralArt4Dos := jDeniedLit
    wealthAssumedWhenOmitted := assumedOmitted
    dedJ, dedK, dedL, dedM, dedO
    totalClaimedBaseEur := claimedBase
    totalEligibleBaseEur := eligibleBase
    rawTotalEur := rawTotalEur
    availableAutonomicCuotaEur := avail
    appliedEur := applied
    energyCarryforwardEur := carryO }

/-! ## Available autonomic cuota from previous charges -/

def availableAutonomicCuota (prev : List Charge) : Int :=
  prev.foldl (fun acc ch =>
    if ch.oecd == .pit && (ch.level == .local || ch.level == .state) then
      acc + max 0 ch.due
    else acc) 0

/-! ## Statute note & family wiring -/

def statuteNote (c : Config) (o : Outcome) : String :=
  let reading := if c.strictArt4DosLiteral then "literal" else "purposive"
  let wealthStr :=
    if c.hasWealthFigures then
      s!"art.4.Dos adjGrowth={o.adjustedGrowthEur} vs reqInv={o.requiredInvEur} (invOk={o.wealthOkInvestment}, jOk={o.wealthOkJ})"
    else match c.netWealthTestMet with
      | some b => s!"art.4.Dos flag={b} (invOk={o.wealthOkInvestment}, jOk={o.wealthOkJ})"
      | none => s!"art.4.Dos unstated (invOk={o.wealthOkInvestment}, jOk={o.wealthOkJ})"
  let faultNote :=
    if o.jDeniedByLiteralArt4Dos then
      s!"; literal art.4.Dos obsolete letra j citation denied {centsToEur o.preJ} EUR"
    else ""
  s!"Comunitat Valenciana Ley 13/1997 arts. 4.Uno.j/k/l/m/o, 4.Dos ({reading}), 4.Cuatro, 4.Cinco.1, DA 16.ª & LIRPF art. 77.1 b): " ++
  s!"j={centsToEur o.dedJ}, k={centsToEur o.dedK}, l={centsToEur o.dedL}, m={centsToEur o.dedM}, o={centsToEur o.dedO} EUR; " ++
  s!"{wealthStr}; raw={o.rawTotalEur}, cuotaCap={o.availableAutonomicCuotaEur}, applied={o.appliedEur} EUR{faultNote}"

def charges (args : List String) (g : CanonGlobal) (prev : List Charge) : List Charge :=
  match parseConfig? g with
  | none => []
  | some c =>
    if !isValenciaRegion c.region then [] else
    let ctx := extractTaxCtx args g
    if !ctx.hasResidentAdult then [] else
    let avail := availableAutonomicCuota prev
    let o := evaluate c ctx avail
    [charge .pit
      "IRPF (Comunitat Valenciana): deducciones autonómicas vivienda/energía y test de patrimonio (Ley 13/1997 arts. 4.Uno.j/k/l/m/o, 4.Dos)"
      o.totalClaimedBaseEur (fun _ => o.totalEligibleBaseEur) (fun _ => 0)
      (credit := o.appliedEur) (refundable := true) (event := "year") (level := .state) (bearer := .entity)
      (statute := statuteNote c o)]

def family : Family :=
  { name := "1100 IRPF Comunitat Valenciana housing/energy deductions and art. 4.Dos net-wealth test (Ley 13/1997, 2026)",
    covers := [],
    run := charges }

def unsupported (args : List String) (g : CanonGlobal) : List String :=
  match parseConfig? g with
  | none => []
  | some c =>
    if !isValenciaRegion c.region then
      [s!"1100 Comunitat Valenciana Ley 13/1997 arts. 4.Uno.j/k/l/m/o, 4.Dos: region={c.region} is outside Comunitat Valenciana; regional deduction not applied"]
    else
      let ctx := extractTaxCtx args g
      if !ctx.hasResidentAdult then
        ["1100 Comunitat Valenciana Ley 13/1997 art. 4.Uno: non-resident household taxed under IRNR; regional IRPF deductions not applicable"]
      else
        let o := evaluate c ctx 1000000000
        let n1 :=
          if o.jDeniedByLiteralArt4Dos then
            [s!"1100 Comunitat Valenciana Ley 13/1997 art. 4.Dos (literal reading): art. 4.Dos still cites letra j alongside investment deductions k, l, m, o after Ley 27/2018 converted letra j into a non-investment rental-income deduction and DA 16.ª dropped j; literal application denies {centsToEur o.preJ} EUR"]
          else []
        let n2 :=
          if c.housingGrantM > 0 && c.grantKind == .urbanRegen then
            ["1100 Comunitat Valenciana Ley 13/1997 art. 4.Uno.m (urbanRegen): autonomic general average tax rate computed from the ES model's baseline autonomous scale rather than the separate Ley 13/1997 art. 2 Valencia rate table"]
          else []
        let n3 :=
          if o.wealthAssumedWhenOmitted then
            ["1100 Comunitat Valenciana Ley 13/1997 art. 4.Dos: start/end net-wealth figures omitted; investment net-wealth growth condition assumed satisfied"]
          else []
        let n4 :=
          if ctx.multiReturnSeparate then
            ["1100 Comunitat Valenciana Ley 13/1997 art. 4.Cuatro/4.Cinco.1: multi-adult separate filing evaluated against the primary return's base liquidable"]
          else []
        n1 ++ n2 ++ n3 ++ n4

/-! ## Verification guards (2026 statutory boundary tests) -/

private def ctxVc4 : TaxCtx :=
  -- ES_vc4: age 38, wages 40,000 EUR -> blg = 35,400 EUR, cia = 3,331.82 EUR
  { isJoint := false, blCents := 3540000, blgCents := 3540000, ciaGeneralCents := 333182, minResidentAge := 38 }

private def ctxYoungLow : TaxCtx :=
  -- Age 30, BL = 25,000 EUR (< 27,000 full threshold)
  { isJoint := false, blCents := 2500000, blgCents := 2500000, ciaGeneralCents := 200000, minResidentAge := 30 }

private def ctxYoungMid : TaxCtx :=
  -- Age 35, BL = 28,500 EUR (exact midpoint of 27,000..30,000 phase-out -> 50 %)
  { isJoint := false, blCents := 2850000, blgCents := 2850000, ciaGeneralCents := 250000, minResidentAge := 35 }

private def ctxJointMid : TaxCtx :=
  -- Joint return, BL = 45,500 EUR (exact midpoint of 44,000..47,000 phase-out -> 50 %)
  { isJoint := true, blCents := 4550000, blgCents := 4550000, ciaGeneralCents := 420000, minResidentAge := 34 }

-- 1. Art. 4.Uno.j: 5 % of 3,300 EUR = 165 EUR (capped at 3,300 EUR base; no art. 4.Cuatro income cap at BL=35,400)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evaluate { region := "ES-VC", rentalGrossIncomeJ := 6000 } ctxVc4 3332).appliedEur == 165
#guard (evaluate { region := "ES-VC", rentalGrossIncomeJ := 2000 } ctxVc4 3332).appliedEur == 100
#guard (evaluate { region := "ES-VC", rentalGrossIncomeJ := 3300, depositWithGeneralitat := false } ctxVc4 3332).appliedEur == 0

-- 2. Art. 4.Dos drafting fault on letra j: purposive allows 165 EUR even with flat/negative wealth; literal denies 165 EUR unless wealth strictly grows
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evaluate { region := "ES-VC", rentalGrossIncomeJ := 3300, hasWealthFigures := true, netWealthStart := 100000, netWealthEnd := 100000, strictArt4DosLiteral := false } ctxVc4 3332).appliedEur == 165
#guard (evaluate { region := "ES-VC", rentalGrossIncomeJ := 3300, hasWealthFigures := true, netWealthStart := 100000, netWealthEnd := 100000, strictArt4DosLiteral := true } ctxVc4 3332).appliedEur == 0
#guard (evaluate { region := "ES-VC", rentalGrossIncomeJ := 3300, hasWealthFigures := true, netWealthStart := 100000, netWealthEnd := 100000, strictArt4DosLiteral := true } ctxVc4 3332).jDeniedByLiteralArt4Dos == true
#guard (evaluate { region := "ES-VC", rentalGrossIncomeJ := 3300, hasWealthFigures := true, netWealthStart := 100000, netWealthEnd := 100001, strictArt4DosLiteral := true } ctxVc4 3332).appliedEur == 165

-- 3. Combined j + o when net-wealth growth is below investment o: o denied under both readings; j survives purposive (165) but fails literal (0)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evaluate { region := "ES-VC", rentalGrossIncomeJ := 3300, energyInstallO := 5000, hasWealthFigures := true, netWealthStart := 100000, netWealthEnd := 103000, strictArt4DosLiteral := false } ctxVc4 3332).appliedEur == 165
#guard (evaluate { region := "ES-VC", rentalGrossIncomeJ := 3300, energyInstallO := 5000, hasWealthFigures := true, netWealthStart := 100000, netWealthEnd := 103000, strictArt4DosLiteral := true } ctxVc4 3332).appliedEur == 0

-- 4. Art. 4.Uno.k: 5 % first home (age <= 35) + art. 4.Cuatro/4.Cinco.1 phase-out (27k..30k indiv, 44k..47k joint)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evaluate { region := "ES-VC", firstHomeYoungK := 10000, hasWealthFigures := true, netWealthStart := 50000, netWealthEnd := 60000 } ctxYoungLow 2000).appliedEur == 500
#guard (evaluate { region := "ES-VC", firstHomeYoungK := 10000, hasWealthFigures := true, netWealthStart := 50000, netWealthEnd := 60000 } ctxYoungMid 2500).appliedEur == 250
#guard (evaluate { region := "ES-VC", firstHomeYoungK := 10000, hasWealthFigures := true, netWealthStart := 50000, netWealthEnd := 60000 } ctxJointMid 4200).appliedEur == 250
-- Age 38 (> 35) and BL 35,400 (> 30,000) both disqualify k
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evaluate { region := "ES-VC", firstHomeYoungK := 10000, hasWealthFigures := true, netWealthStart := 50000, netWealthEnd := 60000 } ctxVc4 3332).appliedEur == 0

-- 5. Art. 4.Uno.l (Ley 3/2026 art. 82.1): disability >= 65 % general OR >= 33 % permanent intellectual/mental
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evaluate { region := "ES-VC", disabledHomeL := 10000, disabilityPct := some 65, hasWealthFigures := true, netWealthStart := 50000, netWealthEnd := 60000 } ctxYoungLow 2000).appliedEur == 500
#guard (evaluate { region := "ES-VC", disabledHomeL := 10000, disabilityPct := some 50, hasWealthFigures := true, netWealthStart := 50000, netWealthEnd := 60000 } ctxYoungLow 2000).appliedEur == 0
#guard (evaluate { region := "ES-VC", disabledHomeL := 10000, intellectualMentalDisabilityPct := some 33, hasWealthFigures := true, netWealthStart := 50000, netWealthEnd := 60000 } ctxYoungLow 2000).appliedEur == 500
-- Compatibility of j, k, l (165 + 500 + 500 = 1,165 EUR)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evaluate { region := "ES-VC", rentalGrossIncomeJ := 3300, firstHomeYoungK := 10000, disabledHomeL := 10000, hasWealthFigures := true, netWealthStart := 50000, netWealthEnd := 70000 } ctxYoungLow 2000).appliedEur == 1165

-- 6. Art. 4.Uno.m: 112 EUR prorated + urbanRegen avg rate + incompatibility with k/l
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evaluate { region := "ES-VC", housingGrantM := 3000, hasWealthFigures := true, netWealthStart := 50000, netWealthEnd := 53000 } ctxVc4 3332).appliedEur == 112
#guard (evaluate { region := "ES-VC", housingGrantM := 3000, grantImputationYears := 4, hasWealthFigures := true, netWealthStart := 50000, netWealthEnd := 53000 } ctxVc4 3332).appliedEur == 28
#guard (evaluate { region := "ES-VC", housingGrantM := 5000, grantKind := .urbanRegen, hasWealthFigures := true, netWealthStart := 50000, netWealthEnd := 55000 } ctxYoungLow 2000).appliedEur == 400 -- avg rate 2000/25000 = 8 % -> 400 EUR
#guard (evaluate { region := "ES-VC", firstHomeYoungK := 5000, housingGrantM := 5000, grantAlsoClaimedKL := true, hasWealthFigures := true, netWealthStart := 50000, netWealthEnd := 60000 } ctxYoungLow 2000).appliedEur == 250 -- k=250, m=0

-- 7. Art. 4.Uno.o: 40 % habitual (max 3,520), 20 % second home (max 1,760), 8,800 EUR base cap, public grant exclusion, CTE exclusion, DA 16.ª
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evaluate { region := "ES-VC", energyInstallO := 10000, hasWealthFigures := true, netWealthStart := 50000, netWealthEnd := 60000 } ctxVc4 4000).appliedEur == 3520
#guard (evaluate { region := "ES-VC", energyInstallO := 10000, energyIsSecondHome := true, hasWealthFigures := true, netWealthStart := 50000, netWealthEnd := 60000 } ctxVc4 4000).appliedEur == 1760
#guard (evaluate { region := "ES-VC", energyInstallO := 10000, energyPublicGrant := 3000, hasWealthFigures := true, netWealthStart := 50000, netWealthEnd := 57000 } ctxVc4 4000).appliedEur == 2800
#guard (evaluate { region := "ES-VC", energyInstallO := 5000, energyMandatoryCte := true, hasWealthFigures := true, netWealthStart := 50000, netWealthEnd := 55000 } ctxVc4 4000).appliedEur == 0
#guard (evaluate { region := "ES-VC", energyInstallO := 5000, paidViaDa16 := false, hasWealthFigures := true, netWealthStart := 50000, netWealthEnd := 55000 } ctxVc4 4000).appliedEur == 0

-- 8. Art. 4.Dos sentence 2: unrealized appreciation excluded (blocks o); unrealized depreciation excluded (allows o)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evaluate { region := "ES-VC", energyInstallO := 5000, hasWealthFigures := true, netWealthStart := 100000, netWealthEnd := 108000, unrealizedValuationChange := 4000 } ctxVc4 3332).appliedEur == 0
#guard (evaluate { region := "ES-VC", energyInstallO := 5000, hasWealthFigures := true, netWealthStart := 100000, netWealthEnd := 103000, unrealizedValuationChange := -2000 } ctxVc4 3332).appliedEur == 2000

-- 9. LIRPF art. 77.1 b) autonomic cuota cap & art. 4.Uno.o 4-year carryforward
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evaluate { region := "ES-VC", energyInstallO := 8800, hasWealthFigures := true, netWealthStart := 50000, netWealthEnd := 58800 } ctxVc4 3332).appliedEur == 3332
#guard (evaluate { region := "ES-VC", energyInstallO := 8800, hasWealthFigures := true, netWealthStart := 50000, netWealthEnd := 58800 } ctxVc4 3332).energyCarryforwardEur == 188

-- 10. Region matching
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard isValenciaRegion "ES-VC" == true
#guard isValenciaRegion "Comunitat Valenciana" == true
#guard isValenciaRegion "ES-MD" == false

-- O2C pins (Ley 13/1997 Comunitat Valenciana art. 4.Uno j/k/l/o, text as in force 2026): odd base 2,345 EUR keeps cents.
-- provenance: statute (art. 4.Uno.j/k/l «el 5 %»: 2,345 x 5 % = 117.25 EUR = 11,725 cents)
#guard (evaluate { region := "ES-VC", rentalGrossIncomeJ := 2345 } ctxVc4 3332).preJ == 11725
-- provenance: statute (art. 4.Uno.k «el 5 %», age 30 <= 35, BL 25,000 < 27,000: 2,345 x 5 % = 11,725 cents)
#guard (evaluate { region := "ES-VC", firstHomeYoungK := 2345 } ctxYoungLow 2000).preK == 11725
-- provenance: statute (art. 4.Uno.l «el 5 %», disability 65 %: 2,345 x 5 % = 11,725 cents)
#guard (evaluate { region := "ES-VC", disabledHomeL := 2345, disabilityPct := some 65 } ctxYoungLow 2000).preL == 11725
-- provenance: statute (art. 4.Uno.o «un 40 %», habitual home: 2,345 x 40 % = 938.00 EUR = 93,800 cents)
#guard (evaluate { region := "ES-VC", energyInstallO := 2345 } ctxVc4 4000).preO == 93800
private def o2cG (s : String) : Option Config :=
  match Lean.Json.parse s with
  | .ok j => match TaxKernel.Global.parseGlobal j with | .ok g => parseConfig? g | .error _ => none
  | .error _ => none
-- provenance: property (an ownership share is at most 100 %; absent share = full ownership 100 %)
#guard ((o2cG "{\"id\":\"o2cv1\",\"household\":{\"id\":\"o2cv1\",\"adults\":[{\"age\":30,\"wages\":20000}],\"region\":\"ES-VC\",\"vcEnergyInstallO\":2345,\"vcEnergyOwnershipSharePct\":150}}").map (·.energyOwnershipSharePct)) == some 100
-- provenance: property (absent ownership share = 100 %)
#guard ((o2cG "{\"id\":\"o2cv2\",\"household\":{\"id\":\"o2cv2\",\"adults\":[{\"age\":30,\"wages\":20000}],\"region\":\"ES-VC\",\"vcEnergyInstallO\":2345}}").map (·.energyOwnershipSharePct)) == some 100

end EsGlobal.Y2026.Req85ValenciaHousingWealth

-- B7 statute tests: begin (euro cents, 2026; expected values by arithmetic from the anchored Ley 13/1997 (Comunitat Valenciana) amounts (EsGlobal/Anchors.lean); not the model's output)
/- Ley 13/1997 art. 4.Cuatro (in force 2026): the housing deductions need the base liquidable general + del ahorro at most
   30.000 euros (individual) / 47.000 (joint), in full to 27.000 / 44.000 and reduced in between by
   (base - 27.000) / 3.000 (joint: - 44.000). A deduction of 100 euros (10.000 cents): base 26.000 -> 10.000;
   28.500 -> 5.000; 30.000 -> 0 (100 x (30.000 - 30.000) / 3.000); 30.000,01 -> 0; joint 45.500 -> 5.000; 47.000,01 -> 0. -/
-- provenance: statute (Ley 13/1997 (C. Valenciana) art. 4.Cuatro, via anchors anchor_Es_Req85_cap_a21 / anchor_Es_Req85_cap_blJointCapCents_a21 / anchor_Es_Req85_phase_a21 / anchor_Es_Req85_phase_blJointFullCents_a21 / anchor_Es_Req85_phase_blPhaseBandCents_a21)
#guard [EsGlobal.Y2026.Req85ValenciaHousingWealth.applyBlPhaseOutCents 10000 2600000 false,
  EsGlobal.Y2026.Req85ValenciaHousingWealth.applyBlPhaseOutCents 10000 2850000 false,
  EsGlobal.Y2026.Req85ValenciaHousingWealth.applyBlPhaseOutCents 10000 3000000 false,
  EsGlobal.Y2026.Req85ValenciaHousingWealth.applyBlPhaseOutCents 10000 3000001 false,
  EsGlobal.Y2026.Req85ValenciaHousingWealth.applyBlPhaseOutCents 10000 4550000 true,
  EsGlobal.Y2026.Req85ValenciaHousingWealth.applyBlPhaseOutCents 10000 4700001 true] == [10000, 5000, 0, 0, 5000, 0]
/- Art. 4.Uno.l): persons "con un grado de discapacidad igual o superior al 65 %; o un grado de discapacidad intelectual o
   mental reconocido de manera permanente igual o superior al 33 %": 65 % -> yes, 64 % -> no; intellectual 33 % -> yes,
   32 % -> no. -/
-- provenance: statute (Ley 13/1997 (C. Valenciana) art. 4.Uno.l), via anchors anchor_Es_Req85_l_disabledGeneralMinPctL_a21 / anchor_Es_Req85_l_disabledMentalMinPctL_a21)
#guard [EsGlobal.Y2026.Req85ValenciaHousingWealth.qualifiesDisabilityL { (default : EsGlobal.Y2026.Req85ValenciaHousingWealth.Config) with disabilityPct := some 65 },
  EsGlobal.Y2026.Req85ValenciaHousingWealth.qualifiesDisabilityL { (default : EsGlobal.Y2026.Req85ValenciaHousingWealth.Config) with disabilityPct := some 64 },
  EsGlobal.Y2026.Req85ValenciaHousingWealth.qualifiesDisabilityL { (default : EsGlobal.Y2026.Req85ValenciaHousingWealth.Config) with intellectualMentalDisabilityPct := some 33 },
  EsGlobal.Y2026.Req85ValenciaHousingWealth.qualifiesDisabilityL { (default : EsGlobal.Y2026.Req85ValenciaHousingWealth.Config) with intellectualMentalDisabilityPct := some 32 }] == [true, false, true, false]
-- B7 statute tests: end
