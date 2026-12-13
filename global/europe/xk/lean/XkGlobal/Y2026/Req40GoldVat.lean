import TaxKernel.Global
import TaxKernel.Global2.InputVocab
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# XK 2026: 5111 VAT special scheme for investment gold (Law No. 05/L-037 art. 62; AI MF-No. 05/2016)

## Official sources (in force for tax year 2026)
1. **Law No. 05/L-037 on Value Added Tax** (`LIGJI NR. 05/L-037 PËR TATIMIN MBI VLERËN E SHTUAR`),
   Official Gazette of the Republic of Kosovo No. 23/2015 (published 17.08.2015, in force 01.09.2015).
   URL: `https://gzk.rks-gov.net/ActDetail.aspx?ActID=11015`
   - Albanian PDF sha256: `dfb7abd9d75d9c6a01225f2a48ea9d2ace0e0afcda69445a4088b121b41ab2f5`
   - English PDF sha256: `2786dd60109480580ec1f3ab99b3d81c10756d30a9af20d994bc6fe88f80913b`
2. **Administrative Instruction MF-No. 05/2016 on the Special Scheme for Investment Gold**
   (`UDHËZIM ADMINISTRATIV MF -Nr. 05/2016 PËR SKEMËN E VEÇANTË PËR ARIN E INVESTUESHËM`),
   signed 15.07.2016.
   URL: `https://gzk.rks-gov.net/ActDetail.aspx?ActID=12736`
   - Trilingual PDF sha256: `fee91346167e38e0f64a3196ac645fa37a8c421dce17ea0609f086bf3e37bb7f`
3. **Law No. 08/L-276** (OG No. 24/2024, published 27.12.2024),
   URL: `https://gzk.rks-gov.net/ActDetail.aspx?ActID=100032`
   - Albanian PDF sha256: `300fc086089c757838dcc55645690faa179dc531d8699009241022c183fbd080`
   - Verified: Chapter XXXVI (arts. 48–49) amends only arts. 52(1.4.6) and 61 of Law 05/L-037;
     arts. 6, 26, and 62 are unamended and remain in force for 2026.

## Statutory figures and verbatim Albanian text (tax year 2026)
- Standard VAT rate (Law 05/L-037 art. 26(1)): 18% (`1800` bp) —
  *"Norma standarde e TVSH-së është tetëmbëdhjetë përqind (18%)"*.
- VAT registration threshold (Law 05/L-037 art. 6(1)): EUR 30,000 —
  *"qarkullimi i gjithmbarshëm ... tejkalon tridhjetë mijë (30.000) Euro"*.
- Bar/wafer definition (Law 05/L-037 art. 62(2.1); AI MF-05/2016 art. 3(1.7.1)):
  purity `>= 995/1000` (AI: *"nëntëqindenëntëdhjetepesë të mijtat (995/1000)"*;
  literal Law 05/L-037 text: *"nëntëqind e nëntëdhjetë e pesë mijë (995.000)"*),
  weight accepted by bullion markets and not `< 1 g`
  (*"me përjashtim për shufrat e vogla ose vaferët me peshë më të vogël se një (1) gram"*).
- Gold coin definition (Law 05/L-037 art. 62(2.2); AI MF-05/2016 art. 3(1.7.2)):
  purity `>= 900/1000` (AI: *"nëntëqind të mijtat (900/1000)"*; literal Law text: `900.000`),
  minted after 1800 (*"që janë prodhuar pas vitit 1800"*),
  is or has been legal tender (*"ka ose ka pasur tender ligjor në vendin e origjinës"*),
  normally sold at a price not exceeding open market value of gold content by more than 80%
  (*"nuk e tejkalon vlerën e hapur të tregut të arit që gjendet në monedha më shumë se tetëdhjetë përqind (80%)"*),
  and not sold for numismatic interest (*"nuk duhet të konsiderohen që do të shiten për interes numizmatik"*).
- Exemption (Law 05/L-037 art. 62(3.1)–(3.2); AI MF-05/2016 art. 7):
  supplies, imports, certificates, gold accounts, gold loans/swaps, futures/forwards, and
  intermediary agent services in investment gold are VAT-exempt (`0%`).
- Option to tax (Law 05/L-037 art. 62(3.3); AI MF-05/2016 art. 9):
  - art. 62(3.3.1): producers/transformers supplying to another taxable person (`18%`).
  - art. 62(3.3.2): industrial-gold suppliers supplying art. 62(2.1) bars/wafers to another taxable person (`18%`).
  - art. 62(3.3.3): intermediary agents when supplier opted to tax (literal Law 05/L-037 cites `3.3.2`
    instead of `3.2`; AI MF-05/2016 art. 9(4) omits the erroneous sub-paragraph reference).
- Input VAT deduction (Law 05/L-037 art. 62(4); AI MF-05/2016 art. 8):
  - art. 62(4.1.1)–(4.1.3): VAT on opted-in investment gold, on non-investment gold transformed into
    investment gold, and on form/weight/purity transformation services is deductible even when subsequent
    supply is VAT-exempt.
  - art. 62(4.2): VAT on goods/services directly linked to production/transformation (English Law text
    and AI MF-05/2016 art. 8(2): *"as if the subsequent supply ... were taxed"*; Albanian Law text:
    *"nëse furnizimi pasues ... është tatuar"* — "if the subsequent supply ... is taxed").
- Processed gold / jewellery (AI MF-05/2016 arts. 4–6):
  raw 24k (999/1000) gold value is excluded from the 18% VAT base on import or domestic supply only
  when pure-gold percentage and gold value are stated separately on the invoice (`art. 5(4)`, `art. 6(2)`);
  otherwise the full value is subject to 18% VAT (`art. 6(4)`).

## Input keys (read from `company` for company lines, with fallback to top-level JSON)
When none of the activation keys are present, this family emits no charges and no notes.
- Activation / single-transaction flat keys:
  - `investmentGold` (`Bool`, default `false`): activates a single investment-gold transaction; defaults
    value to `investmentGoldValue`, then `company.revenue`, then `company.turnover`.
  - `investmentGoldValue` (`Int` EUR): single transaction value.
  - `goldTransactionKind` (`String`): single transaction kind (see `kind` below).
- Multi-transaction array:
  - `investmentGoldTransactions` (`Array` of transaction objects):
    - `kind` (`String`, default `"supply"`): `"supply"`, `"import"`, `"certificate"`, `"account"`,
      `"loan"`, `"swap"`, `"futures"`, `"forward"`, `"agentService"`, `"processedGoldSupply"`,
      `"processedGoldImport"`.
    - `form` (`String`, default `"bar"`): `"bar"`, `"wafer"`, `"coin"`.
    - `value` (or `amount` / `net`, `Int` EUR).
    - `purityThousandths` (`Int`, default `995` for bar/wafer, `900` for coin).
    - `weightGrams` (`Int`, default `100`) / `weightMg` (`Int`, overrides `weightGrams * 1000`).
    - `marketAcceptedWeight` (`Bool`, default `true`).
    - `mintYear` (`Int`, default `2000`, coins).
    - `legalTender` (`Bool`, default `true`, coins).
    - `goldContentValue` (`Int`, default `value`, coins; checks `100 * value <= 180 * goldContentValue`).
    - `numismatic` (`Bool`, default `false`, coins).
    - `optToTax` (`Bool`, default `false`).
    - `supplierRole` (`String`, default `"dealer"`): `"dealer"`, `"producer"`, `"transformer"`, `"industrial"`.
    - `buyerTaxable` (`Bool`, default `true`).
    - `supplierOptedToTax` (`Bool`, default `false`, for `"agentService"`).
    - `rawGoldValue` (`Int`, default `0`, for processed gold under AI MF-05/2016 arts. 4–6).
    - `goldValueSeparatedOnInvoice` (`Bool`, default `false`, for processed gold).
    - `strictLawText` (`Bool`, default `false`; also readable at company/top level):
      `false` applies AI MF-05/2016 substantive thresholds (`995/1000`, `900/1000`, AI art. 9(4), AI art. 8(2));
      `true` applies literal enacted Law 05/L-037 art. 62 text (`995.000`/`900.000` purity figures,
      broken `3.3.2` cross-reference in art. 62(3.3.3), and Albanian `"nëse ... është tatuar"` in art. 62(4.2)).
- Input VAT deduction keys (Law 05/L-037 art. 62(4), `Int` EUR):
  - `inputVatOptedGold` (`art. 62(4.1.1)`)
  - `inputVatNonInvestmentGold` (`art. 62(4.1.2)`)
  - `inputVatGoldTransformServices` (`art. 62(4.1.3)`)
  - `inputVatProductionLinked` (`art. 62(4.2)`, requires `supplierRole` in `"producer"`/`"transformer"`)
- Registration override:
  - `vatRegistered` / `consumptionTaxRegistered` (`Bool`, default `false`).
-/

namespace XkGlobal.Y2026.Req40GoldVat
open Lean TaxKernel TaxKernel.Global

def familyName : String :=
  "5111 Tatimi mbi vlerën e shtuar — ari i investueshëm (Law 05/L-037 art. 62)"

def taxLabel : String :=
  "Tatimi mbi vlerën e shtuar (ari i investueshëm)"

def standardRateBp : Int := 1800
def registrationThreshold : Int := 30000

private def hasKey (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

private def strField2 (p s : Json) (k : String) (dflt : String := "") : String :=
  if hasKey p k then strField p k
  else if hasKey s k then strField s k
  else dflt

private def intField2 (p s : Json) (k : String) (dflt : Int := 0) : Int :=
  if hasKey p k then intField p k dflt
  else if hasKey s k then intField s k dflt
  else dflt

private def boolField2 (p s : Json) (k : String) (dflt : Bool := false) : Bool :=
  if hasKey p k then boolField p k dflt
  else if hasKey s k then boolField s k dflt
  else dflt

private def arrField2 (p s : Json) (k : String) : Array Json :=
  if hasKey p k then arrField p k
  else arrField s k

/-- The physical form of a gold item (AI MF-05/2016 art. 3(1.7): bars or wafers, coins). L057 (reviewer D4 2026-12-12): was
a String compared with literals; a value outside the list is `other`, which qualifies as no investment gold (as the
String did) and is now reported in the notes. -/
inductive GoldForm where
  | bar | wafer | coin | other (text : String)
  deriving Repr, BEq, Inhabited

def GoldForm.ofString : String → GoldForm
  | "bar" => .bar | "wafer" => .wafer | "coin" => .coin | s => .other s

/-- The supplier's role for the option to tax (Law 05/L-037 art. 62(3.3.1)–(3.3.2)). L057 (reviewer D4 2026-12-12): was a
String; a value outside the list is `other` (no option to tax, as before) and is reported in the notes. -/
inductive GoldRole where
  | dealer | producer | transformer | industrial | other (text : String)
  deriving Repr, BEq, Inhabited

def GoldRole.ofString : String → GoldRole
  | "dealer" => .dealer | "producer" => .producer | "transformer" => .transformer | "industrial" => .industrial
  | s => .other s

def GoldForm.isBarOrWafer : GoldForm → Bool | .bar | .wafer => true | _ => false
def GoldRole.isProducer : GoldRole → Bool | .producer | .transformer => true | _ => false

/-- L057 (reviewer D9 2026-12-12): the gold transaction's kind (was the input text): the kinds this rule names; any other
text is kept (`other`) and meets none of them, as the text did. -/
inductive GoldTxKind where
  | supply | «import» | processedGoldImport | processedGoldSupply | agentService | certificate
  | account | loan | swap | futures | forward
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def GoldTxKind.ofString : String → GoldTxKind
  | "supply" => .supply
  | "import" => .«import»
  | "processedGoldImport" => .processedGoldImport
  | "processedGoldSupply" => .processedGoldSupply
  | "agentService" => .agentService
  | "certificate" => .certificate
  | "account" => .account
  | "loan" => .loan
  | "swap" => .swap
  | "futures" => .futures
  | "forward" => .forward
  | s => .other s

def GoldTxKind.text : GoldTxKind → String
  | .supply => "supply"
  | .«import» => "import"
  | .processedGoldImport => "processedGoldImport"
  | .processedGoldSupply => "processedGoldSupply"
  | .agentService => "agentService"
  | .certificate => "certificate"
  | .account => "account"
  | .loan => "loan"
  | .swap => "swap"
  | .futures => "futures"
  | .forward => "forward"
  | .other s => s

instance : ToString GoldTxKind := ⟨GoldTxKind.text⟩

-- provenance: regression (the reader round-trips every text)
#guard ["supply", "import", "processedGoldImport", "processedGoldSupply", "agentService", "certificate", "account", "loan", "swap",
  "futures", "forward", "Supply", ""].all fun t => (GoldTxKind.ofString t).text == t

structure GoldTx where
  kind : GoldTxKind := .supply
  form : GoldForm := .bar
  value : Int := 0
  purityThousandths : Int := 995
  weightMg : Int := 100000
  marketAcceptedWeight : Bool := true
  mintYear : Int := 2000
  legalTender : Bool := true
  goldContentValue : Int := 0
  numismatic : Bool := false
  optToTax : Bool := false
  supplierRole : GoldRole := .dealer
  buyerTaxable : Bool := true
  supplierOptedToTax : Bool := false
  rawGoldValue : Int := 0
  goldValueSeparatedOnInvoice : Bool := false
  strictLawText : Bool := false
  deriving Repr, Inhabited

structure GoldInput where
  active : Bool := false
  txs : List GoldTx := []
  strictLawText : Bool := false
  supplierRole : GoldRole := .dealer
  vatRegistered : Bool := false
  effectiveTurnover : Int := 0
  inputVatOptedGold : Int := 0
  inputVatNonInvestmentGold : Int := 0
  inputVatGoldTransformServices : Int := 0
  inputVatProductionLinked : Int := 0
  deriving Repr, Inhabited

private def parseTx (j parent : Json) (defaultValue : Int) (parentRole : String) (parentStrict : Bool) : GoldTx :=
  let kind :=
    let k := TaxKernel.K.«kind».str j
    if k != "" then k
    else
      let k2 := TaxKernel.K.«goldTransactionKind».str j
      if k2 != "" then k2 else "supply"
  let form :=
    let f := TaxKernel.K.«form».str j
    GoldForm.ofString (if f != "" then f else "bar")
  let value :=
    if TaxKernel.K.«value».has j then TaxKernel.K.«value».int j
    else if TaxKernel.K.«amount».has j then TaxKernel.K.«amount».int j
    else if TaxKernel.K.«net».has j then TaxKernel.K.«net».int j
    else if TaxKernel.K.«investmentGoldValue».has j then TaxKernel.K.«investmentGoldValue».int j
    else defaultValue
  let defaultPurity := if form == .coin then 900 else 995
  let purityThousandths := TaxKernel.K.«purityThousandths».int j defaultPurity
  let weightMg :=
    if TaxKernel.K.«weightMg».has j then TaxKernel.K.«weightMg».int j
    else if TaxKernel.K.«weightGrams».has j then TaxKernel.K.«weightGrams».int j * 1000
    else 100000
  let marketAcceptedWeight := TaxKernel.K.«marketAcceptedWeight».bool j true
  let mintYear := TaxKernel.K.«mintYear».int j 2000
  let legalTender := TaxKernel.K.«legalTender».bool j true
  let goldContentValue :=
    if TaxKernel.K.«goldContentValue».has j then TaxKernel.K.«goldContentValue».int j else value
  let numismatic := TaxKernel.K.«numismatic».bool j false
  let optToTax := TaxKernel.K.«optToTax».bool j (TaxKernel.K.«optToTax».bool parent false)
  let supplierRole :=
    let r := TaxKernel.K.«supplierRole».str j
    GoldRole.ofString (if r != "" then r else parentRole)
  let buyerTaxable := TaxKernel.K.«buyerTaxable».bool j (TaxKernel.K.«buyerTaxable».bool parent true)
  let supplierOptedToTax := TaxKernel.K.«supplierOptedToTax».bool j (TaxKernel.K.«supplierOptedToTax».bool parent false)
  let rawGoldValue := TaxKernel.K.«rawGoldValue».int j 0
  let goldValueSeparatedOnInvoice := TaxKernel.K.«goldValueSeparatedOnInvoice».bool j false
  let strictLawText := TaxKernel.K.«strictLawText».bool j parentStrict
  { kind := GoldTxKind.ofString kind, form, value := max 0 value, purityThousandths, weightMg, marketAcceptedWeight,
    mintYear, legalTender, goldContentValue := max 0 goldContentValue, numismatic,
    optToTax, supplierRole, buyerTaxable, supplierOptedToTax,
    rawGoldValue := max 0 rawGoldValue, goldValueSeparatedOnInvoice, strictLawText }

def readInput (g : CanonGlobal) : GoldInput :=
  let comp := if g.entity == .company then g.raw.getObjValD TaxKernel.K.«company».name else Json.null
  let p := if g.entity == .company then comp else g.raw
  let s := g.raw
  let arr := arrField2 p s "investmentGoldTransactions"
  let flagGold := boolField2 p s "investmentGold" false
  let flatVal := intField2 p s "investmentGoldValue" 0
  let flatKind := strField2 p s "goldTransactionKind" ""
  let inOpt := max 0 (intField2 p s "inputVatOptedGold" 0)
  let inNonInv := max 0 (intField2 p s "inputVatNonInvestmentGold" 0)
  let inTrans := max 0 (intField2 p s "inputVatGoldTransformServices" 0)
  let inProd := max 0 (intField2 p s "inputVatProductionLinked" 0)
  let hasInputVat := inOpt > 0 || inNonInv > 0 || inTrans > 0 || inProd > 0
  let active := !arr.isEmpty || flagGold || flatVal > 0 || flatKind != "" || hasInputVat
  if !active then
    {}
  else
    let parentStrict := boolField2 p s "strictLawText" false
    let parentRole :=
      let r := strField2 p s "supplierRole" ""
      if r != "" then r else "dealer"
    let revenue := max g.company.turnover (TaxKernel.K.«revenue».int comp 0)
    let fallbackVal := if flatVal > 0 then flatVal else revenue
    let txs : List GoldTx :=
      if !arr.isEmpty then
        arr.toList.map (fun item => parseTx item p 0 parentRole parentStrict)
      else if flagGold || flatVal > 0 || flatKind != "" then
        let flatObj :=
          if TaxKernel.K.«investmentGold».has p || TaxKernel.K.«investmentGoldValue».has p || TaxKernel.K.«goldTransactionKind».has p
          then p else s
        let tx0 := parseTx flatObj p fallbackVal parentRole parentStrict
        let kind' := if flatKind != "" then GoldTxKind.ofString flatKind else tx0.kind
        [{ tx0 with kind := kind' }]
      else
        []
    let domesticSum := isum ((txs.filter (fun t => t.kind != .«import» && t.kind != .processedGoldImport)).map (·.value))
    let effectiveTurnover := max revenue domesticSum
    let vatRegistered :=
      boolField2 p s "vatRegistered" false || boolField2 p s "consumptionTaxRegistered" false
    { active := true, txs, strictLawText := parentStrict, supplierRole := GoldRole.ofString parentRole,
      vatRegistered, effectiveTurnover,
      inputVatOptedGold := inOpt, inputVatNonInvestmentGold := inNonInv,
      inputVatGoldTransformServices := inTrans, inputVatProductionLinked := inProd }

/-- L057 (reviewer D10 2026-12-12): every gold transaction whose kind is not a `GoldTxKind` the rule names (kept as
`other` text, meeting no kind test), named in `"assumedInputs"` (the 2026 model's `inputNotes`). -/
def goldKindNotes (g : CanonGlobal) : List String :=
  (readInput g).txs.zipIdx.filterMap fun (t, i) => match t.kind with
    | .other s => TaxKernel.Global.vocabNote s!"investment gold transaction {i + 1} kind" "GoldTxKind (the gold transaction kinds the gold VAT rule names)" s false
    | _ => none

/-- Law 05/L-037 art. 62(2) and AI MF-05/2016 art. 3(1.7) investment gold qualification. -/
def isInvestmentGold (tx : GoldTx) : Bool :=
  if tx.form == .coin then
    let minPurity := if tx.strictLawText then 900000 else 900
    tx.purityThousandths >= minPurity &&
    tx.mintYear > 1800 &&
    tx.legalTender &&
    tx.goldContentValue > 0 &&
    100 * tx.value <= 180 * tx.goldContentValue &&
    !tx.numismatic
  else if tx.form.isBarOrWafer then
    let minPurity := if tx.strictLawText then 995000 else 995
    tx.purityThousandths >= minPurity &&
    tx.weightMg >= 1000 &&
    tx.marketAcceptedWeight
  else
    false

def isImportKind (kind : GoldTxKind) : Bool :=
  kind == .«import» || kind == .processedGoldImport

def isProcessedKind (kind : GoldTxKind) : Bool :=
  kind == .processedGoldSupply || kind == .processedGoldImport

def isInvestmentSupplyKind (kind : GoldTxKind) : Bool :=
  kind == .supply || kind == .«import» || kind == .certificate || kind == .account ||
  kind == .loan || kind == .swap || kind == .futures || kind == .forward

/-- Law 05/L-037 art. 62(3.3.1)–(3.3.2) and AI MF-05/2016 art. 9(1)–(3) valid supplier option to tax. -/
def validSupplierOptionToTax (tx : GoldTx) : Bool :=
  tx.optToTax && tx.buyerTaxable && tx.kind != .«import» &&
  (tx.supplierRole.isProducer ||
   (tx.supplierRole == .industrial && tx.form.isBarOrWafer))

/-- Law 05/L-037 art. 62(3.3.3) and AI MF-05/2016 art. 9(4) valid agent option to tax.
Under `strictLawText = true`, literal art. 62(3.3.3) cross-references `3.3.2` instead of `3.2`. -/
def validAgentOptionToTax (tx : GoldTx) : Bool :=
  tx.optToTax && tx.supplierOptedToTax && !tx.strictLawText

structure TxOutcome where
  grossBase : Int
  taxableBase : Int
  outputVat : Int
  exemptByArt62 : Bool
  belowThreshold : Bool
  optedToTax : Bool
  processedPartial : Bool
  failedStrictPurity : Bool
  blockedStrictAgentOption : Bool
  deriving Repr, Inhabited

def evalTx (withinDomesticScope : Bool) (tx : GoldTx) : TxOutcome :=
  let v := max 0 tx.value
  let imp := isImportKind tx.kind
  let inScope := imp || withinDomesticScope
  if !inScope then
    { grossBase := v, taxableBase := 0, outputVat := 0,
      exemptByArt62 := false, belowThreshold := true, optedToTax := false,
      processedPartial := false, failedStrictPurity := false, blockedStrictAgentOption := false }
  else if isProcessedKind tx.kind then
    let taxable :=
      if tx.goldValueSeparatedOnInvoice && tx.rawGoldValue > 0 then max 0 (v - tx.rawGoldValue)
      else v
    let vat := divR .down (taxable * standardRateBp) 10000
    { grossBase := v, taxableBase := taxable, outputVat := vat,
      exemptByArt62 := false, belowThreshold := false, optedToTax := false,
      processedPartial := tx.goldValueSeparatedOnInvoice && tx.rawGoldValue > 0,
      failedStrictPurity := false, blockedStrictAgentOption := false }
  else if tx.kind == .agentService then
    let qual := isInvestmentGold tx
    let qualSubstantive := isInvestmentGold { tx with strictLawText := false }
    if qual then
      if validAgentOptionToTax tx then
        let vat := divR .down (v * standardRateBp) 10000
        { grossBase := v, taxableBase := v, outputVat := vat,
          exemptByArt62 := false, belowThreshold := false, optedToTax := true,
          processedPartial := false, failedStrictPurity := false, blockedStrictAgentOption := false }
      else
        { grossBase := v, taxableBase := 0, outputVat := 0,
          exemptByArt62 := true, belowThreshold := false, optedToTax := false,
          processedPartial := false, failedStrictPurity := false,
          blockedStrictAgentOption := tx.strictLawText && tx.optToTax && tx.supplierOptedToTax }
    else
      let vat := divR .down (v * standardRateBp) 10000
      { grossBase := v, taxableBase := v, outputVat := vat,
        exemptByArt62 := false, belowThreshold := false, optedToTax := false,
        processedPartial := false, failedStrictPurity := tx.strictLawText && qualSubstantive,
        blockedStrictAgentOption := false }
  else
    -- Standard investment gold supply / import / certificate / account / loan / swap / futures / forward
    let qual := isInvestmentGold tx
    let qualSubstantive := isInvestmentGold { tx with strictLawText := false }
    if qual && isInvestmentSupplyKind tx.kind then
      if validSupplierOptionToTax tx then
        let vat := divR .down (v * standardRateBp) 10000
        { grossBase := v, taxableBase := v, outputVat := vat,
          exemptByArt62 := false, belowThreshold := false, optedToTax := true,
          processedPartial := false, failedStrictPurity := false, blockedStrictAgentOption := false }
      else
        { grossBase := v, taxableBase := 0, outputVat := 0,
          exemptByArt62 := true, belowThreshold := false, optedToTax := false,
          processedPartial := false, failedStrictPurity := false, blockedStrictAgentOption := false }
    else
      let vat := divR .down (v * standardRateBp) 10000
      { grossBase := v, taxableBase := v, outputVat := vat,
        exemptByArt62 := false, belowThreshold := false, optedToTax := false,
        processedPartial := false, failedStrictPurity := tx.strictLawText && qualSubstantive,
        blockedStrictAgentOption := false }

def hasProducerRole (inp : GoldInput) : Bool :=
  inp.supplierRole.isProducer || inp.txs.any (fun t => t.supplierRole.isProducer)

def evalCharge (g : CanonGlobal) : Option (Charge × GoldInput × List TxOutcome) :=
  let inp := readInput g
  if !inp.active then none
  else
    let withinDomesticScope :=
      inp.vatRegistered || (g.entity == .company && inp.effectiveTurnover > registrationThreshold)
    let outcomes := inp.txs.map (evalTx withinDomesticScope)
    let totalBase := isum (outcomes.map (·.grossBase))
    let totalTaxable := isum (outcomes.map (·.taxableBase))
    let totalOutput := isum (outcomes.map (·.outputVat))
    let anyStrict := inp.strictLawText || inp.txs.any (·.strictLawText)
    let prodDeductible :=
      if !withinDomesticScope || !hasProducerRole inp then 0
      else if anyStrict && totalTaxable == 0 then 0
      else inp.inputVatProductionLinked
    let deductibleInput :=
      if !withinDomesticScope then 0
      else inp.inputVatOptedGold + inp.inputVatNonInvestmentGold +
           inp.inputVatGoldTransformServices + prodDeductible
    let statute :=
      if outcomes.any (·.failedStrictPurity) then
        "Law 05/L-037 arts. 26(1), 62(2) (literal 995.000/900.000 purity text; standard 18% VAT)"
      else if outcomes.any (·.optedToTax) then
        "Law 05/L-037 arts. 26(1), 62(3.3); AI MF-05/2016 art. 9 (option to tax at 18%)"
      else if outcomes.any (·.processedPartial) then
        "Law 05/L-037 art. 26(1); AI MF-05/2016 arts. 4-6 (processed gold; raw 24k gold excluded)"
      else if outcomes.any (·.exemptByArt62) then
        "Law 05/L-037 art. 62(2)-(4); AI MF-05/2016 arts. 3, 7-8 (investment gold VAT exemption)"
      else if outcomes.all (·.belowThreshold) && !outcomes.isEmpty then
        "Law 05/L-037 art. 6 (below EUR 30,000 VAT registration threshold)"
      else
        "Law 05/L-037 arts. 26(1), 62; AI MF-05/2016 (standard 18% VAT on non-qualifying gold)"
    let eventLabel :=
      if inp.txs.length == 1 then
        match inp.txs.head? with
        | some tx => s!"investment gold {tx.kind}"
        | none => "investment gold"
      else if inp.txs.isEmpty then
        "investment gold input VAT"
      else
        "investment gold supplies"
    let c := charge .vat taxLabel totalBase (fun _ => totalTaxable) (fun _ => totalOutput)
      (credit := deductibleInput) (refundable := true)
      (event := eventLabel) (level := .central) (bearer := .consumer) (statute := statute)
    some (c, inp, outcomes)

set_option linter.unusedVariables false in
def family : Family :=
  { name := familyName,
    covers := [.vat],
    run := fun args g prev =>
      match evalCharge g with
      | some (c, _, _) => [c]
      | none => [] }

def notes (g : CanonGlobal) : List String :=
  match evalCharge g with
  | none => []
  | some (c, inp, outcomes) =>
    let anyStrict := inp.strictLawText || inp.txs.any (·.strictLawText)
    let purityNote :=
      if anyStrict then
        ["5111 XK art. 62: literal enacted Law 05/L-037 art. 62(2.1)/(2.2.1) purity text (995.000 / 900.000) applied; physical bullion/coins cannot satisfy >=995,000 thousandths (compare AI MF-05/2016 art. 3(1.7) 995/1000 and 900/1000)"]
      else
        ["5111 XK art. 62: substantive purity thresholds 995/1000 (bars/wafers) and 900/1000 (coins) per AI MF-05/2016 art. 3(1.7) applied; enacted Law 05/L-037 art. 62(2.1)/(2.2.1) prints 995.000 and 900.000 (set strictLawText=true for literal text)"]
    let crossRefNote :=
      if outcomes.any (·.blockedStrictAgentOption) then
        ["5111 XK art. 62(3.3.3): literal Law 05/L-037 cross-references para. 3.3.2 instead of 3.2, preventing intermediary agent option to tax (AI MF-05/2016 art. 9(4) omits the broken reference)"]
      else []
    let prodVatNote :=
      if anyStrict && inp.inputVatProductionLinked > 0 && hasProducerRole inp && c.relieved == 0 then
        ["5111 XK art. 62(4.2): literal Albanian text ('nëse furnizimi pasues ... është tatuar') denies producer/transformer input VAT on exempt output; English text and AI MF-05/2016 art. 8(2) allow deduction 'as if taxed'"]
      else []
    let oneGramNote :=
      if inp.txs.any (fun t => t.form.isBarOrWafer && t.weightMg == 1000) then
        ["5111 XK art. 62(2.1): 1 g bar/wafer qualifies under Albanian Law 05/L-037 art. 62(2.1) and Albanian AI MF-05/2016 art. 3(1.7.1) (excludes '< 1 g'); English AI text states '1 g or less'"]
      else []
    let creditNote :=
      if c.due < 0 then
        ["5111 XK art. 62(4): net VAT credit shown as negative due; carry-forward and refund claims by tax period are governed by Law 05/L-037 art. 40"]
      else []
    -- L057/L018 (reviewer D4 2026-12-12): a form or role outside the lists is reported (it qualifies for nothing)
    let unknownNote :=
      inp.txs.filterMap (fun t => match t.form with
        | .other s => some s!"5111 XK art. 62(2): gold form \"{s}\" is not bar, wafer or coin: not investment gold"
        | _ => none) ++
      ((inp.supplierRole :: inp.txs.map (·.supplierRole)).filterMap (fun r => match r with
        | .other s => some s!"5111 XK art. 62(3.3): supplier role \"{s}\" is not dealer, producer, transformer or industrial: no option to tax"
        | _ => none)).eraseDups
    purityNote ++ crossRefNote ++ prodVatNote ++ oneGramNote ++ creditNote ++ unknownNote

-- Unit tests (#guard)
private def mkGoldCompany (extra : List (String × Json)) : CanonGlobal :=
  let comp := Json.mkObj ([("id", Json.str "T"), ("revenue", Json.num 100000), ("profit", Json.num 50000)] ++ extra)
  let raw := Json.mkObj [("entity", Json.str "company"), ("year", Json.num 2026), ("company", comp)]
  { id := "T", year := 2026, entity := .company, household := { id := "T" },
    company := { profit := 50000 }, raw := raw }

-- 1. Inactive on plain company (no gold keys)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evalCharge (mkGoldCompany [])).isNone

-- 2. Standard 100,000 EUR investment gold bar (995/1000, 100g): exempt (0 EUR)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkGoldCompany [("investmentGold", Json.bool true)]) with
  | some (c, _, _) => c.base == 100000 && c.relieved == 0 && c.due == 0
  | none => false

-- 3. Same bar under strictLawText=true (literal 995.000): 18% VAT = 18,000 EUR
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkGoldCompany [("investmentGold", Json.bool true), ("strictLawText", Json.bool true)]) with
  | some (c, _, _) => c.base == 100000 && c.relieved == 100000 && c.due == 18000
  | none => false

-- 4. Sub-995 purity bar (994/1000): standard 18% VAT = 18,000 EUR
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkGoldCompany [("investmentGold", Json.bool true), ("purityThousandths", Json.num 994)]) with
  | some (c, _, _) => c.due == 18000
  | none => false

-- 5. Small wafer < 1g (weightMg = 999): excluded from investment gold -> 18% VAT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkGoldCompany [("investmentGold", Json.bool true), ("form", Json.str "wafer"), ("weightMg", Json.num 999)]) with
  | some (c, _, _) => c.due == 18000
  | none => false

-- 6. Qualifying gold coin (900/1000, 1980, legal tender, 80% premium): exempt (0 EUR)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkGoldCompany [
    ("investmentGold", Json.bool true), ("form", Json.str "coin"),
    ("purityThousandths", Json.num 900), ("mintYear", Json.num 1980),
    ("goldContentValue", Json.num 55556)]) with
  | some (c, _, _) => c.due == 0
  | none => false

-- 7. Coin with >80% premium (100000 > 1.8 * 50000 = 90000): standard 18% VAT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkGoldCompany [
    ("investmentGold", Json.bool true), ("form", Json.str "coin"),
    ("purityThousandths", Json.num 900), ("mintYear", Json.num 1980),
    ("goldContentValue", Json.num 50000)]) with
  | some (c, _, _) => c.due == 18000
  | none => false

-- 8. Producer option to tax (art. 62(3.3.1), B2B): 18% VAT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkGoldCompany [
    ("investmentGold", Json.bool true), ("supplierRole", Json.str "producer"),
    ("optToTax", Json.bool true), ("buyerTaxable", Json.bool true)]) with
  | some (c, _, _) => c.due == 18000
  | none => false

-- 9. Industrial supplier option to tax on coin (art. 62(3.3.2) applies ONLY to bars/wafers): stays exempt
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkGoldCompany [
    ("investmentGold", Json.bool true), ("form", Json.str "coin"),
    ("supplierRole", Json.str "industrial"), ("optToTax", Json.bool true),
    ("buyerTaxable", Json.bool true)]) with
  | some (c, _, _) => c.due == 0
  | none => false

-- 10. Input VAT deduction under art. 62(4.1.1) on exempt supply: net credit -3600
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkGoldCompany [
    ("investmentGold", Json.bool true), ("inputVatOptedGold", Json.num 3600)]) with
  | some (c, _, _) => c.gross == 0 && c.credit == 3600 && c.due == -3600
  | none => false

-- 11. Processed gold with separated raw gold value (AI MF-05/2016 arts. 4-6): 18% on non-gold component
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard match evalCharge (mkGoldCompany [
    ("goldTransactionKind", Json.str "processedGoldSupply"),
    ("investmentGoldValue", Json.num 50000), ("rawGoldValue", Json.num 40000),
    ("goldValueSeparatedOnInvoice", Json.bool true)]) with
  | some (c, _, _) => c.base == 50000 && c.relieved == 10000 && c.due == 1800
  | none => false

end XkGlobal.Y2026.Req40GoldVat
