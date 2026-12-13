import BrGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Brazil 2025: capital income and gains (1100): stacking on the 1.x model and the ganho de capital

* Additional interest, dividends and rent are routed into the 1.x household and charged as `stackedTax`.
  Listed-share trading requires a complete monthly net and sales total (Cover.stockMonthF); an individual
  disposal alone does not establish the Lei 11.033/2004 arts. 2-3 assessment.
* **Ganho de capital** (Lei 8.981/1995 compilada, planalto, fetched 2026-11-21, `br/law/l8981.htm`): **art. 21** "O ganho
  de capital percebido por pessoa física em decorrência da alienação de bens e direitos de qualquer natureza sujeita-se
  à incidência do imposto sobre a renda, com as seguintes alíquotas: I - 15% ... que não ultrapassar R$ 5.000.000,00;
  II - 17,5% ... entre R$ 5.000.000,00 e R$ 10.000.000,00; III - 20% ... entre R$ 10.000.000,00 e R$ 30.000.000,00; IV -
  22,5% ... que ultrapassar R$ 30.000.000,00" (Lei 13.259/2016). Charged per disposal on the gain (price less historical
  cost). The Lei 9.250 art. 23 sole-property exemption is applied only with explicit owner, title, sale-value and five-year facts. The Lei 11.196 art. 39 residential-reinvestment relief requires explicit sale, purchase and five-year facts; art. 40 reduction factors require a confirmed single acquisition-cost date and exact sale month; Lei 7.713 art. 18 year reductions precede art. 40 factors for a confirmed single dated cost layer; later improvements remain uncomputed (upper bound).
-/

namespace BrGlobal.Capital
open TaxKernel TaxKernel.Global AmerCommon BrGlobal

def capF : Family := stackFamily pitOf "1.x model income tax on household interest, dividends, rentalIncome, capitalGains (stackedTax)"

/-- Lei 8.981/1995 art. 21 (Lei 13.259/2016): 15 % to R$ 5,000,000; 17.5 % to R$ 10,000,000; 20 % to R$ 30,000,000;
22.5 % above. -/
def gcSched : Schedule := Schedule.ofList [(0, 1500), (5000000, 1750), (10000000, 2000), (30000000, 2250)]

-- provenance: property (well-formedness of the parameter record)
theorem gcSched_valid : TaxKernel.Schedule.wf gcSched = true := by decide
/-- Disposals outside the stock-exchange regime (listed shares are left to the stacking family or listed). -/
def isGc (d : Disposal) : Bool := d.kind != .listedShares && d.kind != .deposits && d.kind != .pensionFund
def gcTax (gain : Int) : Int := gcSched.tax {} (pos gain)

/-- Lei 9.250/1995 art. 23: "Fica isento ... na alienação do único imóvel que o titular possua,
cujo valor de alienação seja de até R$ 440.000,00 ... desde que não tenha sido realizada qualquer
outra alienação nos últimos cinco anos". The title assertion conservatively excludes coownership. -/
def realPropertyDisposal (d : Disposal) : Bool :=
  d.kind == .home || d.kind == .realEstate || d.kind == .land

def disposalInput (g : CanonGlobal) (i : Nat) : Lean.Json :=
  match g.raw.getObjVal? TaxKernel.K.«disposals».name with
  | .ok (.arr a) => a.toList.getD i Lean.Json.null
  | _ => Lean.Json.null

def asserted (j : Lean.Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool true) => true
  | _ => false

/-- ENG44 typed fact `documentationHeld` on `disposals[]` (default `true` when absent):
if explicitly `false`, required title/contract documentation for Lei 9.250/1995 art. 23
and Lei 11.196/2005 art. 39 relief is not held and ordinary Lei 8.981/1995 art. 21 tax applies. -/
def disposalDocumentationHeld (j : Lean.Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«documentationHeld».name with
  | .ok (.bool b) => b
  | _ => true

def solePropertyExempt (g : CanonGlobal) (d : Disposal) (i : Nat) : Bool :=
  let j := disposalInput g i
  realPropertyDisposal d && d.proceeds > 0 && d.proceeds <= 440000
    && (g.disposals.filter realPropertyDisposal).length == 1
    && g.household.capitalGains == 0
    && disposalDocumentationHeld j
    && asserted j "singleRegisteredPropertyOwned"
    && asserted j "noOtherAlienationPrior5Years"
    && asserted j "soleRegisteredTitle"

/-- Lei 11.196/2005 art. 39 and §§ 2-3: the taxable share of a residential-property gain is
the share of proceeds not invested in qualifying Brazilian residential property within 180 days.
Receita IRPF 2026 Q575: "A contagem do prazo de 180 dias inclui a data da celebração do contrato";
the input counts elapsed days with same-day purchase = 0, so qualifying values are 0 through 179.
It also says "A opção pela isenção ... é irretratável" and "Não integram o produto da venda ...
as despesas de corretagem pagas pelo alienante". The election is explicit, and any nonzero
incidental cost requires an explicit seller-brokerage split before proportional relief.
Only a single sale with a complete purchase series, resident individual, title and five-year facts
is assessed here; sale and acquisition residence must both be asserted. -/
def residentialReinvestmentTaxable (g : CanonGlobal) (d : Disposal) (i : Nat) : Option Int := Id.run do
  let j := disposalInput g i
  let days := TaxKernel.K.«daysToPurchase».int j (-1)
  let reinvested := TaxKernel.K.«reinvestmentAmount».int j 0
  let brokerage := TaxKernel.K.«sellerBrokerageAmount».int j (if d.costs == 0 then 0 else -1)
  let saleProduct := d.proceeds - brokerage
  if !(d.kind == .home || d.kind == .realEstate)
      || brokerage < 0 || brokerage > d.costs
      || saleProduct <= 0 || reinvested <= 0 || reinvested > saleProduct
      || days < 0 || days >= 180
      || (g.disposals.filter realPropertyDisposal).length != 1
      || g.household.capitalGains != 0
      || !(asserted j "sellerResidentBR")
      || !(asserted j "residentialSale")
      || !(asserted j "replacementResidentialInBR")
      || !(asserted j "noUseReinvestmentReliefPrior5Years")
      || !(asserted j "completePurchaseSeries")
      || !(asserted j "reinvestmentExemptionClaimed")
      || !(disposalDocumentationHeld j)
      || !(asserted j "soleRegisteredTitle") then
    return none
  return some ((pos d.gain * (saleProduct - reinvested)) / saleProduct)

/-- Lei 11.196/2005 art. 40 § 1º I-II, § 2º, as clarified in Receita IRPF 2026 Q656:
"FR1 = 1/1,0060m1" counts January 1996 or acquisition month, if later, through November 2005;
"FR2 = 1/1,0035m2" counts December 2005 or acquisition month, if later, through
the sale month. The month of acquisition and sale each count as a month or fraction. -/
def art40Months (acquiredYear acquiredMonth saleYear saleMonth : Nat) : Nat × Nat :=
  let acquired := acquiredYear * 12 + acquiredMonth
  let sold := saleYear * 12 + saleMonth
  let fr1Start := 1996 * 12 + 1
  let fr1End := 2005 * 12 + 11
  let fr2Start := 2005 * 12 + 12
  let m1 := if acquired <= fr1End then fr1End - max fr1Start acquired + 1 else 0
  let m2 := sold - max fr2Start acquired + 1
  (m1, m2)

/-- Lei 7.713/1988 art. 18: "Até 1969 100", "1970 95%", "1979 50%", "1988 5%";
"Não haverá redução ... a partir de 1º de janeiro de 1989". The remainder is taxable
before the Lei 11.196/2005 art. 40 factors (Receita IRPF 2026 Q656). -/
def art18TaxablePercent (acquiredYear : Nat) : Nat :=
  if acquiredYear <= 1969 then 0
  else if acquiredYear <= 1988 then 5 * (acquiredYear - 1969)
  else 100

/-- An individual, resident, sole-titled immovable-property gain with one confirmed acquisition-cost
date. Lei 7.713 art. 18 year reductions apply first to pre-1989 acquisitions; later
improvements require separate dated cost layers and are not inferred from an undated total cost. The 2025/2026 sale year and both months must be explicit. -/
def art40Reduced (g : CanonGlobal) (d : Disposal) (i : Nat) (gain : Int) : Option Int := Id.run do
  let j := disposalInput g i
  let acquiredMonth := TaxKernel.K.«acquiredMonth».nat j 0
  let saleYear := TaxKernel.K.«saleYear».nat j 0
  let saleMonth := TaxKernel.K.«saleMonth».nat j 0
  if !(realPropertyDisposal d)
      || !(g.year == 2025 || g.year == 2026)
      || d.acquiredYear == 0 || d.acquiredYear > g.year
      || acquiredMonth < 1 || acquiredMonth > 12
      || saleYear != g.year || saleMonth < 1 || saleMonth > 12
      || d.acquiredYear * 12 + acquiredMonth > saleYear * 12 + saleMonth
      || g.household.capitalGains != 0
      || !(asserted j "sellerResidentBR")
      || !(asserted j "soleRegisteredTitle")
      || !(asserted j "singleAcquisitionCostDate") then
    return none
  let (m1, m2) := art40Months d.acquiredYear acquiredMonth saleYear saleMonth
  let numerator : Nat := art18TaxablePercent d.acquiredYear * 1000 ^ m1 * 10000 ^ m2
  let denominator : Nat := 100 * 1006 ^ m1 * 10035 ^ m2
  return some ((pos gain * Int.ofNat numerator) / Int.ofNat denominator)

def gcF : Family :=
  { name := "1100 ganho de capital de pessoa física (Lei 8.981 art. 21)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      (g.disposals.zipIdx.filter fun (d, _) => isGc d).map fun (d, i) =>
        if solePropertyExempt g d i then
          charge .pit "Isenção de IR: alienação do único imóvel" d.gain id (fun _ => 0)
            (event := s!"disposal {i + 1}") (onDisposal := true)
            (statute := "Lei 9.250/1995 art. 23: único imóvel, alienação até R$ 440.000,00, nenhuma outra alienação em cinco anos")
        else
          match residentialReinvestmentTaxable g d i with
          | some taxable =>
              match art40Reduced g d i taxable with
              | some reduced =>
                  charge .pit "Imposto sobre a renda: ganho imobiliário com reinvestimento residencial" d.gain
                    (fun _ => reduced) gcTax (event := s!"disposal {i + 1}") (onDisposal := true)
                    (statute := if d.acquiredYear <= 1988 then "Lei 7.713/1988 art. 18: redução conforme ano de aquisição; Lei 11.196/2005 arts. 39 §§ 2-3, 5 e 40 § 1º I-II: parcela não aplicada e FR1/FR2" else "Lei 11.196/2005 arts. 39 §§ 2-3, 5 e 40 § 1º I-II: parcela não aplicada e fatores FR1/FR2")
              | none =>
                  charge .pit "Imposto sobre a renda: ganho imobiliário com reinvestimento residencial" d.gain
                    (fun _ => taxable) gcTax (event := s!"disposal {i + 1}") (onDisposal := true)
                    (statute := "Lei 11.196/2005 art. 39 e §§ 2-3, 5: produto aplicado em até 180 dias; ganho proporcional à parcela não aplicada")
          | none =>
              match art40Reduced g d i (pos d.gain) with
              | some reduced =>
                  charge .pit "Imposto sobre a renda: ganho imobiliário com fatores de redução" d.gain
                    (fun _ => reduced) gcTax (event := s!"disposal {i + 1}") (onDisposal := true)
                    (statute := if d.acquiredYear <= 1988 then "Lei 7.713/1988 art. 18: redução conforme ano de aquisição; Lei 11.196/2005 art. 40 § 1º I-II, § 2º: FR1/FR2; Lei 8.981/1995 art. 21" else "Lei 11.196/2005 art. 40 § 1º I-II, § 2º: FR1 1/1,0060^m1 e FR2 1/1,0035^m2; Lei 8.981/1995 art. 21")
              | none =>
                  charge .pit "Imposto sobre a renda: ganho de capital" d.gain (fun _ => pos d.gain) gcTax (event := s!"disposal {i + 1}") (onDisposal := true)
                    (statute := "Lei 8.981/1995 art. 21 I-IV (Lei 13.259/2016): 15 %, 17,5 %, 20 %, 22,5 %") }

def assertedFalse (j : Lean.Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool false) => true
  | _ => false

def hasStockMonths (g : CanonGlobal) : Bool :=
  match g.raw.getObjVal? TaxKernel.K.«stockTradingMonths».name with
  | .ok (.arr a) => !a.isEmpty
  | _ => false

/-- Lei 11.033/2004 arts. 2º I-II and 3º I (Senado compilation `l11033_senado_current.html`,
SHA-256 e7256d570e3e2ecbfa6d990781415101c66513012da12f8ea8de2a765cd179b1; in force 2025 and 2026):
- art. 2º I: "20% (vinte por cento), no caso de operação day trade";
- art. 2º II: "15% (quinze por cento), nas demais hipóteses";
- art. 3º I: "os ganhos líquidos auferidos por pessoa física em operações no mercado à vista de ações
  nas bolsas de valores ... cujo valor das alienações, realizadas em cada mês, seja igual ou inferior
  a R$ 20.000,00 (vinte mil reais), para o conjunto de ações".
Shared across 2025 and 2026 via `BrGlobal.Y2026.Model.familyYear`. -/
def listedShareCharge (gain : Int) (isDayTrade : Bool) (monthlySales : Int) (ev : String) (disp : Bool := false) : Charge :=
  if isDayTrade then
    charge .pit "Imposto sobre a renda: ganho líquido em day trade" gain (fun _ => pos gain)
      (fun x => divR .down (x * 2000) 10000) (event := ev) (onDisposal := disp)
      (statute := "Lei 11.033/2004 art. 2º I: 20 % sobre ganho líquido em operação day trade (sem isenção de R$ 20.000)")
  else if monthlySales <= 20000 then
    charge .pit "Isenção de IR: ações no mercado à vista (até R$ 20.000/mês)" gain id (fun _ => 0)
      (event := ev) (onDisposal := disp)
      (statute := "Lei 11.033/2004 art. 3º I: ganho líquido isento se alienações mensais de ações <= R$ 20.000")
  else
    charge .pit "Imposto sobre a renda: ganho líquido em ações (mercado à vista)" gain (fun _ => pos gain)
      (fun x => divR .down (x * 1500) 10000) (event := ev) (onDisposal := disp)
      (statute := "Lei 11.033/2004 art. 2º II: 15 % sobre ganhos líquidos em bolsa (alienações mensais > R$ 20.000)")

/-- Optional asset-class and monthly gross-sales metadata on `household.capitalGains` for Lei 11.033/2004
arts. 2º I-II and 3º I. Without explicit Brazilian exchange, trade-class and monthly-sales facts, generic
`household.capitalGains` stays on the general Lei 8.981/1995 art. 21 schedule. -/
def householdListedShareCharge (g : CanonGlobal) : Option Charge :=
  if g.entity == .company || g.household.capitalGains <= 0 then none else
  let h := g.household.raw
  let r := g.raw
  let kind := TaxKernel.K.«capitalGainsAssetKind».str h (TaxKernel.K.«capitalGainsAssetKind».str r "")
  let brMarket := TaxKernel.K.«capitalGainsMarket».str h (TaxKernel.K.«capitalGainsMarket».str r "") == "BRStockExchange"
    || asserted h "brStockExchange" || asserted r "brStockExchange"
  let isDayTrade := asserted h "capitalGainsDayTrade" || asserted r "capitalGainsDayTrade" || kind == "dayTradeShares"
  let isSpot := assertedFalse h "capitalGainsDayTrade" || assertedFalse r "capitalGainsDayTrade" || kind == "spotShares"
  let sales := TaxKernel.K.«capitalGainsMonthlySales».int h (TaxKernel.K.«capitalGainsMonthlySales».int r
    (TaxKernel.K.«monthlyShareSales».int h (TaxKernel.K.«monthlyShareSales».int r (-1))))
  if !(kind == "listedShares" || kind == "spotShares" || kind == "dayTradeShares") || !brMarket then none
  else if isDayTrade then some (listedShareCharge g.household.capitalGains true 0 "year")
  else if isSpot && sales > 0 && sales >= g.household.capitalGains then
    some (listedShareCharge g.household.capitalGains false sales "year")
  else none

/-- Qualified individual listed-share disposal under Lei 11.033/2004 arts. 2º I-II and 3º I: requires
explicit Brazilian exchange, trade-class (`dayTrade` or `class`) and complete monthly share sales
(`monthlyShareSales` or `noOtherMonthlyShareSales` on a single listed-share disposal). -/
def listedShareDisposalCharge (g : CanonGlobal) (d : Disposal) (i : Nat) : Option Charge :=
  if d.kind != .listedShares || d.gain <= 0 then none else
  let j := disposalInput g i
  let brMarket := TaxKernel.K.«market».str j "" == "BRStockExchange" || asserted j "brStockExchange"
  let isDayTrade := asserted j "dayTrade" || TaxKernel.K.«class».str j "" == "dayTradeShares"
  let isSpot := assertedFalse j "dayTrade" || TaxKernel.K.«class».str j "" == "spotShares"
  let listedCount := (g.disposals.filter fun x => x.kind == .listedShares).length
  let explicitSales := TaxKernel.K.«monthlyShareSales».int j (-1)
  let sales :=
    if explicitSales > 0 && explicitSales >= d.proceeds && explicitSales >= d.gain then explicitSales
    else if asserted j "noOtherMonthlyShareSales" && listedCount == 1 && d.proceeds > 0 && d.proceeds >= d.gain then d.proceeds
    else -1
  if !brMarket then none
  else if isDayTrade then some (listedShareCharge d.gain true 0 s!"disposal {i + 1}" (disp := true))
  else if isSpot && sales > 0 then some (listedShareCharge d.gain false sales s!"disposal {i + 1}" (disp := true))
  else none

/-- The household capital-gains aggregate retains its art. 21 calculation unless explicit Lei 11.033/2004
arts. 2-3 listed-share metadata is supplied. Qualified listed-share disposals with explicit exchange,
trade-class and monthly-sales facts are also assessed here when `stockTradingMonths` is absent; full
monthly schedules remain in Cover.stockMonthF. -/
def bolsaF : Family :=
  { name := "1100 ganho líquido em ações e ganho de capital agregado (Lei 11.033 art. 2; Lei 14.754 art. 2; Lei 8.981 art. 21)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      if g.household.capitalGains > 0 then
        match householdListedShareCharge g with
        | some ch => [ch]
        | none =>
          [charge .pit "Imposto sobre a renda: ganho de capital (total informado)" g.household.capitalGains (fun _ => pos g.household.capitalGains) gcTax
            (statute := "Lei 8.981/1995 art. 21 I-IV (Lei 13.259/2016): 15 %, 17,5 %, 20 %, 22,5 %")]
      else if !hasStockMonths g then
        g.disposals.zipIdx.filterMap fun (d, i) =>
          if d.kind == .listedShares then listedShareDisposalCharge g d i else none
      else [] }

/-- Lei 8.981/1995 art. 21 § 3: "Na hipótese de alienação em partes do mesmo bem ou direito, a partir da segunda operação,
desde que realizada até o final do ano-calendário seguinte ao da primeira operação, o ganho de capital deve ser somado aos
ganhos auferidos nas operações anteriores, para fins da apuração do imposto na forma do caput, deduzindo-se o montante do
imposto pago nas operações anteriores". Disposals carrying the same `brSameAsset` are parts of one asset; `brEarlierPartsGain`
(reais) gives the gains of parts of it sold earlier within that period. The parts taxed alone by `gcF` (no exemption,
reinvestment or reduction) get here the tax on the summed gains less the tax each part bears alone. -/
def plainGc (g : CanonGlobal) (d : Disposal) (i : Nat) : Bool :=
  isGc d && !solePropertyExempt g d i && (residentialReinvestmentTaxable g d i).isNone && (art40Reduced g d i (pos d.gain)).isNone

def sameAssetF : Family :=
  { name := "1100 ganho de capital: alienação em partes do mesmo bem (Lei 8.981 art. 21 § 3)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      let tagged := (g.disposals.zipIdx.filter fun (d, i) => plainGc g d i).filterMap fun (d, i) =>
        let j := disposalInput g i
        let k := TaxKernel.K.«brSameAsset».str j
        if k.isEmpty then none else some (k, d, TaxKernel.K.«brEarlierPartsGain».int j 0)
      let keys := (tagged.map (·.1)).eraseDups
      keys.filterMap fun k =>
        let parts := tagged.filter (·.1 == k)
        let earlier := pos ((parts.map (·.2.2)).foldl max 0)
        let gains := parts.map (fun p => pos p.2.1.gain)
        let extra := gcTax (earlier + isum gains) - gcTax earlier - isum (gains.map gcTax)
        if extra ≤ 0 then none else
        some (charge .pit "Imposto sobre a renda: ganhos somados das partes do mesmo bem" (isum gains) id (fun _ => extra)
          (event := s!"asset {k}") (statute := "Lei 8.981/1995 art. 21 § 3 (Lei 13.259/2016): partes do mesmo bem alienadas até o fim do ano seguinte; ganhos somados, deduzido o imposto das operações anteriores")) }

def families : List Family := [capF, gcF, bolsaF, sameAssetF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String := stackUnsupported g
  ++ when (g.entity != .company && g.household.capitalGains > 0 && (householdListedShareCharge g).isNone)
    "household.capitalGains: aggregate net gain lacks asset class, trade class and aggregate monthly gross sale proceeds; taxed under Lei 8.981/1995 art. 21 (for Lei 11.033/2004 art. 3 I spot-share exemption <= R$ 20,000/month supply stockTradingMonths, qualified listedShares disposal, or household capitalGainsAssetKind/capitalGainsMonthlySales metadata)"
  ++ when (g.entity != .company && g.disposals.any isGc) "ganho de capital: art. 23 and art. 39 relief require complete eligibility facts; Lei 7.713 art. 18 and Lei 11.196 art. 40 reductions require acquisition and sale dates and one dated cost layer; later improvements remain uncomputed: upper bound"
  ++ when (g.entity != .company && (g.disposals.zipIdx.any fun (d, i) => d.kind == .listedShares && (g.household.capitalGains > 0 || hasStockMonths g || (listedShareDisposalCharge g d i).isNone))) "listed-share disposal records: monthly net gain, trade class and complete monthly sales are not established by a single disposal; use qualified stockTradingMonths or explicit disposal market/dayTrade/monthlyShareSales facts for Lei 11.033 arts. 2-3"
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

example (args : List String) (c : HouseholdLine) : capF.run args (CanonGlobal.ofCanon c) [] = [] := stackFamily_legacy _ _ args c []
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (capF.run [] { id := "g", household := { id := "g" } } []).length == 0
#guard gcTax 1000000 == 150000
#guard art40Months 2020 1 2025 12 == (0, 72)
#guard art40Months 2005 11 2025 12 == (1, 241)
#guard art40Months 1996 1 2025 12 == (119, 241)
#guard art40Months 1995 12 2025 12 == (119, 241)
#guard art40Months 1989 1 2025 12 == (119, 241)
#guard art18TaxablePercent 1969 == 0
#guard art18TaxablePercent 1970 == 5
#guard art18TaxablePercent 1979 == 50
#guard art18TaxablePercent 1988 == 95
#guard art18TaxablePercent 1989 == 100
#guard gcTax 6000000 == 925000
#guard gcTax 40000000 == 7875000
#guard isGc { kind := .listedShares, proceeds := 10, cost := 5 } == false

-- Unqualified listed-share disposal remains uncomputed
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (bolsaF.run [] { (default : CanonGlobal) with disposals := [{ (default : Disposal) with kind := .listedShares, proceeds := 1000000, cost := 100000 }] } []).map (·.due) == []
-- Lei 11.033/2004 arts. 2º I-II & 3º I boundary checks (R$ 5,000 & R$ 20,000 exempt; R$ 20,001 -> 15 %; day trade -> 20 %)
#guard (listedShareCharge 700 false 5000 "year").due == 0
#guard (listedShareCharge 700 false 20000 "year").due == 0
#guard (listedShareCharge 700 false 20001 "year").due == 105
#guard (listedShareCharge 700 true 5000 "year").due == 140
-- Qualified household.capitalGains with Lei 11.033/2004 metadata vs generic aggregate
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (bolsaF.run [] { (default : CanonGlobal) with household := { (default : HouseholdLine) with capitalGains := 700, raw := Lean.Json.mkObj [("capitalGainsAssetKind", "spotShares"), ("capitalGainsMarket", "BRStockExchange"), ("capitalGainsMonthlySales", Lean.toJson (5000 : Int))] } } []).map (·.due) == [0]
#guard (bolsaF.run [] { (default : CanonGlobal) with household := { (default : HouseholdLine) with capitalGains := 700, raw := Lean.Json.mkObj [("capitalGainsAssetKind", "spotShares"), ("capitalGainsMarket", "BRStockExchange"), ("capitalGainsMonthlySales", Lean.toJson (25000 : Int))] } } []).map (·.due) == [105]
#guard (bolsaF.run [] { (default : CanonGlobal) with household := { (default : HouseholdLine) with capitalGains := 700, raw := Lean.Json.mkObj [("capitalGainsAssetKind", "dayTradeShares"), ("capitalGainsMarket", "BRStockExchange")] } } []).map (·.due) == [140]
#guard (bolsaF.run [] { (default : CanonGlobal) with household := { (default : HouseholdLine) with capitalGains := 700 } } []).map (·.due) == [105]

end BrGlobal.Capital

-- B3 band statute tests: begin (expected values: marginal-band arithmetic on the band starts and rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/l8981.txt: "la dos ganhos que exceder R$ 5.000.000,00 (cinco milhões de reais) e não ultrapassar R$ 20.000.000,00 (vinte milhões de reais); e (Incluído pela Medida Provisória nº 692, de 2015) (Produção de efeitos) III - 20% (vinte por cento) sobre a parcela dos ganhos que exceder R$ 10.000.000,00 (dez milhões de reais) e não ultrapassar R$ 30.000.000,00 (trinta milhões de reais); e (Redação dada pel", quoted; bands as printed: from 0: 15 %; from 5,000,000: 17.5 %; from 10,000,000: 20 %; from 30,000,000: 22.5 %): exact ticks (rate x amount) at each band start - 1, the start, + 1 and 10 % above the top start
#guard BrGlobal.Capital.gcSched.ticks 4999999 == 7499998500
#guard BrGlobal.Capital.gcSched.ticks 5000000 == 7500000000
#guard BrGlobal.Capital.gcSched.ticks 5000001 == 7500001750
#guard BrGlobal.Capital.gcSched.ticks 9999999 == 16249998250
#guard BrGlobal.Capital.gcSched.ticks 10000000 == 16250000000
#guard BrGlobal.Capital.gcSched.ticks 10000001 == 16250002000
#guard BrGlobal.Capital.gcSched.ticks 29999999 == 56249998000
#guard BrGlobal.Capital.gcSched.ticks 30000000 == 56250000000
#guard BrGlobal.Capital.gcSched.ticks 30000001 == 56250002250
#guard BrGlobal.Capital.gcSched.ticks 33000000 == 63000000000
-- B3 band statute tests: end
