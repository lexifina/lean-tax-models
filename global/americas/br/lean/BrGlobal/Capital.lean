import BrGlobal.Pit

/-!
# Brazil 2025: capital income and gains (1100): stacking on the 1.x model and the ganho de capital

* Additional interest, dividends and rent are routed into the 1.x household and charged as `stackedTax`.
  Listed-share trading requires a complete monthly net and sales total (Cover.stockMonthF); an individual
  disposal alone does not establish the Lei 11.033/2004 arts. 2-3 assessment.
* **Ganho de capital** (Lei 8.981/1995 compilada, planalto, fetched 2026-11-21): **art. 21** "O ganho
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
/-- Disposals outside the stock-exchange regime (listed shares are left to the stacking family or listed). -/
def isGc (d : Disposal) : Bool := d.kind != .listedShares && d.kind != .deposits && d.kind != .pensionFund
def gcTax (gain : Int) : Int := gcSched.tax {} (pos gain)

/-- Lei 9.250/1995 art. 23: "Fica isento ... na alienação do único imóvel que o titular possua,
cujo valor de alienação seja de até R$ 440.000,00 ... desde que não tenha sido realizada qualquer
outra alienação nos últimos cinco anos". The title assertion conservatively excludes coownership. -/
def realPropertyDisposal (d : Disposal) : Bool :=
  d.kind == .home || d.kind == .realEstate || d.kind == .land

def disposalInput (g : CanonGlobal) (i : Nat) : Lean.Json :=
  match g.raw.getObjVal? "disposals" with
  | .ok (.arr a) => a.toList.getD i Lean.Json.null
  | _ => Lean.Json.null

def asserted (j : Lean.Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool true) => true
  | _ => false

def solePropertyExempt (g : CanonGlobal) (d : Disposal) (i : Nat) : Bool :=
  let j := disposalInput g i
  realPropertyDisposal d && d.proceeds > 0 && d.proceeds <= 440000
    && (g.disposals.filter realPropertyDisposal).length == 1
    && g.household.capitalGains == 0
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
  let days := intField j "daysToPurchase" (-1)
  let reinvested := intField j "reinvestmentAmount" 0
  let brokerage := intField j "sellerBrokerageAmount" (if d.costs == 0 then 0 else -1)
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
  let acquiredMonth := natField j "acquiredMonth" 0
  let saleYear := natField j "saleYear" 0
  let saleMonth := natField j "saleMonth" 0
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
            (event := s!"disposal {i + 1}")
            (statute := "Lei 9.250/1995 art. 23: único imóvel, alienação até R$ 440.000,00, nenhuma outra alienação em cinco anos")
        else
          match residentialReinvestmentTaxable g d i with
          | some taxable =>
              match art40Reduced g d i taxable with
              | some reduced =>
                  charge .pit "Imposto sobre a renda: ganho imobiliário com reinvestimento residencial" d.gain
                    (fun _ => reduced) gcTax (event := s!"disposal {i + 1}")
                    (statute := if d.acquiredYear <= 1988 then "Lei 7.713/1988 art. 18: redução conforme ano de aquisição; Lei 11.196/2005 arts. 39 §§ 2-3, 5 e 40 § 1º I-II: parcela não aplicada e FR1/FR2" else "Lei 11.196/2005 arts. 39 §§ 2-3, 5 e 40 § 1º I-II: parcela não aplicada e fatores FR1/FR2")
              | none =>
                  charge .pit "Imposto sobre a renda: ganho imobiliário com reinvestimento residencial" d.gain
                    (fun _ => taxable) gcTax (event := s!"disposal {i + 1}")
                    (statute := "Lei 11.196/2005 art. 39 e §§ 2-3, 5: produto aplicado em até 180 dias; ganho proporcional à parcela não aplicada")
          | none =>
              match art40Reduced g d i (pos d.gain) with
              | some reduced =>
                  charge .pit "Imposto sobre a renda: ganho imobiliário com fatores de redução" d.gain
                    (fun _ => reduced) gcTax (event := s!"disposal {i + 1}")
                    (statute := if d.acquiredYear <= 1988 then "Lei 7.713/1988 art. 18: redução conforme ano de aquisição; Lei 11.196/2005 art. 40 § 1º I-II, § 2º: FR1/FR2; Lei 8.981/1995 art. 21" else "Lei 11.196/2005 art. 40 § 1º I-II, § 2º: FR1 1/1,0060^m1 e FR2 1/1,0035^m2; Lei 8.981/1995 art. 21")
              | none =>
                  charge .pit "Imposto sobre a renda: ganho de capital" d.gain (fun _ => pos d.gain) gcTax (event := s!"disposal {i + 1}")
                    (statute := "Lei 8.981/1995 art. 21 I-IV (Lei 13.259/2016): 15 %, 17,5 %, 20 %, 22,5 %") }

/-- The household capital-gains aggregate retains its art. 21 calculation. An individual listed-share
disposal has no complete monthly net, day-trade classification or monthly sales total; the Lei 11.033/2004
arts. 2-3 assessment is available only from the explicit month record in Cover.stockMonthF. -/
def bolsaF : Family :=
  { name := "1100 ganho líquido em ações e ganho de capital agregado (Lei 11.033 art. 2; Lei 14.754 art. 2; Lei 8.981 art. 21)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      if g.household.capitalGains > 0 then
        [charge .pit "Imposto sobre a renda: ganho de capital (total informado)" g.household.capitalGains (fun _ => pos g.household.capitalGains) gcTax
          (statute := "Lei 8.981/1995 art. 21 I-IV (Lei 13.259/2016): 15 %, 17,5 %, 20 %, 22,5 %")] else [] }

def families : List Family := [capF, gcF, bolsaF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String := stackUnsupported g
  ++ when (g.entity != .company && g.disposals.any isGc) "ganho de capital: art. 23 and art. 39 relief require complete eligibility facts; Lei 7.713 art. 18 and Lei 11.196 art. 40 reductions require acquisition and sale dates and one dated cost layer; later improvements remain uncomputed: upper bound"
  ++ when (g.entity != .company && g.disposals.any fun d => d.kind == .listedShares) "listed-share disposal records: monthly net gain, trade class and complete monthly sales are not established by a single disposal; use qualified stockTradingMonths for Lei 11.033 arts. 2-3"

example (args : List String) (c : Canon) : capF.run args (CanonGlobal.ofCanon c) [] = [] := stackFamily_legacy _ _ args c []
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

#guard (bolsaF.run [] { (default : CanonGlobal) with disposals := [{ (default : Disposal) with kind := .listedShares, proceeds := 1000000, cost := 100000 }] } []).map (·.due) == []

end BrGlobal.Capital
