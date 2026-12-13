import EtGlobal.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Ethiopia 2026 (EFY 2019): Proclamation No. 1395/2025 renumbering citations, gross-sales regime,
  Minimum Alternative Tax (Art. 23), domestic transaction withholding (Art. 97),
  employee self-withholding (Art. 98), and offshore indirect transfers (Art. 62)

Tax year in force: 2026 (EFY 2019, 8 July 2026 – 7 July 2027).

## Official held sources
1. Federal Income Tax (Amendment) Proclamation No. 1395/2025 (Federal Negarit Gazette, 31st Year No. 64,
   1 September 2025; effective 8 July 2025 for annual income taxes / EFY 2018+, and 7 August 2025 for
   Schedule D and transaction withholding under art. 4(2)-(3)).
   - Held file: `global/R4/et/law/et_proc1395_2025.pdf`
   - SHA-256: `aab1118b602dc387fa5aecdf53d9f48bc4d4d604c11050fb031383504dc214f5`
   - Archived MoR URL:
     `https://www.mor.gov.et/DomesticProclamations/1786970364007-582645424-pdf-%C3%A1%C2%8A%C2%A0%C3%A1%C2%8B%C2%8B%C3%A1%C2%8C%C2%85-%C3%A1%C2%89%C2%81%C3%A1%C2%8C%C2%A5%C3%A1%C2%88%C2%AD-1395-2017.pdf`
2. Federal Income Tax Proclamation No. 979/2016 (Federal Negarit Gazette, 22nd Year No. 104, 18 August 2016).
   - Held file: `world/B10-anglophone-africa/et/law/mor_proc_979.pdf`
   - SHA-256: `29e01d8decc53e3938c71070835c1a94b8abf53ebfff0995ffa839525b90e981`
3. Tax Administration (Amendment) Proclamation No. 1434/2026 (30 July 2026; amends tax administration only,
   leaving Proc. 1395/2025 substantive income-tax rates and renumbering unchanged for 2026 / EFY 2019).
   - Held file: `global/R4/et/law/et_proc1434_2026.pdf`
   - SHA-256: `64ccf96be3c6ce612017decf4657a073f0d74bf175f7046c0139425bf19dfad9`

## Renumbering clause and five un-renumbered article citations (Proc. 1395/2025 art. 2(40))
Proc. 1395/2025 art. 2(40) (p. 19178):
> "Articles 22 to 102 of the Proclamation are renumbered as Article 22 to 108 consecutively."

Five enacted provisions still cite pre-renumbering article numbers:
1. Art. 2(28) (Proc. 1395/2025 art. 2(1), p. 19137) cites Art. 49 instead of renumbered Art. 50:
   > "'Gross Sales Income' means annual gross sales income of small businesses within One year under Article 49 on which tax shall be assessed."
2. Art. 12(5)-(6) (Proc. 1395/2025 art. 2(7), p. 19143) cites Art. 93 instead of renumbered Art. 98:
   > "Subject to the provisions of Article 93 the tax authority in cooperation with the Ministry of Foreign Affairs ... records the list and addresses of non-diplomatic staff of organizations mentioned under Sub-articles (1) of Article 93."
3. Art. 23(4) (Proc. 1395/2025 art. 2(11), p. 19150) cites Art. 49 instead of renumbered Art. 50:
   > "This Article shall not apply to a taxpayer under the total gross revenue tax regime set out in Article 49 of this Proclamation."
4. Art. 62(7) (Proc. 1395/2025 art. 2(24), p. 19166) cites Art. 83 instead of renumbered Art. 87:
   > "notify the Tax Authority of the disposal by filing a declaration under Article 83."
5. Art. 87(3) (Proc. 1395/2025 art. 2(33), p. 19174) cites Art. 96 instead of renumbered Art. 101:
   > "the withholding tax receipt provided by the employer to the employee under Article 96 of this Proclamation for a year shall be treated ... as an assessment"

## Conditions table
| Provision | Condition | Status |
|---|---|---|
| Art. 3(1), 50(1)-(3) | Non-body Category B taxpayer with annual gross sales < ETB 2,000,000 | modelled |
| Art. 50(4)(a)-(c) | Excluded if professional services, VAT-registered, or elects net-income books | input flags (`etProfessionalServices`, `etVatRegistered`, `etElectScheduleC`) |
| Art. 23(1)-(3), (8)(a) | MAT 2.5% of turnover (`company.revenue` fallback when `company.turnover == 0`) less BIT | modelled |
| Art. 23(2)(b)-(d) | Bank net banking income, insurer gross premium, price-regulated commission MAT bases | input flags (`etNetBankingIncome`, `etGrossPremiumIncome`, `etRegulatedCommission`) |
| Art. 23(4) | Exemption of Art. 50 gross-sales taxpayers from MAT (`harmonized` vs `literal` art. 49 reading) | input flag (`etRenumberingReading`) |
| Art. 23(6) | Exemption during liquidation or debt restructuring | input flags (`etUnderLiquidation`, `etDebtRestructuring`) |
| Art. 23(7) | Tax-holiday interaction (MAT after holiday; credit capped at post-holiday BIT) | input flags (`etTaxHoliday`, `etPostHolidayCit`) |
| Art. 23(5) | 5-year carry-forward credit of MAT excess against future BIT | not modelled (single-year run) |
| Art. 97(1), (4) | Domestic WHT 3% (or 30% without TIN & license) on goods > ETB 20,000 / services > ETB 10,000; micro-enterprises exempt | modelled + input flags |
| Art. 98(1)-(2), 12(5)-(6), 87(3) | Schedule A self-withholding by non-diplomatic staff of exempt embassies/IOs | modelled (`etSelfWithholdingWages`) |
| Art. 62(1)-(3), (7) | Offshore indirect transfer > 20% Ethiopian value (proportional 20-50%, full > 50%) at 15% | modelled |

## New input keys (read from `company`, `household`, `proc1395`, or root JSON)
- `etRenumberingReading` : String (`"harmonized"` default | `"literal"`)
- `etGrossSales` : Int (ETB annual gross sales for Art. 50 / Art. 23 evaluation)
- `etNonBodyBusiness` : Bool (default `false` when `entity == "company"`, `true` otherwise)
- `etProfessionalServices` : Bool (default `false`)
- `etVatRegistered` : Bool (default `false`)
- `etElectScheduleC` : Bool (default `false`)
- `etNetBankingIncome` : Int (ETB, Art. 23(2)(b))
- `etGrossPremiumIncome` : Int (ETB, Art. 23(2)(c))
- `etRegulatedCommission` : Int (ETB, Art. 23(2)(d))
- `etUnderLiquidation` : Bool (default `false`, Art. 23(6))
- `etDebtRestructuring` : Bool (default `false`, Art. 23(6))
- `etTaxHoliday` : Bool (default `false`, Art. 23(7))
- `etPostHolidayCit` : Int (ETB, Art. 23(7))
- `etDomesticGoodsPayment` : Int (ETB, Art. 97(1))
- `etDomesticServicesPayment` : Int (ETB, Art. 97(1))
- `etMicroEnterpriseAgent` : Bool (default `false`, Art. 97(1))
- `etSupplierHasTinAndLicense` : Bool (default `true`, Art. 97(4))
- `etSelfWithholdingWages` : Int (ETB annual wages, Art. 98(1))
- `etSelfWithholdingEmployerExempt` : Bool (default `true`, Art. 98(1))
- `etIndirectTransferGain` : Int (ETB gain, Art. 62(1)-(3))
- `etIndirectTransferEthValue` : Int (ETB Ethiopian immovable/resource asset value, Art. 62(1)-(2))
- `etIndirectTransferTotalValue` : Int (ETB total entity asset value, Art. 62(1)-(2))
-/

namespace EtGlobal.Y2026.Req97Proc1395
open TaxKernel TaxKernel.Global

private def hasKey (j : Lean.Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok _ => true | _ => false

private def lookupScopes (g : CanonGlobal) : List Lean.Json :=
  [g.raw.getObjValD TaxKernel.K.«company».name, g.raw.getObjValD TaxKernel.K.«household».name, g.raw.getObjValD TaxKernel.K.«proc1395».name, g.raw]

private def getInt (g : CanonGlobal) (k : String) (dflt : Int := 0) : Int :=
  match (lookupScopes g).find? (fun j => hasKey j k) with
  | some j => intField j k dflt
  | none => dflt

private def getBool (g : CanonGlobal) (k : String) (dflt : Bool := false) : Bool :=
  match (lookupScopes g).find? (fun j => hasKey j k) with
  | some j => boolField j k dflt
  | none => dflt

private def getStr (g : CanonGlobal) (k : String) (dflt : String := "") : String :=
  match (lookupScopes g).find? (fun j => hasKey j k) with
  | some j => strField j k dflt
  | none => dflt

private def adultCatBGross (g : CanonGlobal) : Int :=
  let hh := g.raw.getObjValD TaxKernel.K.«household».name
  let fromHh := pos (TaxKernel.K.«etCategoryBGrossSales».int hh)
  if fromHh > 0 then fromHh else
  let adults := (TaxKernel.K.«adults».arr hh).toList
  match adults.find? (fun j => TaxKernel.K.«etCategoryBGrossSales».int j > 0) with
  | some j => pos (TaxKernel.K.«etCategoryBGrossSales».int j)
  | none => 0

/-- Proc. 1395/2025 art. 2(15), renumbered art. 50(3) (effective 8 July 2025, in force 2026 / EFY 2019):
    gross annual sales brackets (0–100,000: 2%; 100,001–500,000: 3%; 500,001–1,000,000: 5%;
    1,000,001–1,500,000: 7%; 1,500,001–under 2,000,000: 9%). Whole-band flat rate on total gross sales. -/
def grossSalesRateBp (gross : Int) : Int :=
  if gross <= 0 || gross >= 2000000 then 0
  else if gross <= 100000 then 200
  else if gross <= 500000 then 300
  else if gross <= 1000000 then 500
  else if gross <= 1500000 then 700
  else 900

/-- Category B annual gross-sales tax under Proc. 1395/2025 art. 50(3). -/
def grossSalesTax (gross : Int) : Int :=
  divR .down (grossSalesRateBp gross * pos gross) BP

/-- Minimum Alternative Tax (2.5%) under Proc. 1395/2025 art. 2(11), new art. 23(1)-(2). -/
def matGross (base : Int) : Int :=
  divR .down (250 * pos base) BP

/-- Domestic transaction withholding under Proc. 1395/2025 art. 2(36)-(37), renumbered art. 97(1), (4):
    3% (300 bp) with valid TIN and trade license; 30% (3000 bp) otherwise. -/
def domesticWhtRateBp (hasTinAndLicense : Bool) : Int :=
  if hasTinAndLicense then 300 else 3000

/-- Offshore indirect transfer taxable gain under Proc. 1395/2025 art. 2(24), new art. 62(1)-(2):
    > 50% Ethiopian asset value -> full gain; > 20% to 50% -> proportional; <= 20% -> 0. -/
def indirectTransferTaxableGain (gain ethVal totalVal : Int) : Int :=
  if gain <= 0 || ethVal <= 0 || totalVal <= 0 then 0
  else if 5 * ethVal <= totalVal then 0
  else if 2 * ethVal > totalVal then gain
  else divR .down (gain * ethVal) totalVal

/-- Offshore indirect transfer tax at 15% under Proc. 1395/2025 new art. 62(3) -> art. 61(2). -/
def indirectTransferTax (gain ethVal totalVal : Int) : Int :=
  divR .down (1500 * indirectTransferTaxableGain gain ethVal totalVal) BP

private def isLiteralReading (g : CanonGlobal) : Bool :=
  getStr g "etRenumberingReading" "harmonized" == "literal"

/-- Sub-rule 1: Category B gross-sales regime (Art. 50) & Art. 23(4) MAT cross-reference interaction. -/
def catBAndMatInteractionCharges (g : CanonGlobal) : List Charge :=
  let literal := isLiteralReading g
  let isNonBody := getBool g "etNonBodyBusiness" (g.entity != .company)
  let grossInput := pos (getInt g "etGrossSales")
  let basicCatBGross := adultCatBGross g
  let prof := getBool g "etProfessionalServices" false
  let vatReg := getBool g "etVatRegistered" false
  let electNet := getBool g "etElectScheduleC" false
  let liq := getBool g "etUnderLiquidation" false
  let restruct := getBool g "etDebtRestructuring" false
  let eligibleArt50 (x : Int) : Bool :=
    isNonBody && x > 0 && x < 2000000 && !prof && !vatReg && !electNet
  -- Direct Art. 50 gross-sales tax when supplied via `etGrossSales` (avoiding double-charge with `etCategoryBGrossSales`)
  let art50Charge : List Charge :=
    if grossInput > 0 && eligibleArt50 grossInput then
      let ev := if literal
        then "year (literal: art. 2(28) cites art. 49 not renumbered art. 50)"
        else "year (harmonized: art. 2(28) art. 49 -> renumbered art. 50)"
      [charge .pit "Category B annual gross sales tax (Proc. 1395/2025 art. 50; art. 2(28) cross-ref)"
        grossInput id grossSalesTax (event := ev)
        (statute := "Proc. 1395/2025 art. 2(1) (art. 2(28)), art. 2(15) (renumbered art. 50(1)-(4)), art. 2(40); in force 2026 (EFY 2019)")]
    else []
  -- Art. 23(4) MAT interaction on Art. 50 taxpayers:
  -- Harmonized: art. 23(4) ("Article 49" -> renumbered art. 50) exempts Category B gross-sales taxpayers from MAT.
  -- Literal: un-renumbered "Article 49" citation fails to match renumbered art. 50, and art. 23(3) credits only art. 18 BIT.
  let effectiveCatBGross := if grossInput > 0 then grossInput else basicCatBGross
  let literalMatCharge : List Charge :=
    if literal && !liq && !restruct && eligibleArt50 effectiveCatBGross then
      [charge .pit "Minimum Alternative Tax — literal art. 23(4) reading (un-renumbered art. 49 citation)"
        effectiveCatBGross id matGross
        (event := "year (literal: art. 23(4) cites art. 49 not renumbered art. 50; art. 23(3) credits only art. 18 BIT)")
        (statute := "Proc. 1395/2025 art. 2(11) (new art. 23(1)-(4)), art. 2(40); in force 2026 (EFY 2019)")]
    else []
  -- Non-body excluded from Art. 50 (gross >= 2,000,000 or Art. 50(4) exclusion) supplied via `etGrossSales`:
  -- subject to Art. 23 MAT (2.5% of gross sales) less Schedule C PIT on household selfEmployment,
  -- unless already evaluated via `etMinimumTaxTurnover` in `EtTax.Basic`.
  let hhMinTurn := pos (TaxKernel.K.«etMinimumTaxTurnover».int (g.raw.getObjValD TaxKernel.K.«household».name))
  let excludedNonBodyMat : List Charge :=
    if isNonBody && g.entity != .company && grossInput > 0 && !eligibleArt50 grossInput &&
       !liq && !restruct && hhMinTurn == 0 then
      let schedCBit := sumInts (g.household.adults.map fun a => EtTax.taxAnnual (pos a.selfEmployment))
      [charge .pit "Minimum Alternative Tax — non-body Category A / excluded business (Proc. 1395/2025 art. 23)"
        grossInput id matGross (credit := schedCBit)
        (event := "year (art. 23(1)-(3) MAT on non-body excluded from art. 50)")
        (statute := "Proc. 1395/2025 art. 2(11) (new art. 23(1)-(3)), art. 2(15) (art. 50(4)); in force 2026 (EFY 2019)")]
    else []
  art50Charge ++ literalMatCharge ++ excludedNonBodyMat

/-- Resolve corporate MAT base and statutory basis label (Art. 23(2)(a)-(d), (8)(a)). -/
def companyMatBase (g : CanonGlobal) : Int × String :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let bankBase := pos (getInt g "etNetBankingIncome")
  let insurerBase := pos (getInt g "etGrossPremiumIncome")
  let commBase := pos (getInt g "etRegulatedCommission")
  let revFallback := if g.company.turnover == 0 then pos (TaxKernel.K.«revenue».int co) else 0
  if bankBase > 0 then (bankBase, "bank net banking income (art. 23(2)(b))")
  else if insurerBase > 0 then (insurerBase, "insurer gross premium income (art. 23(2)(c))")
  else if commBase > 0 then (commBase, "price-regulated commission (art. 23(2)(d))")
  else if revFallback > 0 then (revFallback, "company turnover/revenue (art. 23(2)(a), (8)(a))")
  else (0, "")

/-- Sub-rule 2: Corporate Minimum Alternative Tax (Art. 23(2)(a)-(d), (3), (6)-(7)).
    Handles `company.revenue` when `company.turnover == 0` (so `EtGlobal.corporate` has not yet assessed MAT),
    plus specialized bank, insurer, and price-regulated commission MAT bases. -/
def companyMatCharges (g : CanonGlobal) : List Charge :=
  let isNonBody := getBool g "etNonBodyBusiness" (g.entity != .company)
  if g.entity != .company || isNonBody then []
  else if getBool g "etUnderLiquidation" false || getBool g "etDebtRestructuring" false then []
  else
    let pair := companyMatBase g
    if pair.1 <= 0 then []
    else
      let citBilled := R4.corpTax EtGlobal.citR EtGlobal.minT
        { g.company with profit := g.company.profit + EtGlobal.etInterestAddBack g } 1
      let holiday := getBool g "etTaxHoliday" false
      let postHolidayCit := pos (getInt g "etPostHolidayCit")
      let creditAmt := if holiday then min citBilled postHolidayCit else citBilled
      [charge .cit "Minimum Alternative Tax (Proc. 1395/2025 art. 23)"
        pair.1 id matGross (credit := creditAmt)
        (event := s!"year ({pair.2})")
        (statute := "Proc. 1395/2025 art. 2(11) (new art. 23(1)-(3), (6)-(8)); 2.5% MAT reduced by business income tax; in force 2026 (EFY 2019)")]

/-- Sub-rule 3: Domestic transaction withholding tax (Proc. 1395/2025 art. 2(36)-(37), renumbered art. 97(1), (4)).
    Goods > ETB 20,000 or services > ETB 10,000; 3% with TIN & trade license, 30% without; micro-enterprises exempt. -/
def domesticWhtCharges (g : CanonGlobal) : List Charge :=
  if getBool g "etMicroEnterpriseAgent" false then []
  else
    let hasTin := getBool g "etSupplierHasTinAndLicense" true
    let rateBp := domesticWhtRateBp hasTin
    let goods := pos (getInt g "etDomesticGoodsPayment")
    let services := pos (getInt g "etDomesticServicesPayment")
    let rateLabel := if hasTin then "3% (art. 97(1))" else "30% without TIN/license (art. 97(4))"
    let goodsCharge : List Charge :=
      if goods > 20000 then
        [charge .incomeOther "Domestic withholding tax on supply of goods (Proc. 1395/2025 art. 97)"
          goods id (fun b => divR .down (rateBp * pos b) BP)
          (event := s!"transaction (> ETB 20,000 goods; {rateLabel})")
          (bearer := .withheld)
          (statute := "Proc. 1395/2025 art. 2(36)-(37) (renumbered art. 97(1), (4)), art. 4(2); in force 2026 (EFY 2019)")]
      else []
    let servicesCharge : List Charge :=
      if services > 10000 then
        [charge .incomeOther "Domestic withholding tax on supply of services (Proc. 1395/2025 art. 97)"
          services id (fun b => divR .down (rateBp * pos b) BP)
          (event := s!"transaction (> ETB 10,000 services; {rateLabel})")
          (bearer := .withheld)
          (statute := "Proc. 1395/2025 art. 2(36)-(37) (renumbered art. 97(1), (4)), art. 4(2); in force 2026 (EFY 2019)")]
      else []
    goodsCharge ++ servicesCharge

/-- Sub-rule 4: Employee self-withholding tax (Proc. 1395/2025 renumbered art. 98 / old art. 93;
    un-renumbered cross-references in art. 12(5)-(6) citing art. 93 and art. 87(3) citing art. 96 -> art. 101). -/
def selfWithholdingCharges (g : CanonGlobal) : List Charge :=
  let w := pos (getInt g "etSelfWithholdingWages")
  let exemptEmployer := getBool g "etSelfWithholdingEmployerExempt" true
  if w <= 0 || !exemptEmployer then []
  else
    let ev := if isLiteralReading g
      then "year (self-withholding art. 98; literal citation mismatch: art. 12(5)-(6) cites art. 93 not 98, art. 87(3) cites art. 96 not 101)"
      else "year (self-withholding art. 98; harmonized: art. 12(5)-(6) art. 93 -> 98, art. 87(3) art. 96 -> 101)"
    [charge .pit "Schedule A employee self-withholding tax (Proc. 1395/2025 art. 98; art. 12(5)-(6) cross-ref)"
      w id EtTax.taxAnnual
      (event := ev)
      (statute := "Proc. 979/2016 art. 93 renumbered art. 98 by Proc. 1395/2025 art. 2(40); art. 11 Schedule A rates; art. 12(5)-(6), art. 87(3); in force 2026 (EFY 2019)")]

/-- Sub-rule 5: Offshore indirect transfer tax (Proc. 1395/2025 art. 2(24), new art. 62(1)-(3), (7);
    art. 62(7) cites old art. 83 instead of renumbered art. 87). -/
def indirectTransferCharges (g : CanonGlobal) : List Charge :=
  let gain := pos (getInt g "etIndirectTransferGain")
  let ethVal := pos (getInt g "etIndirectTransferEthValue")
  let totalVal := pos (getInt g "etIndirectTransferTotalValue")
  let taxable := indirectTransferTaxableGain gain ethVal totalVal
  if taxable <= 0 then []
  else
    let oecd := if g.entity == .company then Oecd.cit else Oecd.pit
    let ev := if isLiteralReading g
      then "disposal (art. 62; literal citation mismatch: art. 62(7) cites art. 83 not renumbered art. 87)"
      else "disposal (art. 62; harmonized: art. 62(7) art. 83 -> renumbered art. 87)"
    [charge oecd "Offshore indirect transfer tax (Proc. 1395/2025 art. 62)"
      gain (fun _ => taxable) (fun b => divR .down (1500 * pos b) BP)
      (event := ev) (onDisposal := true)
      (statute := "Proc. 1395/2025 art. 2(24) (new art. 62(1)-(3), (7)), art. 2(40); 15% under art. 61(2); in force 2026 (EFY 2019)")]

def run (_ : List String) (g : CanonGlobal) (_ : List Charge) : List Charge :=
  if g.year != 2026 then []
  else
    catBAndMatInteractionCharges g ++
    companyMatCharges g ++
    domesticWhtCharges g ++
    selfWithholdingCharges g ++
    indirectTransferCharges g

/-- Family wired into `EtGlobal.Y2026.plan.extra` (2026 only; `covers := []` preserves OECD coverage list). -/
def family : Family :=
  { name := "Proc. 1395/2025 gross-sales, MAT, domestic WHT, self-withholding & indirect transfer (2026)",
    covers := [],
    run }

/-- Notes emitted only when a Proc. 1395/2025 cross-reference or specific flag is active (zero impact on existing rows). -/
def notes (g : CanonGlobal) : List String :=
  if g.year != 2026 then []
  else
    let n1 := if isLiteralReading g then
      ["Proc. 1395/2025 art. 2(40) renumbered Proc. 979/2016 arts. 22-102 to 22-108 while leaving five un-renumbered citations: art. 2(28) -> 49 (50), art. 12(5)-(6) -> 93 (98), art. 23(4) -> 49 (50), art. 62(7) -> 83 (87), art. 87(3) -> 96 (101)"]
      else []
    let n2 := if getBool g "etTaxHoliday" false then
      ["Proc. 1395/2025 art. 23(5) five-year carry-forward credit of MAT excess against future BIT is not modelled in a single-year evaluation"]
      else []
    n1 ++ n2

-- Well-formedness proofs for all emitted charges
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem catBAndMatInteractionCharges_wf (g : CanonGlobal) :
    ∀ c ∈ catBAndMatInteractionCharges g, c.WF := by
  intro c hc
  unfold catBAndMatInteractionCharges at hc
  simp only [List.mem_append] at hc
  rcases hc with (hc | hc) | hc <;> (split at hc <;> simp_all [charge_wf])
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem companyMatCharges_wf (g : CanonGlobal) :
    ∀ c ∈ companyMatCharges g, c.WF := by
  intro c hc
  unfold companyMatCharges at hc
  dsimp only at hc
  split at hc
  · simp at hc
  · split at hc
    · simp at hc
    · split at hc
      · simp at hc
      · simp_all [charge_wf]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem domesticWhtCharges_wf (g : CanonGlobal) :
    ∀ c ∈ domesticWhtCharges g, c.WF := by
  intro c hc
  unfold domesticWhtCharges at hc
  dsimp only at hc
  split at hc
  · simp at hc
  · simp only [List.mem_append] at hc
    rcases hc with hc | hc <;> (split at hc <;> simp_all [charge_wf])
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem selfWithholdingCharges_wf (g : CanonGlobal) :
    ∀ c ∈ selfWithholdingCharges g, c.WF := by
  intro c hc
  unfold selfWithholdingCharges at hc
  dsimp only at hc
  split at hc
  · simp at hc
  · simp_all [charge_wf]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem indirectTransferCharges_wf (g : CanonGlobal) :
    ∀ c ∈ indirectTransferCharges g, c.WF := by
  intro c hc
  unfold indirectTransferCharges at hc
  dsimp only at hc
  split at hc
  · simp at hc
  · simp_all [charge_wf]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem run_wf (args : List String) (g : CanonGlobal) (prev : List Charge) :
    ∀ c ∈ run args g prev, c.WF := by
  intro c hc
  unfold run at hc
  split at hc
  · simp at hc
  · simp only [List.mem_append] at hc
    rcases hc with (((hc | hc) | hc) | hc) | hc
    · exact catBAndMatInteractionCharges_wf g c hc
    · exact companyMatCharges_wf g c hc
    · exact domesticWhtCharges_wf g c hc
    · exact selfWithholdingCharges_wf g c hc
    · exact indirectTransferCharges_wf g c hc

-- Unit verification guards
-- Art. 50(3) Category B gross sales brackets (2%, 3%, 5%, 7%, 9%, >= 2M excluded)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard grossSalesTax 100000 == 2000
#guard grossSalesTax 100001 == 3000
#guard grossSalesTax 500000 == 15000
#guard grossSalesTax 1000000 == 50000
#guard grossSalesTax 1500000 == 105000
#guard grossSalesTax 1999999 == 179999
#guard grossSalesTax 2000000 == 0
-- Art. 23(1)-(2) 2.5% MAT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard matGross 2000000 == 50000
#guard matGross 1000000 == 25000
-- Art. 97(1), (4) domestic WHT rates
#guard domesticWhtRateBp true == 300
#guard domesticWhtRateBp false == 3000
-- Art. 62(1)-(3) offshore indirect transfer (>20% proportional, >50% full, 15% rate)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard indirectTransferTax 1000000 200000 1000000 == 0        -- exactly 20% -> exempt
#guard indirectTransferTax 1000000 300000 1000000 == 45000    -- 30% -> 300,000 * 15%
#guard indirectTransferTax 1000000 500000 1000000 == 75000    -- 50% -> 500,000 * 15%
#guard indirectTransferTax 1000000 500001 1000000 == 150000   -- >50% -> 1,000,000 * 15%

-- O4C step 2 (13 Dec 2026): 2026 exact-value pins on parsed inputs.
private def pgO4c (s : String) : CanonGlobal := match Lean.Json.parse s with
  | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default) | .error _ => default
-- provenance: statute (Proc. 1395/2025 art. 2(36), renumbered art. 97(1): 3 % withholding on goods over 20,000 Birr and services over 10,000 Birr: at 20000/10000 nothing; 20001x3%=600.03 -> 600, 10001x3%=300.03 -> 300)
#guard (domesticWhtCharges (pgO4c "{\"id\":\"w\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2026,\"company\":{\"etDomesticGoodsPayment\":20000,\"etDomesticServicesPayment\":10000}}")).map (·.due) == []
#guard (domesticWhtCharges (pgO4c "{\"id\":\"w\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2026,\"company\":{\"etDomesticGoodsPayment\":20001,\"etDomesticServicesPayment\":10001}}")).map (·.due) == [600, 300]
-- provenance: statute (Proc. 1395/2025 art. 2(24), new art. 62(1)-(3) with 15 % under art. 61(2): Ethiopian share 345679/1234567 = 28 % (>20 %, <=50 %) so taxable 1234567x345679/1234567 = 345679; x15% = 51851.85 -> 51851)
#guard (indirectTransferCharges (pgO4c "{\"id\":\"w\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2026,\"company\":{\"etIndirectTransferGain\":1234567,\"etIndirectTransferEthValue\":345679,\"etIndirectTransferTotalValue\":1234567}}")).map (·.due) == [51851]
-- provenance: statute (Proc. 1395/2025 art. 2(15), art. 50(1),(3): non-body below 2,000,000: 1999999x9% = 179999.91 -> 179999; at 2,000,000 excluded from art. 50 and art. 23(2) minimum tax 2.5 % applies: 50000)
#guard (catBAndMatInteractionCharges (pgO4c "{\"id\":\"w\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"etGrossSales\":1999999,\"household\":{\"id\":\"w\",\"year\":2026,\"adults\":[{\"age\":40}]}}")).map (·.due) == [179999]
#guard (catBAndMatInteractionCharges (pgO4c "{\"id\":\"w\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"proc1395\":{\"etGrossSales\":2000000},\"household\":{\"id\":\"w\",\"year\":2026,\"adults\":[{\"age\":40}]}}")).map (·.due) == [50000]

end EtGlobal.Y2026.Req97Proc1395
