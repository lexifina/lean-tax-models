import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Missouri gross tax on other tobacco products, 2025 and 2026
Official sources fetched 2026-11-26.

RSMo149.160(1), current effective1993-10-01 text:
https://revisor.mo.gov/main/OneSection.aspx?section=149.160
SHA256 6ca1f177d558fb4c30a59f944daae827481538ce10ecb9a48853196e88da38f1.
"A tax is levied upon the first sale of tobacco products, other than cigarettes,
within the state"; "ten percent of the manufacturer's invoice price before
discounts and deals" = 10/100, both2025and2026. Returned-merchandise credits
and the conditional expiration in subsection4 are outside this gross base;
the current Revisor continues to publish the section with its conditional note.

RSMo149.011(5),(7),(12),(16), current effective1994-10-01 text:
https://revisor.mo.gov/main/OneSection.aspx?section=149.011
SHA256 d61bf758c1eafd0c143aae9fc1c9ae629385568431ad4407492574705e71b50a.
"First sale within the state", first sale to a retailer or "to a person at
retail within the state of Missouri". "Manufacturer's invoice price", the
"original net invoice price ... as shown by the manufacturer's original invoice".
Sale includes possession for consumption; qualifying product classification
is restricted here to cigars, chewing tobacco, pipe tobacco, roll-your-own
tobacco and snuff. Cigarettes are excluded.

RSMo149.170(1), current effective1994-12-31 text:
https://revisor.mo.gov/main/OneSection.aspx?section=149.170
SHA256 2a1b2bfbd743c91db90197f155335a3c7def25967b99d15ca933d89f6c53324d.
"From every remittance ... on or before the date ... due ... deduct and retain
an amount equal to two percent thereof". This separate remittance deduction
is not calculated: an explicit gross-before-remittance input flag is required.

Conditions: Missouri, year2025/2026 and the five product categories are modelled.
First taxable sale, established manufacturer-invoice basis before discounts,
tax not paid, absence of returned-merchandise credits, and request for the gross
charge are input flags. Invoice amounts are summed before applying the rate;
no conversion from retail prices is inferred. Conditional legislative sunset,
credits, remittance deduction, penalties and interest are not modelled. Current
statutory section and current DOR Form5067 corroborate ongoing administration;
the calculator is used only as referee, not as the model's legal source.
Integer-dollar output truncates only after summing the gross base.
-/
namespace UsGlobal.MoTobacco
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def eligible (j : Json) : Bool :=
  TaxKernel.K.«region».str j == "MO" &&
  (["chewingTobacco", "pipeTobacco", "cigar", "rollYourOwnTobacco", "snuff"].contains
    (TaxKernel.K.«usMoOtpCategory».str j)) &&
  TaxKernel.K.«usMoOtpFirstSaleInState».bool j && TaxKernel.K.«usMoOtpInvoiceBasisEstablished».bool j &&
  TaxKernel.K.«usMoOtpTaxUnpaid».bool j && TaxKernel.K.«usMoOtpNoReturnsOrCredits».bool j &&
  TaxKernel.K.«usMoOtpGrossBeforeRemittanceDiscount».bool j &&
  TaxKernel.K.«usMoOtpManufacturerInvoicePrice».int j >= 0

def grossTax : Family :=
  { name := "5121 Missouri gross other tobacco tax", covers := [.excise],
    run := fun _ g _ =>
      if !(g.year == 2025 || g.year == 2026) then [] else
      let lines := (TaxKernel.K.«consumption».arr g.raw).toList.filter eligible
      if lines.isEmpty then [] else
      let base := (lines.map fun j => TaxKernel.K.«usMoOtpManufacturerInvoicePrice».int j).foldl (· + ·) 0
      [charge .excise "Missouri gross other tobacco excise" base id
        (fun value => divR .down (value * 10) 100)
        (event := "eligible first sales") (level := .state)
        (statute := "RSMo149.011(5),(7),(12),(16),149.160(1); current official Revisor texts effective1993/1994; 10% of manufacturer invoice price before discounts; gross charge before149.170timely-remittance deduction; established firstsale/invoice facts and no returned-merchandise credits")] }

def families : List Family := [grossTax]

end UsGlobal.MoTobacco
