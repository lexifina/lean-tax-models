import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# North Carolina insurance gross premiums tax, 2026 (N.C. Gen. Stat. § 105-228.5) 

Official text read: N.C. Department of Revenue, "Tax Rates and Charges" (ncdor.gov/taxes-forms/other-taxes-and-fees/
insurance-premiums-tax-information/tax-rates-and-charges, sha256 1ff7402665066a4a, read 4 Dec 2026 from the laptop
route; ncleg.gov refuses): "Tax rates and charges for insurers taxed under G.S. 105-228.5 are as follows: Workers'
Compensation -- 2.50% Other taxable contracts -- 1.90% Prepaid Health Plans -- 1.90% Property coverage contracts --
.74% [1] Article 65 Corporations -- 1.90% Health Maintenance Organizations -- 1.90% Insurance Regulatory Charge
(2024 - 2025 -- 2.00%); (2026 -- 6.5%)"; note 1: "The additional tax on property coverage contracts is imposed on ten
percent (10%) of the gross premiums from policies providing coverage for automobile physical damage and one hundred
percent (100%) of the gross premium from all other property coverage contracts". The Insurance Regulatory Charge
(G.S. 58-6-25) is not modelled here.

Input (company, `usState` "NC", 2026): `ncInsurancePremiums` {`otherContracts` (life, health, liability and other
contracts, prepaid health plans, Article 65 corporations, HMOs), `workersComp`, `autoPhysicalDamage`,
`otherProperty`} gross premiums, or `insuranceGrossPremiums` (all taxed at 1.9 %).
-/
namespace UsGlobal.NorthCarolinaInsurancePremiums
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

/-- Tax in 1/10000 dollar. -/
def taxBp (other wc autoPd prop : Int) : Int :=
  (pos other + pos autoPd + pos prop) * 190 + pos wc * 250 + (divR .halfUp (pos autoPd) 10 + pos prop) * 74

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard divR .halfUp (taxBp 500000 0 0 0) 10000 == 9500
#guard divR .halfUp (taxBp 0 100000 300000 200000) 10000 == 13702

def charges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.year != 2026 then [] else
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  if TaxKernel.K.«usState».str c != "NC" then [] else
  let (other, wc, apd, prop) : Int × Int × Int × Int :=
    if TaxKernel.K.«ncInsurancePremiums».has c then
      let o := c.getObjValD TaxKernel.K.«ncInsurancePremiums».name
      (TaxKernel.K.«otherContracts».int o, TaxKernel.K.«workersComp».int o, TaxKernel.K.«autoPhysicalDamage».int o, TaxKernel.K.«otherProperty».int o)
    else if TaxKernel.K.«insuranceGrossPremiums».has c then (TaxKernel.K.«insuranceGrossPremiums».int c, 0, 0, 0)
    else (0, 0, 0, 0)
  let base := pos other + pos wc + pos apd + pos prop
  if base == 0 then [] else
  let tax := divR .halfUp (taxBp other wc apd prop) 10000
  [charge .cit "North Carolina insurance gross premiums tax" base id (fun _ => tax) (level := .state)
    (statute := s!"N.C. Gen. Stat. § 105-228.5; NCDOR Tax Rates and Charges: 1.9 % on other contracts and property premiums {pos other + pos apd + pos prop}, 2.5 % on workers' compensation {pos wc}, additional .74 % on 10 % of automobile physical damage {pos apd} and on other property {pos prop}; 2026")]

def family : Family :=
  { name := "1341 North Carolina insurance gross premiums tax 2026",
    covers := [],
    run := fun _ g _ => charges g }

def families : List Family := [family]

end UsGlobal.NorthCarolinaInsurancePremiums
