import BoGlobal.PensionHealth
import BoTax.Legacy
import TaxKernel.Global
import AmerCommon

/-! 2025 fix (2026-11-22, found by the 2026 work, FIXES_2025.md bo). D.S. 5383 (1.5.2025), Disposición adicional única,
rewrites D.S. 21531 art. 8 c) 2: the pago a cuenta is the IVA rate "aplicada sobre el monto de un (1) Salario Mínimo
Nacional" (two before). Its retroactivity (Disposición final primera I) covers only the wage increase and the SMN, so
the 1 SMN credit applies from the RC-IVA period of May 2025 (the decree's date; grade B on the month): January-April
2 SMN, May-December 1 SMN. The vendored 1.x code is not edited: `out25` is the 1.x `out` (BoTax/Basic.lean, copied)
with `person25` in place of `person`; legacy mode (no `--global`) is the 1.x program and keeps 2 SMN all year. -/
namespace BoGlobal
open TaxKernel BoTax

/-- The monthly credit of n SMN (D.S. 21531 art. 8 c) 2), rounded as the 1.x does. -/
def creditMonth (n : Int) : Int := divR .halfUp (n * smn * rcivaRate) BP

/-- BoTax.person with the 2025 credit: 4 months of 2 SMN and 8 months of 1 SMN. -/
def person25 (wage se rent contrib invoices : Int) : Person :=
  let p := BoTax.person wage se rent contrib invoices
  -- D.S. 21531 art. 8 c) 2, amended by D.S. 5383 (1 May 2025), sole additional provision:
  -- "IVA aplicada sobre el monto de un (1) Salario Mínimo Nacional"; final first I
  -- makes only wages/SMN retroactive. In 2025, retain 2 SMN for four months and 1 for eight.
  -- Sum the percentage before whole-BOB output rounding: 357.50 monthly must stay fractional.
  -- Official: https://www.impuestos.gob.bo/wp-content/uploads/2025/09/DS-5383.pdf
  -- SHA256 c4ccdc354a0c1626967e4e2b90f68df3f32a70d84abf6f2b74f1988f86bd653a.
  -- Scope: dependent wage (modelled); invoice credit separate input; monthly carry/UFV not changed.
  let cr := if wage > 0 then divR .halfUp ((4 * 2 + 8 * 1) * smn * rcivaRate) BP else 0
  -- D.S. 21531 art. 8 a)-b): "total de pagos o acreditaciones mensuales";
  -- "La diferencia entre los ingresos y las deducciones ... constituye la base".
  -- Equal-month annual inputs: retain all wage/contribution units before final output rounding.
  -- SIN compilation 31 October 2026, DS 21531 art. 8 (same base clause in 2023 text):
  -- https://www.impuestos.gob.bo/wp-content/uploads/2026/11/1.-LEY-N%C2%B0-843-10-26.pdf
  -- SHA256 0214cc99697f77fa8b51d4531e3c6bc36dc061518da16ff745adedbf1e813c92.
  -- Ordinary domestic dependent wages modelled; equal monthly pay assumed;
  -- diplomatic extra deduction and monthly UFV balances not modelled.
  let baseYear := if wage > 0 then pos (pos wage - pos contrib - 12 * mniSMN * smn) else 0
  let taxBefore := divR .halfUp (baseYear * rcivaRate) BP
  { p with baseYear := baseYear, taxBeforeCredits := taxBefore, creditSMN := cr, wageTax := pos (taxBefore - cr - p.creditInvoices) }

def noteSMN : String :=
  "credit D.S. 21531 art. 8 c) 2: 13 % of 2 SMN a month January-April 2025, of 1 SMN from May 2025 (D.S. 5383 disposicion adicional unica)"

def out25 (c : HouseholdLine) : Out :=
  let n := c.adults.length
  let sh := fun (x : Int) => if n == 2 then [half1 x, half2 x] else [x]
  /- W5 review pass 2 (sweep P2-6): the household-total employee contribution is allotted to the adults in
  proportion to their wages (each person's own contribution is deducted from that person's income); it was halved, which
  gave a one-earner couple half its deduction. Halves only when nobody has wages. -/
  let socW : List Int := c.adults.map (fun a => pos a.wages)
  let wsumS := sumInts socW
  let socBy (x : Int) (i : Nat) : Int :=
    if n ≤ 1 then x else if wsumS = 0 then (if i = 0 then half1 x else half2 x)
    else if i = 0 then x - divR .down (x * socW.getD 1 0) wsumS else divR .down (x * socW.getD 1 0) wsumS
  let shW := fun (x : Int) => if n == 2 then [socBy x 0, socBy x 1] else [x]
  let w5 := (c.bool? "w5Contrib").getD true
  let given := c.int? "boEmployeeContrib"
  let statC : List Int := c.adults.map fun a => if a.wages > 0 then sipAnnual (pos a.wages) a.age else 0
  let contrib := match given with
    | some x => x
    | none => if w5 then sumInts statC else 0
  let contribBy : List Int := match given with
    | some x => shW x
    | none => if w5 then statC else shW 0
  let inv := (c.int? "boInvoices").getD 0
  let rows := (((c.adults.zip (sh c.rentalIncome)).zip contribBy).zip (sh inv))
  let ps := rows.map fun (((a, r), k), i) => person25 a.wages a.selfEmployment r k i

  -- Ley 843 art. 19 c): "Los provenientes de la colocación de capitales";
  -- art. 30: "13% (trece por ciento)". D.S. 21531 art. 6 limits the wage
  -- deduction to employment; art. 9 c) 2 gives "dos (2) Salarios Mínimos
  -- Nacionales, por cada mes" to quarterly declarers. Same clauses in 2025/2026.
  -- Official SIN September 2023 compilation (held capture 9 August 2024):
  -- https://sac.impuestos.gob.bo/formularios/pdf/1.-LEY%20N%C2%B0%20843-09-23.pdf
  -- SHA256 b206b8a2ef43bb0fa2aee27c8f0406fb4f9ccc7a301ec656fa8241fe8a3ae660.
  -- Official SIN compilation updated 31 October 2026:
  -- https://www.impuestos.gob.bo/wp-content/uploads/2026/11/1.-LEY-N%C2%B0-843-10-26.pdf
  -- SHA256 0214cc99697f77fa8b51d4531e3c6bc36dc061518da16ff745adedbf1e813c92.
  -- Default interest is ordinary domestic capital income. Article 19 c) exclusions
  -- require boInterestExempt or a qualified boTaxableInterest amount; early
  -- redemption is taxable. IUE income and foreign-source classification are inputs.
  -- Art. 9 a): "aportes a la seguridad social efectivamente pagados en plazo";
  -- boIndependentContrib and boIndependentVAT are eligible annual amounts.
  -- Art. 9 c) 1: invoices "a nombre del contribuyente", within "ciento veinte
  -- (120) días". boIndependentInvoices supplies qualified invoice values;
  -- boInvoices is used here only when there are no wages, preventing reuse.
  -- Aggregate income/expenses belong to the first adult unless boIndependentOwner=1;
  -- boIndependentShared certifies equal shares. Eligibility/ownership are input facts.
  -- Equal monthly income retained; actual filing dates, invoice verification,
  -- other ownership splits, additional invoice credits and UFV are not computed.
  let taxableInterest := if (c.bool? "boInterestExempt").getD false then 0 else
    min (pos c.interest) (pos ((c.int? "boTaxableInterest").getD c.interest))
  -- D.S.21531 arts.12/13, both 2025 and 2026: "a quienes no acrediten"
  -- NIT, "monto total del pago, sin lugar a deducción alguna"; Ley843
  -- art.30: "13% (trece por ciento)". Same art.12 in the official SIN
  -- September2023 (held9August2024) and 31October2026 copies cited above.
  -- boInterestDomesticInstitution certifies a domestic legal/institutional
  -- payer and resident individual recipient; boInterestNITPresented=false
  -- certifies that the recipient did not establish NIT registration.
  -- Absent facts retain the declarer route; NIT=true also retains it.
  -- Qualified art.19(c) exclusions are applied before either route.
  let withheldInterest := if
      (c.bool? "boInterestDomesticInstitution").getD false &&
      c.bool? "boInterestNITPresented" == some false then taxableInterest else 0
  let declaredInterest := taxableInterest - withheldInterest
  let interestWithholding := divR .halfUp (withheldInterest * rcivaRate) BP
  let independentContrib := pos ((c.int? "boIndependentContrib").getD 0)
  let independentVAT := pos ((c.int? "boIndependentVAT").getD 0)
  let independentInvoices := pos ((c.int? "boIndependentInvoices").getD
    (if wsumS = 0 then inv else 0))
  let otherShare := fun (x : Int) =>
    if (c.bool? "boIndependentShared").getD false then sh x
    else if n = 2 then
      if (c.int? "boIndependentOwner").getD 0 = 1 then [0, x] else [x, 0]
    else [x]
  let independent : List (Int × Int × Int) := (c.adults.zipIdx).map fun (a, i) =>
    let feeRent := pos a.selfEmployment + pos ((otherShare c.rentalIncome).getD i 0)
    let gross := feeRent + (otherShare declaredInterest).getD i 0
    -- D.S. 21531 art. 9 a): IVA "aplicable a las mismas"; ordinary bank
    -- interest is not reduced by VAT paid on fee or rental receipts (2025/2026).
    let vatReduction := min feeRent ((otherShare independentVAT).getD i 0)
    let taxable := pos (gross - vatReduction -
      (otherShare independentContrib).getD i 0)
    let before := divR .halfUp (taxable * rcivaRate) BP
    let creditSMN := if gross > 0 then divR .halfUp (12 * 2 * smn * rcivaRate) BP else 0
    let creditInvoices := divR .halfUp ((otherShare independentInvoices).getD i 0 * rcivaRate) BP
    (before, creditSMN, pos (before - creditSMN - creditInvoices))
  -- DS5301 art.49 (2January2025), official SIN31October2026 pp83-84:
  -- "los Agentes de Bolsa deben proceder con la retención"; Ley843art30
  -- "13% (trece por ciento)". Same charging provision in 2025 and 2026.
  -- URL/hash: official SIN October2026 compilation cited above.
  -- boListedShareBrokerRciva certifies a resident individual outside IUE,
  -- a domestic broker/exchange sale after DS5301 entered force, an ordinary
  -- share outside the special instrument exclusions, and the legal gain base.
  -- Aggregate gains and typed sales are distinct receipts under the contract.
  let listedShareBrokerGain := if (c.bool? "boListedShareBrokerRciva").getD false
    then pos c.capitalGains else 0
  let listedShareBrokerTax := divR .halfUp (listedShareBrokerGain * rcivaRate) BP
  let pensionHealth := BoGlobal.pensionHealthAdditional c
  let unsup :=
    (if given.isNone && w5 then ["SIP contributions computed (Ley 065, D.S. 778): monthly wage = annual / 12; ANS rates and thresholds: Ley 1582 art. 2 II, from 2024"] else
     ["employee SIP outside the computed wage profile uses boEmployeeContrib (annual wage contribution total); paid independent contributions use boIndependentContrib separately"]) ++ [
     "invoice credit (D.S. 21531 art. 8 c) 1, plus the 20 % extra for Bolivian-made goods of D.S. 5503 from December 2025) needs boInvoices; taken as 0",
     noteSMN,
     "balance in favour at the year end carries to the next year (not refunded); UFV maintenance of value ignored"] ++
    (if c.interest != 0 then ["interest: ordinary domestic income taxed under Ley 843 art. 19 c); qualified exclusions use boInterestExempt/boTaxableInterest; quarterly credits and paid contributions follow D.S. 21531 art. 9; boInterestDomesticInstitution=true with boInterestNITPresented=false certifies art.12 gross withholding, without declarer credits"] else []) ++
    (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: RC-IVA under Ley 843 art. 19 g) and D.S. 21531 art. 9; qualified VAT, paid social-contribution and invoice values use boIndependentVAT, boIndependentContrib and boIndependentInvoices; equal monthly income; ordinary professional IT is reported separately in global mode (Ley843arts72-77/DS21532arts4,7), with gross/regime/exemption/IUE facts"] else []) ++
    (if c.rentalIncome != 0 then ["rent: RC-IVA under Ley 843 art. 19 a) and D.S. 21531 art. 9; qualified VAT deductions and invoice credits require input amounts; equal monthly income; IT not computed"] else []) ++
    (if c.capitalGains != 0 then
      if (c.bool? "boListedShareBrokerRciva").getD false then ["capitalGains: certified domestic broker RC-IVA gain, DS5301art49/Ley843art30; resident private investor outside IUE and special instrument exclusions"]
      else ["capitalGains: not modelled; domestic broker/private-investor gain classification requires boListedShareBrokerRciva"]
     else [])
  Out.make c "BO" "BOB" (sumInts (ps.map (·.wageTax)) + sumInts (independent.map fun p => p.2.2) + interestWithholding + listedShareBrokerTax)
    (employeeSocial := pos contrib + independentContrib + pensionHealth) -- Ley 065 arts. 60/67; D.S. 822 arts. 32/33.
    (detail := [Out.d "pensionHealthAdditional" pensionHealth,
                Out.d "interestTaxable" taxableInterest,
                Out.d "interestWithheld" withheldInterest,
                Out.d "interestWithholding" interestWithholding,
                Out.d "listedShareBrokerGain" listedShareBrokerGain,
                Out.d "listedShareBrokerTax" listedShareBrokerTax,
                Out.d "independentTaxBeforeCredits" (sumInts (independent.map (·.1))),
                Out.d "independentCreditSMN" (sumInts (independent.map fun p => p.2.1)),
                Out.d "taxableIncome" (sumInts (ps.map (·.baseYear))),
                Out.d "taxBeforeCredits" (sumInts (ps.map (·.taxBeforeCredits))),
                Out.d "credit13pct2SMN" (sumInts (ps.map (·.creditSMN))),
                Out.d "creditInvoices" (sumInts (ps.map (·.creditInvoices))),
                Out.dStr "dividends" "not object of the RC-IVA (Ley 843 art. 19 c: 'No estan incluidos los dividendos')",
                Out.dStr "pensions" "not subject to income tax (Ley 065 art. 66); health deductions follow arts. 60/67 and D.S. 822", Out.d "smn" smn])
    (unsupported := unsup)

/-- The 1.x country with the 2025 SMN credit (2025 fix). -/
def country25 : Country := { BoTax.country with compute := out25, computeWith := fun _ c => out25 c }

-- D.S. 21531 art. 8 c) 2: aggregate the 2025 percentage without rounding each monthly credit.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (BoTax.person (12 * 11000) 0 0 0 0).wageTax == 0
#guard (person25 (12 * 11000) 0 0 0 0).wageTax == 2860
#guard (person25 (12 * 11000) 0 0 0 0).creditSMN == 5720
-- no wage: unchanged
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((person25 0 1000 0 0 0).wageTax, (person25 0 1000 0 0 0).indepTax) == ((BoTax.person 0 1000 0 0 0).wageTax, (BoTax.person 0 1000 0 0 0).indepTax)
end BoGlobal

namespace BoGlobal
open TaxKernel TaxKernel.Global Lean

/-- The 1.x model with the 2025 SMN credit (`ofCountry`; 2025 fix 2026-11-22). -/
def base : GlobalModel := GlobalModel.ofCountry country25

/-- The 1.x income tax (income tax + surtaxes + local income tax) of a household: for stacking (`stackedTax`). -/
def pitOf (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (base.pit args c)

end BoGlobal
