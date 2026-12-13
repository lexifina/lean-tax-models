import MrGlobal.MF
import R4Common
import TaxKernel.Keys
import TaxKernel.KeyRead
import MrGlobal.ChargeIds

/-!
Mauritania: ordinary-company income tax regimes in 2025 and 2026.

CGI arts. 44, 46, 47 and 51 (official January 2023 edition) distinguish the
intermediate regime at annual turnover excluding tax up to MRU 5,000,000 from
the normal regime above that amount. The 2024-2026 finance-law amendment
sections checked by ME1 did not change these provisions. An election or
two-year normal-regime carryover is supplied as an input fact when applicable.

Original words: art. 44(1) “supérieur à cinq millions (5.000.000) d’Ouguiya”;
art. 46(1) “inférieur ou égale à cinq millions (5.000.000) d’Ouguiya”;
art. 46(2) “sont soumises au régime du bénéfice réel normal dès l’exercice
suivant”; art. 51(2) “égal à 25 % du bénéfice net imposable ou à 2,5 % des
produits imposables définis à l’article 8 exceptés les transferts et reprises
de charges si ce dernier montant est supérieur au premier”; art. 51(1) “Le
minimum de perception de l’impôt est fixé à cent mille (100.000) Ouguiya pour
les contribuables relevant du régime du bénéfice réel normal.”
-/

namespace MrGlobal.ME1Minimum
open TaxKernel TaxKernel.Global Lean

def companyRaw (g : CanonGlobal) : Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok j => j
  | .error _ => Json.null

def special (g : CanonGlobal) : Bool :=
  let r := companyRaw g
  TaxKernel.K.«mrCommercialFishing».bool r || TaxKernel.K.«mrMauritaniaAirlines».bool r ||
  TaxKernel.K.«mrArticle225CommissionCompany».bool r ||
  ["commercialFishing", "MauritaniaAirlines", "article225Commission"].any g.company.flags.contains

def intermediate (g : CanonGlobal) : Bool :=
  let r := companyRaw g
  let annual := TaxKernel.K.«mrAnnualizedTurnover».int r g.company.turnover
  g.entity == .company && (annual ≤ 5000000 || TaxKernel.K.«mrIntermediateCarryover».bool r) &&
    !(TaxKernel.K.«mrNormalRegimeElection».bool r) &&
    !(TaxKernel.K.«mrNormalRegimeCarryover».bool r) && !special g

def intermediateDue (g : CanonGlobal) : Int :=
  let products := pos (TaxKernel.K.«mrArt8Products».int (companyRaw g) g.company.turnover)
  let ordinary := R4.regularStep MrGlobal.citR 10 g.company
  let alternative := R4.MinTax.amount { bp := 250, floor := 0 } { g.company with turnover := products }
  max ordinary alternative

def correctCharge (g : CanonGlobal) (ch : Charge) : Charge :=
  if intermediate g && ch.isId MrGlobal.ChargeIds.ImpotSurLesSocietes then
    let amount := intermediateDue g
    let applied := min (pos ch.credit) amount
    { ch with gross := amount, credit := applied, due := (amount - applied), statute := ch.statute ++ "; CGI arts. 44(1), 46(1)-(2), 47, 51(2): bénéfice réel intermédiaire; égal à 25 % du bénéfice net imposable ou à 2,5 % des produits imposables définis à l’article 8 exceptés les transferts et reprises de charges si ce dernier montant est supérieur au premier; minimum de perception cent mille (100.000) Ouguiya applies only to régime du bénéfice réel normal" }
  else ch

def correctFamily (f : Family) : Family :=
  if f.isFamily MrGlobal.corporate then
    { f with run := fun a g p => (f.run a g p).map (correctCharge g) }
  else f

def withRegime (m : GlobalModel) : GlobalModel :=
  { m with families := (m.families.map correctFamily), unsupported := (fun a g => m.unsupported a g ++
      (if intermediate g then
         ["Intermediate-regime base: company.mrArt8Products supplies Art. 8 taxable products excluding transfers/reversals; otherwise company.turnover is the stated proxy. Set company.mrAnnualizedTurnover for a partial year, company.mrIntermediateCarryover for the first year after crossing the upper threshold, and company.mrNormalRegimeElection or company.mrNormalRegimeCarryover when applicable (CGI arts. 8, 44, 46, 47, 51)."]
       else []) ++ (if special g then ["Special company regime requires separate facts and calculation (CGI art. 51); ordinary-regime company charge is not verified for this input."] else [])) }

def before : DatedModel := MrGlobal.MF.dated
def dated : DatedModel := { before with base := withRegime before.base, years := before.years.map withRegime }

end MrGlobal.ME1Minimum
