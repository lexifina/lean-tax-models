import DeGlobal.Model
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead
import DeGlobal.FamilyIds
import DeGlobal.ChargeIds

/-!
# Germany: eligible trade-tax loss carryforward

Official GewStG §10a sentences 1,2,6,8-11 and §36, fetched 2026-11-26:
https://www.gesetze-im-internet.de/gewstg/__10a.html
"bis zu einem Betrag in Höhe von 1 Million Euro um die Fehlbeträge gekürzt";
"Der 1 Million Euro übersteigende maßgebende Gewerbeertrag ist bis zu 60 Prozent ...
zu kürzen"; "Die Höhe der vortragsfähigen Fehlbeträge ist gesondert festzustellen".
The §36(1) temporal rule applies the current version from Erhebungszeitraum2021;
§36 special dates do not replace the sentences1-2 allowance for2025 or2026.
Source HTML hashes and operative condition quotes: owners/DE/sources/gewst10a.json
and gewst36.json. Federal loss rule; municipal Gewerbesteuer with the existing
user-supplied Hebesatz, no municipality-specific rate introduced.

`deEligibleTradeTaxLossCarryforward` is the separately determined remaining
trade-tax loss balance that is legally deductible for this entity and year after
§10a restrictions, including business identity, taxpayer identity, §§8c/8d KStG
and fiscal-unit restrictions. It is not inferred from corporation-tax lossesForward.
The input is confined to ordinary company assessments; partnership allocations,
pre-contract fiscal-unit losses, changes in business/taxpayer and §8c/8d eligibility
are not inferred: the amount must already satisfy those legal tests.
Absent/zero is neutral. Both2025 and2026 use the separately read §10a rule.
-/
namespace DeGlobal.TradeLosses
open TaxKernel TaxKernel.Global

def eligibleLoss (g : CanonGlobal) : Int :=
  pos (TaxKernel.K.«deEligibleTradeTaxLossCarryforward».int (g.raw.getObjValD TaxKernel.K.«company».name))

/-- §10a: 1 Million Euro full offset, 60 Prozent of excess in2025 and2026. -/
def offset (income available : Int) : Int :=
  min (pos available) (min (pos income) 1000000 + divR .down (6000 * pos (income - 1000000)) BP)

def changedCharge (g : CanonGlobal) (c : Charge) : Charge :=
  if !c.isId DeGlobal.ChargeIds.Gewerbesteuer || eligibleLoss g ≤ 0 then c else
    let income := pos (c.base - min (pos c.base) (DeGlobal.localBusinessTaxDeduction g))
    let remaining := income - offset income (eligibleLoss g)
    let gross := DeGlobal.gewerbesteuerBase (DeGlobal.hebesatzPct g) remaining
    { c with
      relieved := toMultiple .down 100 remaining, gross := gross,
      due := gross - c.credit,
      statute := c.statute ++ "; GewStG §10a Sätze1-2,6,8-11: eligible separately determined trade-tax losses, 1 Million Euro plus 60 Prozent of excess (2025/2026)" }

def wrapFamily (f : Family) : Family :=
  if f.id != some DeGlobal.FamilyIds.fam1200KstSolzGewst then f else
    { f with run := fun args g prev =>
        let cs := f.run args g prev
        if g.entity != .company || eligibleLoss g ≤ 0 || !(g.year == 2025 || g.year == 2026) then cs
        else cs.map (changedCharge g) }

def wrap (m : GlobalModel) : GlobalModel := { m with families := m.families.map wrapFamily }
def dated (d : DatedModel) : DatedModel := { d with base := wrap d.base, years := d.years.map wrap }
end DeGlobal.TradeLosses
