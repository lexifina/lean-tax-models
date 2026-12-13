import R4Common
import TaxKernel.Keys
import TaxKernel.WellFormed

/-!
# Kenya 2025: corporation tax (1200) and non-resident withholding

Source: Income Tax Act Cap. 470, Kenya Law consolidation at 2025-07-01 (`world/B10-anglophone-africa/ke/law/ita_2025-07-01.txt`).

* **Corporation rate** Third Schedule Head B para 2 (a): resident company "for the year of income 2021 and each
  subsequent year … 6.00" shillings in each twenty (30 %); (b) non-resident with a PE, "for the year of income 2024 and
  each subsequent year of income | 6.00" (30 %).
* **Minimum tax** s. 12D: "[Repealed by Act No. 9 of 2025, s. 6]" (Finance Act 2025, from 1 July 2025); Head B para
  11 had it at "one per cent of the gross turnover". Not applied (mid-year repeal noted per entity).
* **Non-resident rates** Head B para 3: (a) management or professional fees "twenty per cent of the gross sum"; (b)
  "a royalty … twenty per cent"; (d) "a dividend, fifteen per cent" (EAC citizens 5 %); (e) (i) interest "fifteen per
  cent of the gross sum payable".
-/

namespace KeGlobal
open TaxKernel TaxKernel.Global

def ct : CorpRegime := { name := "Corporation tax", sched := Schedule.flat 3000 }

-- provenance: property (well-formedness of the parameter record)
theorem ct_valid : TaxKernel.Global.CorpRegime.wf ct = true := by decide

def nonResident : Wht :=
  { name := "Withholding tax (non-residents)",
    rules := [{ kind := .dividend, rateBp := 1500, statute := "ITA Third Schedule Head B para 3 (d) (15 %)" },
              { kind := .interest, rateBp := 1500, statute := "ITA Third Schedule Head B para 3 (e) (i) (15 %)" },
              { kind := .royalty, rateBp := 2000, statute := "ITA Third Schedule Head B para 3 (b) (20 %)" },
              { kind := .services, rateBp := 2000, statute := "ITA Third Schedule Head B para 3 (a) (20 %)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem nonResident_valid : TaxKernel.Global.Wht.wf nonResident = true := by decide

/- G-gft2-KE (30 Nov 2026). Income Tax Act Cap. 470 (KRA official consolidation 2026, held
`exchange/law/KE/ke_income_tax_act_2026_kra_official.pdf`) s. 12C (1): "a tax to be known as turnover tax shall be payable
by any resident person whose turnover from business is more than one million shillings but does not exceed or is not
expected to exceed twenty-five million shillings during any year of income"; (2): such a person "may, by notice in
writing addressed to the Commissioner, elect not to be subject to the provisions of this section"; (3) (c) (the former
exclusion of incorporated companies) "deleted by Act No. 2 of 2020". Third Schedule Head B para 9 (Act No. 4 of 2023):
"The rate of turnover tax shall be one point five percent of the gross receipts of the business of a taxable person
under section 12C." Applied in place of corporation tax to a resident company whose turnover is above 1 million and
not above 25 million shillings, unless `company.flags` holds "turnoverTaxOptOut" (the s. 12C (2) election). Not
distinguished: the s. 12C (3) exclusions (rental income, management, professional or training fees, income under a
final withholding tax) and the monthly tax periods (the year's turnover is taken). -/
/-- ITA Cap. 470 s. 12C(1): turnover "more than one million shillings but does not exceed ... twenty-five million shillings". -/
def totTurnoverLower : Int := 1000000
def totTurnoverUpper : Int := 25000000

def totApplies (g : CanonGlobal) : Bool :=
  decide (totTurnoverLower < g.company.turnover) && decide (g.company.turnover ≤ totTurnoverUpper)
    && !g.company.flags.contains "turnoverTaxOptOut"
    && !(g.raw.getObjValD TaxKernel.K.«resident».name == Lean.Json.bool false)

def totCharge (g : CanonGlobal) : Charge :=
  charge .cit "Turnover tax" g.company.turnover id (fun x => divR .down (150 * pos x) BP)
    (statute := "ITA s. 12C (1); Third Schedule Head B para 9 (1.5 % of gross receipts; turnover above KSh 1 million, not above KSh 25 million)")

def corporate : Family :=
  { name := "1200 corporation tax", covers := [.cit],
    run := fun _ g _ => if g.entity != .company then [] else
      (if totApplies g then [totCharge g]
       else [R4.citCharge ct {} g.company "ITA Third Schedule Head B para 2 (a) (6.00 in each twenty shillings: 30 %)"])
      ++ nonResident.charges g.company }

def corporateNotes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["ITA s. 12D minimum tax (1 % of gross turnover) repealed by the Finance Act 2025 (Act No. 9 of 2025, s. 6) from 1 July 2025: not applied"]
  ++ (if g.company.lossesForward ≠ 0 then ["ITA s. 15 (4) loss rule not read: losses offset in full"] else [])
  ++ ["significant economic presence tax (s. 12E) and the domestic minimum top-up tax: not modelled"]
  ++ (if totApplies g then ["turnover tax (s. 12C) applied in place of corporation tax: the s. 12C (3) exclusions (rental income, management, professional or training fees, income under a final withholding tax) are not distinguished; state company.flags turnoverTaxOptOut for the s. 12C (2) election"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard divR .down (150 * pos 3000000) BP == 45000

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard R4.corpTax ct {} { profit := 1000000 } == 300000
#guard nonResident.amount { kind := .dividend, amount := 1000000 } == 150000

end KeGlobal

-- B2 statute tests: begin (expected values hand-computed from the provisions quoted in this module's docstring; not the model's output)
-- provenance: statute (ITA s. 12C (1): turnover tax on a resident "whose turnover from business is more than one million shillings but does not exceed ... twenty-five million shillings"; Third Schedule Head B para 9 "one point five percent of the gross receipts"; para 2 (a) corporation tax "6.00 in each twenty shillings" (30 %), quoted): profit 100,000 with turnover 1,000,000 / 1,000,001 / 25,000,000 / 25,000,001
#guard ((KeGlobal.corporate.run [] ({ id := "c", entity := .company, household := { id := "c" }, company := { turnover := 1000000, profit := 100000 } } : TaxKernel.Global.CanonGlobal) []).map (·.due)) == [30000]
#guard ((KeGlobal.corporate.run [] ({ id := "c", entity := .company, household := { id := "c" }, company := { turnover := 1000001, profit := 100000 } } : TaxKernel.Global.CanonGlobal) []).map (·.due)) == [15000]
#guard ((KeGlobal.corporate.run [] ({ id := "c", entity := .company, household := { id := "c" }, company := { turnover := 25000000, profit := 100000 } } : TaxKernel.Global.CanonGlobal) []).map (·.due)) == [375000]
#guard ((KeGlobal.corporate.run [] ({ id := "c", entity := .company, household := { id := "c" }, company := { turnover := 25000001, profit := 100000 } } : TaxKernel.Global.CanonGlobal) []).map (·.due)) == [30000]
-- B2 statute tests: end
