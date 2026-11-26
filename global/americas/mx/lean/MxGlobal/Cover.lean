import MxGlobal.Corporate
import MxGlobal.Pit

/-!
# Mexico: optional inputs read by the 2025 model and the 2026 key (absent by default)

| Key (company record) | Provision |
|---|---|
| `ptuAvgPriorYears`, `ptuPaid`, flag "ptuExemptNewCompany" | LFT arts. 117, 120, 123, 126, 127 fr. VIII (DOF 23-04-2021); LISR art. 9 fr. I and last paragraph |
| `personnelSubcontracting` {amount, registeredSpecialised, coreActivity} | LFT arts. 12-15 (DOF 23-04-2021); LISR art. 27 fr. V, art. 28 fr. XXXIII; LIVA art. 5 fr. II |
| `integratedGroup` {groupPositive, groupLosses, participationBp} | LISR arts. 59-71 (régimen opcional para grupos de sociedades), art. 64 |

A line without these keys gives the same output as before (`cover/WA/compat/MX.txt`).
-/

namespace MxGlobal.Cover
open TaxKernel TaxKernel.Global AmerCommon MxGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok .null => false | .ok _ => true | .error _ => false
def co (g : CanonGlobal) : Json := g.raw.getObjValD "company"
def bp (x r : Int) : Int := divR .down (x * r) BP
def flagged (g : CanonGlobal) (f : String) : Bool := (strList (co g) "flags").contains f

/-! ## Subcontracting of personnel -/

/-- LFT art. 12: subcontracting of personnel is prohibited; art. 13-15: specialised services or works outside the
corporate purpose and main activity of the beneficiary, by a contractor registered with the STPS (REPSE), are allowed.
LISR art. 27 fr. V and art. 28 fr. XXXIII: payments for subcontracted personnel are not deductible; those for
registered specialised services are. -/
def subcontractingNonDeductible (g : CanonGlobal) : Int :=
  let s := (co g).getObjValD "personnelSubcontracting"
  if !has (co g) "personnelSubcontracting" then 0 else
  if boolField s "registeredSpecialised" && !boolField s "coreActivity" then 0 else pos (intField s "amount")

/-! ## PTU -/

/-- LISR art. 9 last paragraph: the PTU base is the taxable income (accruable income less authorised deductions) without
deducting the PTU paid or losses; here profit + add-backs − exempt income + non-deductible subcontracting. -/
def ptuBase (g : CanonGlobal) : Int :=
  pos (g.company.profit + g.company.addBacks - g.company.exemptIncome + subcontractingNonDeductible g)

/-- LFT art. 117 (10 %, Resolución de la Sexta Comisión Nacional, DOF 21-12-2009), art. 127 fr. VIII (2021): each worker's
share at most three months of salary or the average received in the last three years, whichever is higher (applied to
the payroll as a whole); art. 126 fr. I-II: new companies exempt. -/
def ptuAmount (g : CanonGlobal) : Int :=
  if flagged g "ptuExemptNewCompany" then 0 else
  if g.company.employees == 0 && g.company.payroll ≤ 0 then 0 else
  min (bp (ptuBase g) 1000) (max (divR .down (pos g.company.payroll * 3) 12) (pos (intField (co g) "ptuAvgPriorYears")))

def ptuF : Family :=
  { name := "6000 PTU and subcontracting (optional input)", covers := [],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let c := co g
      let sub := subcontractingNonDeductible g
      (if !has c "ptuAvgPriorYears" then [] else
        [flatCharge .other "PTU (participación de los trabajadores en las utilidades; a statutory profit share paid to the employees, not a tax)" (ptuAmount g)
          (base := ptuBase g) (statute := "Constitución art. 123 A fr. IX; LFT arts. 117, 120 (10 % of the taxable income of LISR art. 9), 126, 127 fr. VIII (cap: three months of salary or the three-year average, DOF 23-04-2021)")]
       ++ (let paid := min (pos (intField c "ptuPaid")) (ptuBase g)
           if paid == 0 then [] else
           [flatCharge .cit "Impuesto sobre la renta: PTU pagada" (-(bp paid 3000)) (base := paid)
             (statute := "LISR art. 9 fr. I: the taxable result is the fiscal profit less the PTU paid in the year (30 %)")]))
      ++ (if sub == 0 then [] else
        [flatCharge .cit "Impuesto sobre la renta: subcontratación de personal no deducible" (bp sub 3000) (base := sub)
          (statute := "LFT arts. 12-15 (DOF 23-04-2021); LISR art. 27 fr. V, art. 28 fr. XXXIII: payments for subcontracted personnel, or for specialised services that are not registered (REPSE) or are within the main activity, not deductible (30 %)")]) }

/-! ## Group integration -/

/-- LISR art. 64: the integrated companies with a positive fiscal result pay the tax times the factor of integrated
fiscal result, (positive results − losses of the integrated group) / positive results; the rest is deferred and paid
three years later (art. 64 last paragraph, updated by inflation). LISR art. 60: integration needs more than 80 % of the
voting shares held directly or indirectly by the integradora. -/
def factorBp (g : CanonGlobal) : Option Int :=
  let j := (co g).getObjValD "integratedGroup"
  if !has (co g) "integratedGroup" || intField j "participationBp" 10000 ≤ 8000 then none else
  let p := pos (intField j "groupPositive")
  if p == 0 then none else some (clamp 0 BP (divR .down (BP * (p - pos (intField j "groupLosses"))) p))

def keyed (g : CanonGlobal) : Bool :=
  g.entity == .company && (has (co g) "ptuAvgPriorYears" || has (co g) "personnelSubcontracting" || has (co g) "integratedGroup")

def wrapFam (f : Family) : Family :=
  if f.name == "1200 Impuesto sobre la renta (personas morales)" then
    { f with run := fun a g p =>
        let cs := f.run a g p
        match (if keyed g then factorBp g else none) with
        | none => cs
        | some k => cs.map fun ch =>
            if ch.tax != Corporate.regime.name then ch else
            let defer := ch.gross - bp ch.gross k
            { ch with credit := ch.credit + defer, due := ch.due - defer,
                      statute := ch.statute ++ s!"; LISR arts. 59-71 (régimen opcional para grupos de sociedades), art. 64: factor {k} bp, {defer} deferred three years" } }
  else f

def unsupported (g : CanonGlobal) : List String :=
  if !keyed g then [] else
  ["PTU: cap of LFT art. 127 fr. VIII applied to the payroll as a whole (not worker by worker); the art. 9 fr. I deduction reads ptuPaid; IVA on non-deductible subcontracting (LIVA art. 5 fr. II) not computed"]
  ++ when (has (co g) "integratedGroup") "group integration: the deferred tax (art. 64) is not charged in the year; its payment in the third year is a later year's input"

def wrapModel (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map wrapFam ++ [ptuF],
           unsupported := fun a g => m.unsupported a g ++ unsupported g }

#guard (min (bp 10000000 1000) (max (divR .down (20000000 * 3) 12) 0)) == 1000000

end MxGlobal.Cover
