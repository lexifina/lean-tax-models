import MxGlobal.Corporate
import MxGlobal.Transfers
import MxGlobal.Social
import MxGlobal.Pit

/-!
# Mexico: optional inputs read by the 2025 model and the 2026 key (absent by default)

| Key (company record) | Provision |
|---|---|
| `ptuAvgPriorYears`, `ptuPaid`, flag "ptuExemptNewCompany" | LFT arts. 117, 120, 123, 126, 127 fr. VIII (DOF 23-04-2021); LISR art. 9 fr. I and last paragraph |
| `personnelSubcontracting` {amount, registeredSpecialised, coreActivity} | LFT arts. 12-15 (DOF 23-04-2021); LISR art. 27 fr. V, art. 28 fr. XXXIII; LIVA art. 5 fr. II |
| `integratedGroup` {authorizedForYear, groupPositive, groupLosses, participationBp, votingBp} | LISR arts. 59-71 (régimen opcional para grupos de sociedades), art. 64 |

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

/-- LISR arts. 59-63 and 66: a valid option/authorization and qualifying inclusion must
already be effective for the requested year (`authorizedForYear`). This flag describes
the optional regime, not the ordinary CIT charge. Art. 64: participationBp is the annual
average integrating capital share (10000 for the integradora); votingBp is separate and
defaults to that share when the share classes coincide. Official sources and all scope
conditions for 2025/2026: owners/MX/GROUP_LAW_READ.md. -/
def groupShareBp (g : CanonGlobal) : Int :=
  intField ((co g).getObjValD "integratedGroup") "participationBp" 10000

def factorBp (g : CanonGlobal) : Option Int :=
  let j := (co g).getObjValD "integratedGroup"
  let share := groupShareBp g
  let votes := intField j "votingBp" share
  if !has (co g) "integratedGroup" || !boolField j "authorizedForYear" ||
      votes ≤ 8000 || votes > BP || share < 0 || share > BP then none else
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
            let share := groupShareBp g
            let integrableTax := bp ch.gross share
            let defer := integrableTax - bp integrableTax k
            { ch with credit := ch.credit + defer, due := ch.due - defer,
                      statute := ch.statute ++ s!"; LISR arts. 59-71: current-year authorized group option; art. 64 IV-V: integrating share {share} bp, factor {k} bp, {defer} deferred; non-integrating share remains taxable" } }
  else f

def unsupported (g : CanonGlobal) : List String :=
  if !keyed g then [] else
  ["PTU: cap of LFT art. 127 fr. VIII applied to the payroll as a whole (not worker by worker); the art. 9 fr. I deduction reads ptuPaid; IVA on non-deductible subcontracting (LIVA art. 5 fr. II) not computed"]
  ++ (if !has (co g) "integratedGroup" then [] else
      let j := (co g).getObjValD "integratedGroup"
      let share := groupShareBp g
      let votes := intField j "votingBp" share
      if !boolField j "authorizedForYear" then
        ["group integration: valid current-year authorization and qualifying inclusion not stated; ordinary CIT retained (LISR arts. 59-63, 66)"]
      else if votes ≤ 8000 || votes > BP || share < 0 || share > BP then
        ["group integration: voting holding must exceed 80% and not exceed 100%; integrating capital share must be between 0% and 100%; ordinary CIT retained (LISR arts. 60-61, 64)"]
      else
        ["group integration: authorizedForYear states the valid, effective option and continuing eligibility under LISR arts. 59-63, 66, 68-70; groupPositive/groupLosses are already weighted group amounts; participationBp is the annual-average capital share (100% for the integradora); votingBp defaults to that share if omitted; separate share classes require votingBp",
         "group integration: only current-year tax/deferred amount computed; CUFIN, provisional payments, prior deferrals, indexation and cessation payments not computed (LISR arts. 65, 67-71). The decree DOF 13-11-2026, effective 01-01-2027, article Segundo V requires group cessation and settlement of outstanding/2026 deferred tax during 2027; no later-year payment is computed"])

def wrapModel (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map wrapFam ++ [ptuF],
           unsupported := fun a g => m.unsupported a g ++ unsupported g ++ Transfers.tenScopeNotes g ++ Social.isnScopeNotes g }

#guard (min (bp 10000000 1000) (max (divR .down (20000000 * 3) 12) 0)) == 1000000

end MxGlobal.Cover
