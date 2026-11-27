import TaxKernel.Global
import R5Common
import CYTax

/-!
# Cyprus 2025: employer contributions (2200)

* Social Insurance Law 59(Ι)/2010 (cylaw as of 2025-09-12, 1.x) art. 5(1)(στ):
  "23,1%, από το οποίο 8,9% καταβάλλεται από τον μισθωτό, 8,9% από τον εργοδότη" from 2024; the proviso lets the rates
  of the actuarial study apply: the 1.x model applies 8,8 % to the employee (its FINDINGS F1), and the employer's
  share is taken at the same 8,8 %, on earnings up to the 1.x ceiling `CYTax.siCeiling` (€66.612).
* General Healthcare System Law 89(Ι)/2001 art. 19(1)(β): "κάθε εργοδότης σε ποσοστό 2,90% επί των αποδοχών κάθε
  μισθωτού του". Article 19(4)(α) limits only "του εισφορέα που αναφέρονται στις παραγράφους (α), (γ), (δ), (ε) και (ζ)"
  to "εκατόν ογδόντα χιλιάδων ευρώ (€180.000)"; employer paragraph (β) is outside that list. The 2025 and 2026 employer
  bases therefore use the full wage; the personal contributor cap in CYTax.gesyCap remains in force.
  Held CyLaw consolidation of 19 November 2026, art. 19 (history: 74(I)/2017, 118(I)/2025),
  http://www.cylaw.org/nomoi/enop/non-ind/2001_1_89/full.html,
  SHA256 766bf2479d44dda03c457a32c8a3c97f1fdc9d05751dc9a56c906d8fe41c690c. The displayed 2025-specific
  proviso concerns refunds of personal contributions above the cap, not the employer contribution base.
Not modelled: Social Cohesion Fund, redundancy fund, HRDA levy (other laws, not read).
-/

namespace CyGlobal
open TaxKernel TaxKernel.Global R5Common

/-- Social Insurance Law 59(I)/2010 art. 16: "καμιά εισφορά δεν
καταβάλλεται ... για ... περίοδο ... μεταγενέστερη ... τη συντάξιμη ηλικία";
art. 2: ordinary pensionable age is "εξήντα πέντε (65) ετών". The age-65+
class is left without an SI charge because the annual input does not say if
the article 16 pension-qualification extension applies (at most age 68).
GHS and other employer funds are separate. The 2026 Gazette Regulation
Κ.Δ.Π. 128/2026 lists the SI Law amendments through 40(I)/2025. -/
def employerSocialInsurance (statute : String) (rateBp cap : Int) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0 && a.age < 65).map fun (a, i) =>
    charge .sscEmployer "Κοινωνικές Ασφαλίσεις (εργοδότης)" a.wages
      (fun w => min (pos w) cap) (fun b => divR .down (rateBp * b) BP)
      (event := s!"adult {i + 1}") (level := .social) (bearer := .employer) (statute := statute)

def social : Family :=
  { name := "2200 εισφορές εργοδότη", covers := [.sscEmployer],
    run := fun _ g _ =>
      employerSocialInsurance "SIL 59(Ι)/2010 art. 5(1)(στ) (8,8 % applied; 8,9 % printed)" 880 (CYTax.siCeiling / 100) g
      ++ employerOn "ΓεΣΥ (εργοδότης)" "GHS Law 89(Ι)/2001 art. 19(1)(β) (2,90 %), (4)(α) (personal €180.000 cap excludes employer)" 290 (-1) g }

def socialUnsupported (g : CanonGlobal) : List String :=
  (if g.household.adults.any (·.wages > 0) then ["employer: Social Cohesion Fund, redundancy and HRDA levies not modelled"] else [])
  ++ (if g.household.adults.any (fun a => a.wages > 0 && a.age >= 65) then
    ["Social Insurance Law art. 16: contribution after ordinary pensionable age not computed; eligibility extension to at most age 68 and exact birthday are not inputs"] else [])

#guard (employerOn "x" "y" 880 66612 { id := "t", household := { id := "t", adults := [{ wages := 100000 }] } }).map (·.due) == [5861]

end CyGlobal
