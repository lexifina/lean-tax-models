import TaxKernel.Global
import R5Common
import CYTax

/-!
# Cyprus 2025: employer contributions (2200)

* Social Insurance Law 59(Ι)/2010 (cylaw as of 2025-09-12, 1.x `law/si_59_2010_as_of_2025-09-12.txt`) art. 5(1)(στ):
  "23,1%, από το οποίο 8,9% καταβάλλεται από τον μισθωτό, 8,9% από τον εργοδότη" from 2024; the proviso lets the rates
  of the actuarial study apply: the 1.x model applies 8,8 % to the employee (its FINDINGS F1), and the employer's
  share is taken at the same 8,8 % (grade B), on earnings up to the 1.x ceiling `CYTax.siCeiling` (€66.612).
* General Healthcare System Law 89(Ι)/2001 art. 19(1)(β): "κάθε εργοδότης σε ποσοστό 2,90% επί των αποδοχών κάθε
  μισθωτού του". Article 19(4)(α) limits only "του εισφορέα που αναφέρονται στις παραγράφους (α), (γ), (δ), (ε) και (ζ)"
  to "εκατόν ογδόντα χιλιάδων ευρώ (€180.000)"; employer paragraph (β) is outside that list. The 2025 and 2026 employer
  bases therefore use the full wage; the personal contributor cap in CYTax.gesyCap remains in force.
  Held CyLaw consolidation of 19 November 2026, art. 19 (history: 74(I)/2017, 118(I)/2025),
  http://www.cylaw.org/nomoi/enop/non-ind/2001_1_89/full.html,
  SHA256 766bf2479d44dda03c457a32c8a3c97f1fdc9d05751dc9a56c906d8fe41c690c. The displayed 2025-specific
  proviso concerns refunds of personal contributions above the cap, not the employer contribution base.
* Redundancy Fund (Ταμείο Πλεονάζοντος Προσωπικού): Termination of Employment Law 24/1967 art. 24, 25(2)(α)
  (held CyLaw consolidation 2026-11-03, work/law_20261127/1967_1_24_20261103.txt, SHA256
  6cf8187eefb33db483e1f330609165f738161f7436d31c7bc1eec45d9da67a46) and Redundancy Regulations: employer pays 1,2 %
  up to the SI insurable-earnings ceiling (€5.551/month = €66.612 annual proxy in 2025, SID Dec 2024 notice SHA256
  efe8b296471ef53f29c7867ce20aa5addd03c8d442ccf770abdc1200b83b0d63; rate quoted in Greek on official Republic portal
  https://www.businessincyprus.gov.cy/el/social-insurance-registration-and-contributions/, modified 2024-08-12,
  SHA256 c45799131bb649092a8cc270976c704f4d7b91df3640143ea46161946361d398).
* Human Resource Development Authority (ΑνΑΔ) fee: Human Resource Development Law 125(Ι)/1999 art. 20(1)-(2)
  (held work/law_20261127/1999_1_125_20250218.txt, SHA256 b90efa2fd13b0535ba9341223d4fc0f4bc8349d0b7cefc5f7d322f2392c038cb)
  and Κ.Δ.Π. 128/2026 reg. 5(1) / predecessor regulations (held Gazette PDF anad_reg_2026.pdf, SHA256
  7ab2f32cd936e968f6af6605ba862a388b094b27a265fb24d6ae69fbd3a7f196): "Το ποσό που καταβάλλεται ως τέλος από εργοδότες
  σε σχέση με τους εργοδοτούμενούς τους ισούται με το 0,5% των ασφαλιστέων αποδοχών τους", capped at the SI ceiling.
* Social Cohesion Fund (Ταμείο Κοινωνικής Συνοχής): Social Cohesion Fund Laws of 2002-2003 (employer pays 2,0 % on
  total employee emoluments with no ceiling; official portal cy_social_contributions_el.html SHA256
  c45799131bb649092a8cc270976c704f4d7b91df3640143ea46161946361d398 and SID notices).
Not modelled: Central Holiday Fund (8 %, exempt when employer grants paid leave directly) and public-sector/specific exemptions.
-/

namespace CyGlobal
open TaxKernel TaxKernel.Global R5Common

/-- Employer Social Insurance share, basis points: official portal (businessincyprus.gov.cy, modified 2024-08-12,
law/bic_si_contrib_20261213.txt): "το 8,8% καταβάλλεται από τον μισθωτό, το 8,8% από τον εργοδότη". -/
def employerSiRate : Int := 880
/-- GHS Law 89(Ι)/2001 art. 19(1)(β): "κάθε εργοδότης σε ποσοστό 2,90%". -/
def employerGesyRate : Int := 290
/-- Official portal: "ποσοστό 1,2% στο Ταμείο Πλεονάζοντος Προσωπικού". -/
def redundancyFundRate : Int := 120
/-- Official portal: "0,5% στο Ταμείο Ανάπτυξης Ανθρώπινου Δυναμικού". -/
def hrdaFeeRate : Int := 50
/-- Official portal: "2% στο Ταμείο Κοινωνικής Συνοχής". -/
def cohesionFundRate : Int := 200
/-- SIL 59(Ι)/2010 art. 2: ordinary pensionable age "εξήντα πέντε (65) ετών". -/
def siPensionableAge : Nat := 65

/-- Social Insurance Law 59(I)/2010 art. 16: "καμιά εισφορά δεν
καταβάλλεται ... για ... περίοδο ... μεταγενέστερη ... τη συντάξιμη ηλικία";
art. 2: ordinary pensionable age is "εξήντα πέντε (65) ετών". The age-65+
class is left without an SI charge because the annual input does not say if
the article 16 pension-qualification extension applies (at most age 68).
GHS and other employer funds are separate. The 2026 Gazette Regulation
Κ.Δ.Π. 128/2026 lists the SI Law amendments through 40(I)/2025. Social Insurance Law
art. 5(1) and GHS Law art. 19(1)(β) compute contributions as percentages of earnings.
Keep the fractions until converting to the global whole-euro output; the difference
of successive rounded subtotals allocates the rounded total across the funds. -/
def employerContributions (si ghs redundancy hrda cohesion : String) (cap : Int)
    (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter fun (adult, _) => adult.wages > 0).flatMap fun (adult, index) =>
    let funds : List (String × String × Int × Bool) :=
      (if adult.age < siPensionableAge then [("Κοινωνικές Ασφαλίσεις (εργοδότης)", si, employerSiRate, true)] else []) ++
      [("ΓεΣΥ (εργοδότης)", ghs, employerGesyRate, false),
       ("Ταμείο Πλεονάζοντος Προσωπικού (εργοδότης)", redundancy, redundancyFundRate, true),
       ("Τέλος Ανάπτυξης Ανθρώπινου Δυναμικού (εργοδότης)", hrda, hrdaFeeRate, true),
       ("Ταμείο Κοινωνικής Συνοχής (εργοδότης)", cohesion, cohesionFundRate, false)]
    let (_, reversed) := funds.foldl (fun (subtotal, charges) (name, statute, rateBp, capped) =>
      let line := charge .sscEmployer name adult.wages
        (fun wages => if capped then min wages cap else wages)
        (fun base => divR .halfUp (subtotal + rateBp * base) BP - divR .halfUp subtotal BP)
        (event := s!"adult {index + 1}") (level := .social) (bearer := .employer) (statute := statute)
      (subtotal + rateBp * line.relieved, line :: charges)) (0, [])
    reversed.reverse

def social : Family :=
  { name := "2200 εισφορές εργοδότη", covers := [.sscEmployer],
    run := fun _ g _ => employerContributions
      "SIL 59(Ι)/2010 art. 5(1)(στ) (8,8 % applied; 8,9 % printed)"
      "GHS Law 89(Ι)/2001 art. 19(1)(β) (2,90 %), (4)(α) (personal €180.000 cap excludes employer)"
      "Termination of Employment Law 24/1967 art. 24, 25(2)(α) and Regulations (1,2 %); SID Dec 2024 notice (€5.551/mo = €66.612 annual proxy)"
      "HRDA Law 125(Ι)/1999 art. 20(1)-(2) and Κ.Δ.Π. 128/2026 reg. 5(1) / predecessor regs (0,5 %); SID Dec 2024 notice (€66.612 annual proxy)"
      "Social Cohesion Fund Laws of 2002-2003 (2,0 %, uncapped; businessincyprus.gov.cy & SID notices)"
      (CYTax.siCeiling / 100) g }

def socialUnsupported (g : CanonGlobal) : List String :=
  (if g.household.adults.any (fun a => a.wages > 0 && a.age >= 65) then
    ["Social Insurance Law art. 16: contribution after ordinary pensionable age not computed; eligibility extension to at most age 68 and exact birthday are not inputs"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (employerContributions "" "" "" "" "" 66612
  { id := "t", household := { id := "t", adults := [{ age := 40, wages := 100000 }] } }).map (·.relieved)
    == [66612, 100000, 66612, 66612, 100000]

/- Exact-value check from the law, wages €81.237 (age 40), cap €66.612. Cumulative halfUp rounding:
SI 8,8 % x 66 612 = 5 861,856 -> 5 862; +GESY 2,90 % x 81 237 = 2 355,873: cumulative 8 217,729 -> 8 218, line 2 356;
+1,2 % x 66 612 = 799,344: cumulative 9 017,073 -> 9 017, line 799; +0,5 % x 66 612 = 333,06: cumulative 9 350,133 -> 9 350,
line 333; +2 % x 81 237 = 1 624,74: cumulative 10 974,873 -> 10 975, line 1 625. -/
-- provenance: statute (businessincyprus.gov.cy "8,8% από τον εργοδότη", "1,2%", "0,5%", "2%"; GHS Law art. 19(1)(β) "2,90%")
#guard (employerContributions "" "" "" "" "" 66612
  { id := "t", household := { id := "t", adults := [{ age := 40, wages := 81237 }] } }).map (·.due)
    == [5862, 2356, 799, 333, 1625]

/- At age 65 (SIL art. 2 "εξήντα πέντε (65) ετών", art. 16) no SI line: GESY 2,90 % x 81 237 = 2 355,873 -> 2 356 first. -/
-- provenance: statute (SIL 59(Ι)/2010 art. 2 and 16; GHS Law art. 19(1)(β))
#guard (employerContributions "" "" "" "" "" 66612
  { id := "t", household := { id := "t", adults := [{ age := 65, wages := 81237 }] } }).map (·.due)
    == [2356, 799, 333, 1625]

end CyGlobal
