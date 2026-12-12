import CyGlobal.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Cyprus 2026: gratuities to employees and officers above EUR 200,000 (ITL art. 20ΣΤ, Law 244(I)/2025)

Model fix by (30 Nov 2026) for the tax-code search's CY row (`modelfix/REQUESTS.tsv`). Tax year 2026
only (an extra family of `CyGlobal.Y2026.plan`).

Source: Ο περί Φορολογίας του Εισοδήματος (Τροποποιητικός) Νόμος 244(I)/2025 (held copy
`exchange/law/CY/lw2_cy_law_244_I_2025.txt`, read 30 Nov 2026):
* s. 3: art. 5(1)(β) now lists as employment income "(iv) φιλοδωρήματος που παραχωρείται χαριστικά κατά την
  αφυπηρέτηση ή την πρόωρη αφυπηρέτηση ή τη λήξη ή τον πρόωρο τερματισμό σύμβασης εργοδότησης ή διορισμού σε αξίωμα;
  (v) οφέλους που παραχωρείται βάσει Σχεδίου Πρόωρης Αφυπηρέτησης Υπαλλήλων; (vi) αποζημίωσης για τον τερματισμό
  εργοδότησης ... η καταβολή της οποίας δεν προνοείται σε σύμβαση ...";
* s. 4(α): art. 8(9) loses the words "φιλοδωρήματος επί αφυπηρετήσει, μετατροπή συντάξεως,";
* new art. 20ΣΤ: "(1) Το εισόδημα ατόμου που εμπίπτει στις διατάξεις των υποπαραγράφων (iv) έως (vi) της παραγράφου
  (β) του εδαφίου (1) του άρθρου 5 ..., το οποίο υπερβαίνει τις διακόσιες χιλιάδες ευρώ (€200.000), υπόκειται σε
  φορολογία με συντελεστή ύψους είκοσι τοις εκατό (20%). (2) Το προβλεπόμενο στο εδάφιο (1) εισόδημα δεν προστίθεται
  σε οποιοδήποτε άλλο εισόδημα."
Reading applied: the part of the year's gratuities above EUR 200,000 is taxed at 20 % apart from other income; the
first EUR 200,000 is not charged by this family. The text does not say whether that first part is exempt or taxed on
the scale, nor the period of the EUR 200,000 (the search's fault): both are noted on every line that uses the input.

## Input
`household.adults[i].retirementGratuity` (EUR): the year's art. 5(1)(β)(iv)-(vi) payments to that adult.
-/

namespace CyGlobal.Y2026.Gratuity
open TaxKernel TaxKernel.Global

def threshold : Int := 200000

def adultsRaw (g : CanonGlobal) : List Lean.Json := (TaxKernel.K.«adults».arr g.household.raw).toList

def gratuities (g : CanonGlobal) : List Int := (adultsRaw g).map fun a => pos (TaxKernel.K.«retirementGratuity».int a)

/-- art. 20ΣΤ(1): 20 % of the part above EUR 200,000. -/
def tax (amount : Int) : Int := divR .halfUp (2000 * pos (amount - threshold)) BP

def charges (g : CanonGlobal) : List Charge :=
  (gratuities g).zipIdx.filterMap fun (a, i) =>
    if a == 0 then none else
    some (charge .pit "Φόρος επί χαριστικών πληρωμών (άρθρο 20ΣΤ)" a (fun b => pos (b - threshold)) (fun r => divR .halfUp (2000 * r) BP)
      (event := s!"adult {i + 1} gratuity")
      (statute := "ITL art. 5(1)(β)(iv)-(vi), 8(9) and 20ΣΤ as amended and added by Law 244(I)/2025 ss. 3, 4(α): 20 % on the part above €200.000, not added to other income"))

def family : Family :=
  { name := "1100 χαριστικές πληρωμές άρθρο 20ΣΤ (2026)", covers := [],
    run := fun _ g _ => charges g }

def unsupported (g : CanonGlobal) : List String :=
  if (gratuities g).all (· == 0) then [] else
  ["1100 ITL art. 20ΣΤ: the first €200.000 of gratuities is not charged (art. 8(9) no longer exempts retirement gratuities and art. 20ΣΤ does not say whether that part is exempt or taxed on the scale); the €200.000 is taken per adult per tax year; social insurance and GESY on gratuities are not computed"]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard tax 150000 == 0
#guard tax 200000 == 0
#guard tax 350000 == 30000

end CyGlobal.Y2026.Gratuity
