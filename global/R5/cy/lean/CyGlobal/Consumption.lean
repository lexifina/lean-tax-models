import TaxKernel.Global
import R5Common
import TaxKernel.WellFormed

/-!
# Cyprus 2025: VAT (ΦΠΑ, 5111) and excise (ειδικός φόρος κατανάλωσης, 5121)

Sources: cylaw.org consolidated texts (archived copies fetched by the registry reviewer; `law/cy_vat.html.txt`,
`law/cy_exc.html.txt`, sha256 in `law/SHA256SUMS`). Year-in-force audit (pass 3q): `cy_vat.html.txt` is a 2026
consolidation (amending acts to ΚΔΠ 103/2026). Checked against the cylaw capture of 05/12/2024 (an archived copy; amending acts
to 167(Ι)/2024) and the 2025 orders (ΚΔΠ 159/2025 Thirteenth, 205/2025 and 364/2025 Fifth, 278/2025 Seventh Schedule;
337/2025 Fifth Schedule zero rate from 1/1/2026; Law 104(Ι)/2025 art. 2 definitions, from 1/1/2025): the rates and the
schedule items used are the 2025 ones, except household electricity (below). Excise: amending acts end at 16(Ι)/2024
(cylaw capture of 22/01/2026), so the text governs all of 2025. Amounts in euros.
* VAT Law 95(Ι)/2000 art. 17: "δεκαεννέα τοις εκατό (19%) από 13 Ιανουαρίου 2014".
  art. 18 / Fifth Schedule (5 %): Part I 4 water, 7 food and drinks for human consumption except alcoholic drinks,
  8 liquefied gas; Part II 4 urban and rural buses, 9 medical and dental services not exempt.
  art. 18Α / Twelfth Schedule (9 %): (1) taxis, (2) restaurant and catering services, (3) hotel accommodation,
  Household electricity (item (6), domestic tariffs 01/02/08/56) is absent from the schedule on 05/12/2024 and no 2025
  order adds it; it returns only for meter readings from 1/4/2026 to 31/3/2027 (ΚΔΠ 82/2026): 19 % in 2025.
  art. 18Β / Fifteenth Schedule (3 %): Table A 1 books, newspapers and periodicals.
  Seventh Schedule (exempt): Part I 2-3 hospital and medical care, 9-10 education; Part II 1 insurance, 3 financial
  services; leasing of immovable property exempt unless the lessor opts to tax.
  First Schedule Part II: registration not required when annual turnover "δεν υπερβαίνει … (€15.600)".
* Excise Duties Law 91(Ι)/2004, Second Schedule: 1 ethyl alcohol €956,82 per 100 litres of anhydrous alcohol;
  2(β) beer €6,00 per 100 litres per degree of alcohol (brewery not small); 3-4 wine €0. Third Schedule: 1 cigarettes
  "€1,10 τα 20 τσιγάρα και 34% επί της ανώτερης τιμής λιανικής πώλησης", minimum "€2,43 τα 20 τσιγάρα".
  First Schedule (energy): unleaded petrol (2710 12 41/45/49) €429,00 per 1 000 litres; gas oil as motor fuel
  €400,00 per 1 000 litres (the temporary reductions of the provisos ended on 31 March 2024).
  FT review (2026-11-21, third pass): First Schedule item 7, gas oil "το οποίο χρησιμοποιείται ως καύσιμο θέρμανσης"
  (note (2): fuel for central heating or other heating of persons in dwellings ...) €74,73 per 1 000 litres (its
  €21,00 provisos ended on 31 March 2024). The household's `heatingOil` is read as such gas oil.
-/

namespace CyGlobal
open TaxKernel TaxKernel.Global R5Common

def fpa : Vat :=
  { name := "Φόρος Προστιθέμενης Αξίας (ΦΠΑ)", standard := 1900, reduced := 900, reduced2 := 500, superReduced := 300,
    threshold := 15600,
    classOf := fun g => match g with
      | .restaurants | .hotels => .reduced
      | .food | .nonAlcoholic | .water | .gas | .transport => .reduced2
      | .books | .newspapers => .superReduced
      | .health | .education | .insurance | .financial | .rent => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem fpa_valid : TaxKernel.Global.Vat.wf fpa = true := by decide

def efk : Excise :=
  { rates := [
      { good := .spirits, name := "Ειδικός φόρος κατανάλωσης", perUnitNum := 95682, perUnitDen := 10000, onPureAlcohol := true,
        statute := "Law 91(Ι)/2004 Second Schedule 1 (€956,82 per 100 l of anhydrous alcohol)" },
      { good := .beer, name := "Ειδικός φόρος κατανάλωσης", perUnitNum := 6, onPureAlcohol := true,
        statute := "Law 91(Ι)/2004 Second Schedule 2(β) (€6 per 100 l per degree = €6 per litre of alcohol)" },
      { good := .cigarettes, name := "Ειδικός φόρος κατανάλωσης", perUnitNum := 110, perUnitDen := 2000, adValoremBp := 3400,
        minNum := 243, minDen := 2000,
        statute := "Law 91(Ι)/2004 Third Schedule 1 (€1,10 per 20 + 34 % of the maximum retail price; minimum €2,43 per 20)" },
      { good := .petrol, name := "Ειδικός φόρος κατανάλωσης", perUnitNum := 429, perUnitDen := 1000,
        statute := "Law 91(Ι)/2004 First Schedule (unleaded petrol €429 per 1 000 l)" },
      { good := .diesel, name := "Ειδικός φόρος κατανάλωσης", perUnitNum := 400, perUnitDen := 1000,
        statute := "Law 91(Ι)/2004 First Schedule (gas oil as motor fuel €400 per 1 000 l)" },
      -- FT review (2026-11-21, third pass): First Schedule item 7 (heating gas oil)
      { good := .heatingOil, name := "Ειδικός φόρος κατανάλωσης", perUnitNum := 7473, perUnitDen := 100000,
        statute := "Law 91(Ι)/2004 First Schedule 7 (gas oil 2710 19 43-48, 2710 20 11-19 used as heating fuel, note (2): €74,73 per 1 000 l)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem efk_valid : TaxKernel.Global.Excise.wf efk = true := by decide

/-- Law91(I)/2004 article82, ThirdSchedule1: cumulative specific and retail
components subject to a total minimum. Existing2025rates are preserved.
https://www.mof.gov.cy/mof/customs/customs.nsf/5AE2EEE62C78131FC2257D030039E23F/$file/Nomos%20F%20K%2091(I).2004%20enopoiimeno%2020260810.pdf -/
def cigaretteCharges2025 (g : CanonGlobal) : List Charge :=
  let lines := g.consumption.filter (fun s => s.good == .cigarettes)
  if g.year != 2025 then efk.charges lines else
  lines.map fun s =>
    let ordinary := divR .down (pos s.quantity * 110 * 10000 + pos s.amount * 3400 * 2000 * 1000) (2000 * 1000 * 10000)
    let minimum := divR .down (pos s.quantity * 243) (2000 * 1000)
    charge .excise "Ειδικός φόρος κατανάλωσης" s.quantity id
      (fun _ => max ordinary minimum) (event := "cigarettes") (bearer := .consumer)
      (statute := "Law91(I)/2004article82,ThirdSchedule1:1.10EURper20+34percentmaximumretail,minimum2.43EURper20; https://www.mof.gov.cy/mof/customs/customs.nsf/5AE2EEE62C78131FC2257D030039E23F/$file/Nomos%20F%20K%2091(I).2004%20enopoiimeno%2020260810.pdf")

/-- VAT Law 95(I)/2000, First Schedule Part I para. 9: "ο Έφορος, αν το
ζητήσει γραπτώς ... προβαίνει στην εγγραφή". The flag states actual VAT
registration; the input does not specify its effective date within the year. -/
def businessVat (v : Vat) (co : Company) (statute : String) : Charge :=
  let applied := if co.flags.contains "vatRegistered" then { v with threshold := -1 } else v
  applied.businessCharge co statute

def consumption : Family :=
  { name := "5111 ΦΠΑ, 5121 ειδικοί φόροι κατανάλωσης", covers := [.vat, .excise],
    run := fun _ g _ =>
      (if g.consumption.isEmpty then [] else
        [fpa.basketCharge g.consumption "VAT Law 95(Ι)/2000 art. 17 (19 %), 18 (5 %), 18Α (9 %), 18Β (3 %); Seventh Schedule"])
      ++ (if g.entity == .company && !g.company.sales.isEmpty then
            [businessVat fpa g.company "VAT Law 95(Ι)/2000 art. 17, First Schedule (€15.600)"] else [])
      ++ efk.charges (g.consumption.filter (fun s => s.good != .cigarettes)) ++ cigaretteCharges2025 g }

def consumptionUnsupported (g : CanonGlobal) : List String :=
  (if g.consumption.any (·.good == .medicines) then ["medicines: no schedule entry found in the text read; taxed at 19 %"] else [])
  ++ (if g.consumption.any (·.good == .transport) then ["transport taken at 5 % (urban and rural buses); taxis are 9 %, other transport 19 %"] else [])
  ++ (if g.consumption.any (·.good == .tobaccoOther) then ["excise on cigars, fine-cut and heated tobacco (Third Schedule 2-5) is per kilogram: not computed"] else [])
  ++ (if g.entity == .company && g.company.flags.contains "vatRegistered" then
    ["VAT Law First Schedule Part I para. 9: registration effective date is not an input; vatRegistered applies for the tax year"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard fpa.embedded { good := .other, amount := 11900 } == 1900
#guard fpa.embedded { good := .food, amount := 10500 } == 500
#guard fpa.embedded { good := .restaurants, amount := 10900 } == 900
#guard fpa.embedded { good := .books, amount := 10300 } == 300
#guard fpa.net { turnover := 15600, sales := [{ good := .other, net := 15600 }] } == 0
-- 1 litre of 40 % spirits: 0.4 l × 956.82/100 = 3.83 → 3
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard efk.duty { good := .spirits, amount := 20, quantity := 1000, abvBp := 4000 } == 3
-- 20 packs of 20 at €5: fixed 22 + 34 % × 100 = 56 (minimum 48.6)
#guard efk.duty { good := .cigarettes, amount := 100, quantity := 400000 } == 56
-- cheap packs: 20 packs at €2.5: 22 + 17 = 39 < minimum 48
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard efk.duty { good := .cigarettes, amount := 50, quantity := 400000 } == 48
#guard efk.duty { good := .petrol, amount := 1500, quantity := 1000000 } == 429
-- FT review (third pass): 1 000 l heating gas oil: €74,73 -> 74
#guard efk.duty { good := .heatingOil, amount := 1000, quantity := 1000000 } == 74

end CyGlobal

-- B4 excise statute tests: begin (expected values: the specific rate printed in the saved official text x a round quantity, arithmetic only; not the model's output)
-- provenance: statute (law/cy_exc.html.txt: "άφη για γεωργικούς σκοπούς. ΔΕΥΤΕΡΟ ΠΑΡΑΡΤΗΜΑ ΔΕΥΤΕΡΟ ΠΑΡΑΡΤΗΜΑ (Άρθρα 51 και 53) Προϊόντα Συντελεστής Ειδικού Φόρου Κατανάλωσης 1. Αιθυλική αλκοόλη €956,82 τα 100 λίτρα άνυδρης αιθυλικής αλκοόλης", quoted; 956.82 EUR per 100 litres of anhydrous ethyl alcohol): 100,000 l at 40 % vol = 40,000 l of pure alcohol x 9.5682 = 382,728.0000
#guard (CyGlobal.efk.rates[0]!).specific { good := .spirits, amount := 0, quantity := 100000000, abvBp := 4000 } == 382728
-- provenance: statute (law/cy_exc.html.txt: "κοόλης 2. Μπύρα (α) €3,00 τα 100 λίτρα ανά βαθμό αλκοόλης τελικού προϊόντος, σε περίπτωση που η μπύρα παράγεται από ανεξάρτητο μικρό ζυθοποιείο, (β) €6,00 τα 100 λίτρα ανά βαθμό αλκοόλης τελικού", quoted; 6.00 EUR per 100 litres per degree of alcohol (= per litre of pure alcohol), beer not from an independent small brewery): 1,000 l at 5 % vol = 50 l of pure alcohol x 6.00 = 300.00
#guard (CyGlobal.efk.rates[1]!).specific { good := .beer, amount := 0, quantity := 1000000, abvBp := 500 } == 300
-- provenance: statute (law/cy_exc.html.txt: "φιση του σε Νόμο από τη Βουλή των Αντιπροσώπων. ΤΡΙΤΟ ΠΑΡΑΡΤΗΜΑ ΤΡΙΤΟ ΠΑΡΑΡΤΗΜΑ (Άρθρο 82) Προϊόντα Συντελεστής Ειδικού φόρου Κατανάλωσης 1. Τσιγάρα €1,10 τα 20 τσιγάρα και 34% επί της ανώτερης", quoted; 1.10 EUR per 20 cigarettes (plus 34 % of the retail price)): 1,000 sticks x 0.055 = 55.000
#guard (CyGlobal.efk.rates[2]!).specific { good := .cigarettes, amount := 0, quantity := 1000000 } == 55
-- provenance: statute (law/cy_exc.html.txt: "ίτρα: Νοείται έτι έτι έτι έτι έτι περιατέρω ότι, από την 4η Μαρτίου 2024 μέχρι και την 31η Μαρτίου 2024 ισχύει ο συντελεστής €359,00 τα 1 000 λίτρα. €429,00 τα 1000 λίτρα 4) Αμόλυβδη βενζίνη η οπο", quoted; 429.00 EUR per 1,000 litres, unleaded petrol): 1,000 litres x 0.429 = 429.000
#guard (CyGlobal.efk.rates[3]!).specific { good := .petrol, amount := 0, quantity := 1000000 } == 429
-- provenance: statute (law/cy_exc.html.txt: "ίτρα: Νοείται έτι έτι έτι έτι έτι περιατέρω ότι, από την 4η Μαρτίου 2024 μέχρι και την 31η Μαρτίου 2024 ισχύει ο συντελεστής €330,00 τα 1 000 λίτρα. €400,00 τα 1000 λίτρα 7) Πετρέλαιο εσωτερικής κ", quoted; 400.00 EUR per 1,000 litres, gas oil): 1,000 litres x 0.40 = 400.00
#guard (CyGlobal.efk.rates[4]!).specific { good := .diesel, amount := 0, quantity := 1000000 } == 400
-- B4 excise statute tests: end
