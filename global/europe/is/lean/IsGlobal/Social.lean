import IsGlobal.Pit

/-!
# IS 2025 and 2026: Tryggingagjald — employer social contributions (2200)

Sources (official parliamentary XMLs in `is/law/` and Skatturinn circulars, SHA-256 in `is/law/SHA256SUMS`):
* Lög nr. 113/1990 um tryggingagjald, Lagasafn 156b (2025-09-01, `is/law/156b_1990_113.xml`) and 158a (2026-10-01, `is/law/158a_1990_113.xml`):
  - 2. gr. 1. mgr. (in force 2025 and 2026): "Atvinnutryggingagjald skal vera 1,35% af gjaldstofni skv. III. kafla."
  - 2. gr. 3. mgr. (in force 2025 and 2026): "Almennt tryggingagjald skal vera 4,90% af gjaldstofni skv. III. kafla."
  - 6. gr. 1. mgr. (in force 2025 and 2026): "Stofn til tryggingagjalds er allar tegundir launa eða þóknana fyrir starf, hverju nafni sem nefnist, sem skattskyld eru skv. 1. tölul. A-liðar 7. gr. laga nr. 90/2003, um tekjuskatt."
  - 7. gr. 1. tölul. (in force 2025 and 2026): "Til gjaldstofns skv. 6. gr. teljast meðal annars: 1. Hvers konar laun og þóknanir, þar með talið ákvæðislaun, biðlaun, nefndarlaun, stjórnarlaun, launauppbætur, staðaruppbætur, orlofsfé og greiðslur fyrir ónotað orlof og framlag vinnuveitanda í lífeyrissjóð"
  - 23. gr. b (inserted for 2026 by L. 99/2025, 26. gr., effective 2026-01-01 per 61. gr.): "Markaðsgjald, 0,05%, skal lagt á gjaldstofn til greiðslu tryggingagjalds eins og hann er skilgreindur í III. kafla."
* Lög nr. 88/2003 um Ábyrgðasjóð launa, 23. gr. 1. mgr. (`156b_2003_88.xml`, `158a_2003_88.xml`, in force 2025 and 2026):
  - "Ábyrgðargjaldið skal vera 0,05% af gjaldstofni."
* Lög nr. 38/2010 um Íslandsstofu, sjálfseignarstofnun, 5. gr. 2. mgr. (`156b_2010_38.xml`, in force 2025; moved to Lög nr. 113/1990 23. gr. b for 2026 by L. 99/2025, 26. og 56. gr.):
  - "Markaðsgjald, 0,05%, skal lagt á gjaldstofn til greiðslu tryggingagjalds eins og hann er skilgreindur í III. kafla laga nr. 113/1990, um tryggingagjald."
* Lög nr. 129/1997 um skyldutryggingu lífeyrisréttinda og starfsemi lífeyrissjóða (`156b_1997_129.xml`, `158a_1997_129.xml`, in force 2025 and 2026):
  - 1. gr. 4. mgr.: "Öllum launamönnum og þeim sem stunda atvinnurekstur eða sjálfstæða starfsemi er rétt og skylt að tryggja sér lífeyrisréttindi með aðild að lífeyrissjóði frá og með 16 ára til 70 ára aldurs."
  - 2. gr. 1. mgr.: "Lágmarksiðgjald til lífeyrissjóðs skal vera a.m.k. 15,5% af iðgjaldsstofni." (less the 4 % employee contribution under Lög nr. 90/2003 30. gr. A 4. tölul. = 11,5 % mandatory employer mótframlag).
* Skatturinn, Orðsending nr. 1/2025 (`is/law/rsk_0601_1_2025.pdf`) and Orðsending nr. 1/2026 (`is/law/rsk_0601_1_2026.pdf`) til launagreiðenda:
  - "Mótframlag: Skilagrein reiknar mótframlag 11,5% á móti 4% iðgjaldi í lífeyrissjóð ... Ef launþegi er 70 ára eða eldri á ekki að greiða iðgjald né mótframlag. Börn 15 ára og yngri greiða ekki í lífeyrissjóð."

Conditions (Lög nr. 113/1990 & Lög nr. 129/1997):
* 4. gr. liable payers: employers paying taxable wages (modelled: `adult.wages` with `bearer := .employer` and `company.payroll`); self-employed on `reiknað endurgjald` (6. gr. 2.-3. mgr., floor 748.224 kr.: not modelled because `adult.selfEmployment` combines deemed wage and business profit).
* 5. gr. exempt foreign sovereign/diplomatic missions: not modelled.
* 6.-8. gr. base: taxable wages plus mandatory 11,5 % employer pension contribution (`mótframlag`, 7. gr. 1. tölul. + Lög nr. 129/1997 1.-3. gr.) for employees aged 16-69 (modelled on `adult.wages` by `adult.age`, and on `company.payroll`). Voluntary employer matching contributions above 11,5 % (e.g. 2 % séreign match): not modelled.
* 9. gr. exempt payments: pension payments from TR and approved pension funds (modelled: `adult.pension` excluded), social security/parental/unemployment benefits.
* EEA posted workers with A1 certificate (0,293 %) and seamen's 0,65 % supplement: not modelled.
-/

namespace IsGlobal.Social
open TaxKernel TaxKernel.Global

def rateBp : Int := 635
def motframlagBp : Int := 1150

/-- Mandatory 11,5 % employer pension contribution (`mótframlag`, Lög nr. 129/1997 1.-2. gr.) for ages 16-69. -/
def motframlag (ageOk : Bool) (wages : Int) : Int :=
  if ageOk then divR .halfUp (motframlagBp * pos wages) BP else 0

/-- Tryggingagjald base (Lög nr. 113/1990 6. gr., 7. gr. 1. tölul.): wages + employer pension contribution. -/
def baseOf (ageOk : Bool) (wages : Int) : Int :=
  pos wages + motframlag ageOk wages

/-- Tryggingagjald amount (6,35 %, rounded to nearest króna, halves up, as RSK 6.01). -/
def taxOf (base : Int) : Int :=
  divR .halfUp (rateBp * pos base) BP

def statute25 : String :=
  "Lög nr. 113/1990 um tryggingagjald 2. gr. (4,90 % + 1,35 %) og 7. gr. 1. tölul. (að meðtöldu 11,5 % mótframlagi skv. lögum nr. 129/1997 1.-2. gr.); Lög nr. 88/2003 23. gr. (0,05 %); Lög nr. 38/2010 5. gr. 2. mgr. (0,05 %): samtals 6,35 %"

def statute26 : String :=
  "Lög nr. 113/1990 um tryggingagjald 2. gr. (4,90 % + 1,35 %), 7. gr. 1. tölul. (að meðtöldu 11,5 % mótframlagi skv. lögum nr. 129/1997 1.-2. gr.) og 23. gr. b (0,05 %, L. 99/2025 26. gr.); Lög nr. 88/2003 23. gr. (0,05 %): samtals 6,35 %"

/-- On the household wages: each adult with wages > 0, borne by the employer. -/
def householdCharges (st : String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).map fun (a, i) =>
    let b := baseOf (16 ≤ a.age && a.age < 70) a.wages
    charge .sscEmployer "Tryggingagjald" b id taxOf
      (event := s!"adult {i + 1}") (level := .social) (bearer := .employer) (statute := st)

/-- On company payroll (general workforce aged 16-69, no per-employee ceiling). -/
def companyCharges (st : String) (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let b := baseOf true g.company.payroll
  [charge .sscEmployer "Tryggingagjald" b id taxOf
    (event := "payroll") (level := .social) (statute := st)]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200 Tryggingagjald", covers := [.sscEmployer],
     run := fun args g prev => householdCharges statute25 g ++ companyCharges statute25 g }]

set_option linter.unusedVariables false in
def families26 : List Family :=
  [{ name := "2200 Tryggingagjald", covers := [.sscEmployer],
     run := fun args g prev => householdCharges statute26 g ++ companyCharges statute26 g }]

def absent : List Absent := []

def notes : List String :=
  ["IS 2200 Tryggingagjald (6,35 % on wages + 11,5 % mandatory employer pension mótframlag): Lög nr. 113/1990 2. og 7. gr., Lög nr. 129/1997 1.-2. gr., Lög nr. 88/2003 23. gr., Lög nr. 38/2010 5. gr. (Lagasafn 156b/158a; RSK 6.01 1/2025 & 1/2026) (grade A)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity != .company && g.household.adults.any (fun a => 0 < a.selfEmployment) then
    ["2200 tryggingagjald on self-employed reiknað endurgjald (Lög nr. 113/1990 4. gr., 6. gr. 2.-3. mgr., min. 748.224 kr.) not separated from business profit"]
   else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard taxOf (baseOf true 550000) == 38941
#guard taxOf (baseOf true 600000) == 42482
#guard taxOf (baseOf true 10000000) == 708025
#guard taxOf (baseOf false 10000000) == 635000

end IsGlobal.Social
