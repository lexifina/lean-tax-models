import ChGlobal.Pit

/-!
# CH 2025: employer social contributions (2200) and payroll taxes (3000)

Source: fedlex consolidations kept by the 1.x model (`avig_2025-05-01.html`).
* IVG Art. 3: 1.4 % combined IV; EOG Art. 27: contributions by insured and employer.
* BSV Entwicklung der Beitragssaetze 1948-2026: EO 0.5 % from 2021; AHV/IV/EO 10.6 %.
* Official AHV/IV leaflet 2.01, 1 January 2026, paragraph 3: employer share 5.3 %.
* Evidence captured in loopholes/cover/HH1/CH/law (BSV history and ahv_iv_contributions).
* AHVG Art. 5 / 13: "ein Beitrag von 4,35 Prozent" (employee and employer each)
* AVIG Art. 3 (2): "Bis zum massgebenden, auf den Monat umgerechneten Höchstbetrag des versicherten Verdienstes der obligatorischen Unfallversicherung beträgt der Beitragssatz 2,2 Prozent" (half each; the UVV maximum, 148 200 Fr., not read here)
-/

namespace ChGlobal.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := { name := "AHV/IV/EO-Beitrag Arbeitgeber", sched := Schedule.flat 530, ceiling := -1 }
def c1 : Contribution := { name := "ALV-Beitrag Arbeitgeber", sched := Schedule.flat 110, ceiling := 148200 }

def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "AHVG Art. 13; IVG Art. 3; EOG Art. 27: Arbeitgeber AHV 4,35 %, IV 0,7 %, EO 0,25 % (BSV Beitragssatzentwicklung 2021-2026)"),
   (c1, .sscEmployer, "AVIG Art. 3 (2), Art. 6: 2,2 Prozent je zur Hälfte bis zum Höchstbetrag des versicherten Verdienstes (148 200 Fr.)")]

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    contribs.map fun (c, o, st) =>
      -- AVIG Art.2(2)(c),(d), unchanged in all 2025 versions and 1 January 2026:
      -- "Arbeitgeber für Lohnzahlungen an Personen nach den Buchstaben b und c".
      -- AHVG Art.21(1): "Personen, die das 65. Altersjahr vollendet haben".
      -- age66+ puts the reference-age month before this calendar year.
      -- Ages64/65 need the birthday/transition date; their existing treatment is retained.
      let alvExempt := a.age >= 66 && c.name == c1.name
      charge o c.name a.wages id (fun x => if alvExempt then 0 else c.amount x)
        (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
        (statute := if alvExempt then
          "AVIG Art.2(2)(c),(d); AHVG Art.21(1): employer exemption after reference-age month, age66+; official 2025/2026 texts"
          else st)

/-- On a company's payroll, spread evenly over its employees (ceilings per employee). -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  contribs.map fun (c, o, st) =>
    charge o c.name g.company.payroll id (fun _ => n * c.amount avg) (event := "payroll") (level := .social)
      (statute := st)

/-- AHVG arts.8/9; AHVV arts.19/21/22; IVG art.3; EOG art.27.
2025 combined rates: official notice 1.2025, section2, copy from
https://www.ahv-iv.ch/p/1.2025.d . AHVG dated primary text:
https://fedlex.data.admin.ch/eli/cc/63/837_843_843/20250101/de
Reported net-income addback: BSV WSN2025 paras1169-1182,
https://sozialversicherungen.admin.ch/de/d/6954/download?version=20 .
Rates are per100000 of contribution income, which is rounded down to CHF100.
This family covers ordinary insured self-employment before reference age.
Generic selfEmployment is profit after business deductions, before personal
AHV/IV/EO contributions. For a single adult, positive chSelfReportedNetIncome
instead declares the tax authority's reported net amount after those deductions.
Investment interest, partial insurance years and retirement profiles are not
computed here. The net-income input is restricted to zero invested equity. -/
def selfRate2025 (w : Int) : Int :=
  let bands : List (Int × Int) :=
    [(17600,5371),(23000,5494),(25500,5617),(28000,5741),
     (30500,5864),(33000,5987),(35500,6235),(38000,6481),
     (40500,6728),(43000,6976),(45500,7222),(48000,7469),
     (50500,7840),(53000,8209),(55500,8580),(58000,8951),(60500,9321)]
  ((bands.find? fun p => w < p.1).map Prod.snd).getD 10000

def selfDeclaredNet2025 (g : CanonGlobal) : Int :=
  if g.household.adults.length == 1 then
    pos ((g.raw.getObjValAs? Int "chSelfReportedNetIncome").toOption.getD 0)
  else 0

def selfBasis2025 (g : CanonGlobal) (profit : Int) : Int :=
  let net := selfDeclaredNet2025 g
  let gross := if net > 0 then
    if net < 10100 then net + 530
    else divR .down (net * 100000) (100000 - selfRate2025 net)
    else pos profit
  (gross / 100) * 100

def selfAmount2025 (g : CanonGlobal) (profit : Int) : Int :=
  if profit <= 0 then 0 else
  let net := selfDeclaredNet2025 g
  let relevant := if net > 0 then net else profit
  let ancillary := (g.raw.getObjValAs? Bool "chSelfAncillaryExempt").toOption.getD false
  let minimumPaid := (g.raw.getObjValAs? Bool "chSelfMinimumPaidEmployment").toOption.getD false
  if ancillary && relevant <= 2500 then 0 else
  let b := selfBasis2025 g profit
  if b < 10100 && !minimumPaid then 530
  else divR .down (b * selfRate2025 b) 100000

def selfFamily2025 : Family :=
  { name := "2300 AHV/IV/EO self-employed", covers := [.sscSelf],
    run := fun _ g _ =>
      if g.year != 2025 || g.entity == .company then [] else
      (g.household.adults.zipIdx.filter fun (a, _) => a.selfEmployment > 0 && a.age >= 18 && a.age < 64).map fun (a,i) =>
        charge .sscSelf "AHV/IV/EO Selbstständigerwerbende" a.selfEmployment
          (selfBasis2025 g) (fun _ => selfAmount2025 g a.selfEmployment)
          (event := s!"adult {i + 1}") (level := .social) (bearer := .entity)
          (statute := "AHVG8/9; AHVV19/21; IVG3; EOG27;2025 combined scale5.371%..10%, minimumCHF530; WSN2025paras1169-1182") }

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer],
     run := fun args g prev =>
       householdCharges g ++ companyCharges g }, selfFamily2025]

def absent : List Absent :=
  []

def notes : List String := ["CH 2200/3000: fedlex 2025"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .household then ["FAK (cantonal), BVG and UVG premiums not modelled"] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])
  ++ (if g.year == 2025 && g.household.adults.any (·.selfEmployment > 0) then
    ["Self-employed AHV/IV/EO: ordinary full-year insured adults18..63, no investment-interest deduction. Ages64+ need reference-date facts and are not charged by this family. Positive chSelfReportedNetIncome applies only to a single adult, with zero invested equity; otherwise selfEmployment is contribution income before personal contributions. chSelfAncillaryExempt declares ancillary activity with no request for contributions up toCHF2500; chSelfMinimumPaidEmployment declares proof and request under AHVG8(2). Negative/zero business results, partial insurance years, FAK and administrative fees remain unrepresented. Legacy PIT/social-deduction output remains separate."] else [])

#guard c0.amount 50000 == 2650
#guard c0.amount 200000 == 10600
#guard c1.amount 50000 == 550
#guard c1.amount 200000 == 1630

end ChGlobal.Social
