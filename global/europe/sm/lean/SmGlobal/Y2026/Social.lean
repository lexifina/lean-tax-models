import SmGlobal.Pit
import TaxKernel.WellFormed

/-!
# San Marino 2026: employer social security contributions (OECD 2200)

Compulsory employer social contributions on gross employment earnings (no earnings ceiling) in force from
1 January 2026:
* Fondo Pensioni Obbligatorio (ISS): 17.60 % — Legge 29 novembre 2022 n. 157, art. 21 c. 1 b) & c. 4
  ("a carico del datore: 17,60%"); ISS Circolare Prot. n. 1376/UC/2026.
* Fondo Malattie (ISS): 3.60 % — Legge 31 marzo 2010 n. 73, art. 33 c. 1 ("è pari al 4%"), reduced by 0.40 %
  from 1 January 2023 by Legge 29 novembre 2022 n. 157, art. 21 c. 2 ("diminuito dello 0,40%").
* Cassa Ammortizzatori Sociali (ISS): 1.90 % — Legge 31 marzo 2010 n. 73, art. 9 c. 1 a)
  ("a carico di tutti i datori di lavoro nella misura del 1,9%").
* Cassa Compensazione Assegni Familiari (ISS): 1.80 % — Legge 31 marzo 2010 n. 73, art. 33 c. 2
  ("è fissata nella misura del 2,4%"), reduced by 0.60 % from 1 January 2024 by Legge 29 novembre 2022 n. 157,
  art. 21 c. 2 ("diminuito dello 0,60%"); ISS Circolare Prot. n. 1106/UC/2024 ("totale 1,80 %").
* Fondo Servizi Sociali: 1.00 % — included per CLEISS schedule for San Marino (1 January 2026); primary
  statute text not held in the law archive.
* FONDISS (previdenza complementare, quota datore di lavoro): 2.50 % — Legge 6 dicembre 2011 n. 191,
  arts. 3 & 15 ("da calcolarsi sull'imponibile previdenziale") and Legge 29 novembre 2022 n. 157, art. 21
  c. 3 & c. 4 ("a carico del datore: 2,50%" from 1 January 2026). Workers who had already turned 50 on
  entry into force on 22 December 2011 (age >= 65 in 2026) are exempt under L. 191/2011 art. 3.

Total employer rate in 2026: 28.40 % for workers aged under 65 (25.90 % for workers aged 65 or over).
-/

namespace SmGlobal.Y2026.Social
open TaxKernel TaxKernel.Global

def cPension : Contribution :=
  { name := "Contributo Fondo Pensioni Obbligatorio ISS (quota datore di lavoro)"
    sched := Schedule.flat 1760, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem cPension_valid : TaxKernel.Contribution.wf cPension = true := by decide

def cSickness : Contribution :=
  { name := "Contributo Fondo Malattie ISS (quota datore di lavoro)"
    sched := Schedule.flat 360, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem cSickness_valid : TaxKernel.Contribution.wf cSickness = true := by decide

def cUnemp : Contribution :=
  { name := "Contributo Cassa Ammortizzatori Sociali ISS (quota datore di lavoro)"
    sched := Schedule.flat 190, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem cUnemp_valid : TaxKernel.Contribution.wf cUnemp = true := by decide

def cFamily : Contribution :=
  { name := "Contributo Cassa Compensazione Assegni Familiari ISS (quota datore di lavoro)"
    sched := Schedule.flat 180, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem cFamily_valid : TaxKernel.Contribution.wf cFamily = true := by decide

def cSocServ : Contribution :=
  { name := "Contributo Fondo Servizi Sociali (quota datore di lavoro)"
    sched := Schedule.flat 100, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem cSocServ_valid : TaxKernel.Contribution.wf cSocServ = true := by decide

def cFondiss : Contribution :=
  { name := "Contributo FONDISS (quota datore di lavoro)"
    sched := Schedule.flat 250, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem cFondiss_valid : TaxKernel.Contribution.wf cFondiss = true := by decide

def baseContribs : List (Contribution × String) :=
  [(cPension, "Legge 29 novembre 2022 n. 157 art. 21 c. 1 b) & c. 4 (\"a carico del datore: 17,60%\" dal 1.1.2026); ISS Circolare Prot. n. 1376/UC/2026"),
   (cSickness, "Legge 31 marzo 2010 n. 73 art. 33 c. 1 (\"è pari al 4%\") e Legge 29 novembre 2022 n. 157 art. 21 c. 2 (\"diminuito dello 0,40%\" dal 1.1.2023): 3,60 %"),
   (cUnemp, "Legge 31 marzo 2010 n. 73 art. 9 c. 1 a) (\"a carico di tutti i datori di lavoro nella misura del 1,9%\")"),
   (cFamily, "Legge 31 marzo 2010 n. 73 art. 33 c. 2 (\"è fissata nella misura del 2,4%\") e Legge 29 novembre 2022 n. 157 art. 21 c. 2 (\"diminuito dello 0,60%\" dal 1.1.2024); ISS Circolare Prot. n. 1106/UC/2024 (\"totale 1,80 %\")"),
   (cSocServ, "Fondo Servizi Sociali 1,00 % (CLEISS San Marino schedule at 1.1.2026; primary statute text unverified)")]

def fondissStatute : String :=
  "Legge 6 dicembre 2011 n. 191 arts. 3 & 15; Legge 29 novembre 2022 n. 157 art. 21 c. 3 & c. 4 (\"a carico del datore: 2,50%\" dal 1.1.2026; exempt age >= 65 in 2026)"

def mkCharge (c : Contribution) (statute event : String) (bearer : Bearer) (x : Int) : Charge :=
  let due := c.amount x
  { oecd := .sscEmployer
    tax := c.name
    event := event
    level := .social
    bearer := bearer
    base := x
    relieved := c.base x
    gross := due
    credit := 0
    due := due
    statute := statute }

def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter fun (a, _) => 0 < a.wages).flatMap fun (a, i) =>
    let ev := s!"adult {i + 1}"
    let cs := baseContribs ++ (if a.age < 65 then [(cFondiss, fondissStatute)] else [])
    cs.map fun (c, st) => mkCharge c st ev .employer a.wages

def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll <= 0 then [] else
  let cs := baseContribs ++ [(cFondiss, fondissStatute)]
  cs.map fun (c, st) => mkCharge c st "payroll" .entity g.company.payroll

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200 Contributi sociali a carico del datore di lavoro (ISS, Fondo Servizi Sociali, FONDISS)"
     covers := [.sscEmployer]
     run := fun args g prev => householdCharges g ++ companyCharges g }]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [cPension, cSickness, cUnemp, cFamily, cSocServ, cFondiss].map (·.amount 40000) == [7040, 1440, 760, 720, 400, 1000]
#guard [cPension, cSickness, cUnemp, cFamily, cSocServ, cFondiss].map (·.amount 200000) == [35200, 7200, 3800, 3600, 2000, 5000]
#guard contributionsTotal [cPension, cSickness, cUnemp, cFamily, cSocServ, cFondiss] 40000 == 11360
#guard contributionsTotal [cPension, cSickness, cUnemp, cFamily, cSocServ] 40000 == 10360

end SmGlobal.Y2026.Social
