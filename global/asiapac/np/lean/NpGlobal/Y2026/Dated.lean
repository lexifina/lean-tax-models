import NpGlobal.Model
import TaxKernel.Global2.MultiYear
import NpGlobal.Periods
import NpGlobal.FamilyIds

/-! # Nepal 2026: key 2026 = income year 2082/83 (17 July 2025 - 16 July 2026; the 2025 model is 2081/82)

Research `y2026/research/np.json` (B): to 2026-07-16 (FY 2082/83) the provisions the 2025 build read in the IRD
consolidations to the Finance Act 2082 stand (ITA s. 88 (1), s. 95क (2) (क), Schedule 1 s. 2; VAT Act s. 7 (1) 13 %,
last amended FA 2075). The Finance Act 2083 (FY 2083/84, from 2026-07-17) was not read. Annual families of key 2026
(FY 2082/83) are reused; the event families (VAT, share gains) answer events dated 2025-07-17 to 2026-07-16 and list
later events as grade C. Builder 3. -/

namespace NpGlobal.Y2026
open TaxKernel TaxKernel.Global

-- L057 D5: the day as a typed value (the version start); its text below
def cutDay : TaxKernel.Global.CalDay := TaxKernel.Global.CalDay.ymd 2026 7 17
def cut : String := cutDay.iso

def stop (f : Family) : Family := { f with run := fun _ _ _ => [] }

/-- Preserve the last priced representative event rule after the fiscal-year boundary, with an explicit label. -/
def retainedRaw26 (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j

def retainedInput26 (g : CanonGlobal) : CanonGlobal :=
  { g with
    year := 2025
    raw := retainedRaw26 g.raw
    household := { g.household with year := 2025, raw := retainedRaw26 g.household.raw } }

def retained26 (f : Family) : Family :=
  { f with run := fun a g p => (f.run a (retainedInput26 g) p).map fun ch =>
    { ch with statute := ch.statute ++ "; carried forward, 2026 unverified; representativeeventrule retainedafterFY2082/83. OperativeFY2083/84VAT/gains amendments notread." } }

/-- ReadFY2082/83 period, then explicitly labelled retention for remaining2026 calendar events. -/
def ver (f : Family) : Dated Family := versions [((TaxKernel.Global.CalDay.ymd 2025 7 17), f), (cutDay, retained26 f)]

/-- Extend only the2026 event coverage; the annual income-year periods and all2025 periods are unchanged. -/
def eventPeriods26 : Periods := NpGlobal.periods.map fun p =>
  if p.key == 2026 then { p with eventTo := 20261231 } else p

def endAt (f : Family) : Family := Family.dated f.name f.covers (ver f)

def pick (n : String) : List Family := (NpGlobal.model.families.filter (·.name == n)).map endAt

def vatFamilies26 : List Family := pick "5111 Value added tax"
def gainsFamilies26 : List Family := pick "1100 capital gains"

/-- Events from 2026-07-17 (FY 2083/84): grade C. -/
def notes26 (g : CanonGlobal) : List String :=
  if (dateKey? (eventDate g)).getD 0 ≥ 20260714 then
    ["Finance Act2083 Gazette Asar30,2083 is14July2026 using actualofficialIRDcalendar (Asar1June15, Shrawan1July17). Actualart1(2)/56(16) makesexciseschedule immediate; readbeer/cigarettes selectedrates start14July. Ordinaryannualfiscalyear begins17July. Selectedlisted-share/propertygains and electricity/rideshareVAT clauses nowread and countryadaptersused; originalbases/eligibility/inputcredit rules and remainingFY2083/84VAT/customs/annual provisions remain qualified or carried forward, 2026 unverified."]
  else []

def gBasket : CanonGlobal := { id := "h", household := { id := "h" }, consumption := [{ good := .other, amount := 11300 }] }
def vat25 : Family := Family.withFamilyId ( (NpGlobal.model.families.filter ((·.id == some NpGlobal.FamilyIds.fam5111ValueAddedTax))).headD (stop { name := "x", covers := [], run := fun _ _ _ => [] })) NpGlobal.FamilyIds.fam5111ValueAddedTax
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vatFamilies26.length == 1 && gainsFamilies26.length == 1
#guard (vat25.run [] gBasket []).length > 0
#guard (((ver vat25).at "2026-07-16").map fun f => (f.run [] gBasket []).length) == some (vat25.run [] gBasket []).length
#guard (((ver vat25).at "2026-07-17").map fun f => (f.run [] gBasket []).length) == some (vat25.run [] (retainedInput26 gBasket) []).length
#guard ((ver vat25).at "2025-07-16").isNone
#guard (((ver vat25).at "2025-12-31").map fun f => (f.run [] gBasket []).length) == some (vat25.run [] gBasket []).length

end NpGlobal.Y2026
