import AtGlobal.Y2026.Consumption
import TaxKernel.Global2
import TaxKernel.WellFormed

/-!
# Austria2026 cigarette tax
Read officialRIS Tabaksteuergesetz2022/Tabaksteuergesetz2025, Gesetz10004877,
versions1January2026 and26November2026, sections4(1)1d/e,(3),(4),(7),43(10).
January:83.50EUR/1000+32%retail, minimummax175EUR,98%ofexcise at2024WAP298EUR.
From1February2026:85.50EUR/1000+32%retail, minimummax180EUR,98%ofexcise at2025WAP312.6EUR,
roundedup tofourdecimals per1000. Section43(10) expressly starts rate/minimum/WAP changes1February2026.
Read officialEC TEDB4047 tables situationJuly2025/July2026 for actualWAP values298/312.6EUR.
Derived minima175.2828/181.8214EUR per1000. FinalreportwholeEUR roundeddown aftercombinedamount.
Long cigarettes under4(2), release/retailvaluation/reliefs andother tobacco classifications notcomputed.
-/

namespace AtGlobal.Y2026.Tobacco
open TaxKernel TaxKernel.Global AtGlobal.Consumption

/-- The drop list of the 2026 arm this family replaces (c_check: taxes of other families, never booked here). -/
def drop25 : List String :=
  ["Arbeitslosenversicherung (Dienstgeber)", "Krankenversicherung (Dienstgeber)", "Pensionsversicherung (Dienstgeber)",
   "Dienstgeberbeitrag zum FLAF", "Kommunalsteuer", "Grundsteuer (Wien)", "Grunderwerbsteuer", "Tabaksteuer (Zigaretten)",
   "Motorbezogene Versicherungssteuer", "Normverbrauchsabgabe"]

def base : List Family :=
  AtGlobal.Y2026.Consumption.families.map fun f =>
    { f with run := fun a g p => (f.run a g p).filter fun ch => !(drop25.any fun t => ch.tax.startsWith t) }

def cig26 : Excise :=
  { rates := [{ good := .cigarettes, name := "Tabaksteuer (Zigaretten)", perUnitNum := 855, perUnitDen := 10000, adValoremBp := 3200,
                statute := "Tabaksteuergesetz2025 section4(1)1e,43(10), officialRIS26November2026 read:32%retail+85.50EUR/1000from1February2026; section4(3)minimum applies separately" }] }

-- provenance: property (well-formedness of the parameter record)
theorem cig26_valid : TaxKernel.Global.Excise.wf cig26 = true := by decide

def cigaretteDue26 (s : Spend) (early : Bool) : Int :=
  let rate : Int := if early then 835 else 855
  let minRate : Int := if early then 1752828 else 1818214
  let ordinary := divR .down (pos s.quantity * rate * 10000 + pos s.amount * 3200 * 10000 * 1000) (10000 * 1000 * 10000)
  let minimum := divR .down (pos s.quantity * minRate) (10000000 * 1000)
  max ordinary minimum

def cigaretteCharges26 (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s, x) =>
    if s.good != .cigarettes then [] else
    let early := dateKey x.date < dateKey "2026-02-01"
    [charge .excise "Tabaksteuer (Zigaretten)" s.quantity id
      (fun _ => cigaretteDue26 s early) (event := "cigarettes") (bearer := .consumer)
      (statute := "Read officialRIS Gesetz10004877 versions1January/26November2026 sections4(1)1d/e,(3),(4),(7),43(10): January83.50EUR/1000+32%, minimum175.2828EUR/1000 using2024WAP298; from1February85.50EUR/1000+32%, minimum181.8214EUR/1000 using2025WAP312.6,98%ceil4decimals/floor180. WAPactualvalues readEC TEDB4047 July2025/July2026. Ordinaryshortcigarettes/retailprice assumed; longsticks andreliefs uncomputed.")]

def withCig (f : Family) : Family := { f with run := fun a g p => f.run a g p ++ cigaretteCharges26 g }

def families : List Family := base.map withCig

def notes26 (g : CanonGlobal) : List String :=
  if g.consumption.any (fun s => s.good == .tobaccoOther) then
    ["5121 Tabaksteuer on other tobacco products: carried forward, 2026 unverified; classification/rates notcomputed"]
  else []

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
/-- A household dated `d` buying 10 000 cigarettes for 3 000 EUR. -/
def cigD (d : String) : CanonGlobal :=
  gl ("{\"id\":\"h\",\"schema\":\"global/2.0\",\"date\":\"" ++ d ++ "\",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]}," ++
      "\"consumption\":[{\"good\":\"cigarettes\",\"amount\":3000,\"quantity\":10000000}]}")
def tab (g : CanonGlobal) : List Int :=
  ((families.flatMap fun f => f.run [] g []).filter (·.tax.startsWith "Tabaksteuer")).map (·.due)

-- 10 000 cigarettes for 3 000 EUR: 32 % = 960 plus 85,50 x 10 = 855 (2026) against 835 (2025 rate)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cig26.duty { good := .cigarettes, amount := 3000, quantity := 10000000 } == 960 + 855
#guard excise.duty { good := .cigarettes, amount := 3000, quantity := 10000000 } == 960 + 835
-- Read February boundary and statutory minimum, independent of the old July-only omission.
#guard tab (cigD "2026-07-01") == [1818]
#guard tab (cigD "2026-11-22") == [1818]
#guard tab (cigD "2026-03-01") == [1818]
#guard notes26 (cigD "2026-03-01") == []
#guard notes26 (cigD "2026-07-01") == []
-- the rest of the family unchanged: the same charges as the 2026 key's family on a line without cigarettes
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((families.flatMap fun f => f.run [] (gl "{\"id\":\"h\",\"schema\":\"global/2.0\",\"date\":\"2026-08-01\",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"clothing\",\"amount\":1200}]}") []).map (·.due)) ==
  ((base.flatMap fun f => f.run [] (gl "{\"id\":\"h\",\"schema\":\"global/2.0\",\"date\":\"2026-08-01\",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"clothing\",\"amount\":1200}]}") []).map (·.due))

end AtGlobal.Y2026.Tobacco
