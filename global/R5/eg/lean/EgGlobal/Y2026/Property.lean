import TaxKernel.Global2
import EgGlobal.Property

/-!
# Egypt 2026: tax on built real estate (4100; builder W1, research eg 4, reviewer R19, B)
Law 3/2026 (gazetted April 2026; MKS April 2026 bulletin) replaced art. 18(1)(د) of Law 196/2008: the main dwelling is exempt where its net annual rental
value is below EGP 100,000 (was EGP 24,000 under DL 117/2014), the excess taxed; the Cabinet may raise the limit. Art. 12 (10 % of the rental value after
the 30 % exclusion) is not among the replaced articles. The research dates the change 6.4.2026; the commencement day and whether it covers the whole 2026
year were not read, so the exemption follows the line's date: before 6.4.2026 EGP 24,000, from 6.4.2026 (an undated line is dated 1 July) EGP 100,000.
Another dwelling (`realEstate`) has no exemption, as in 2025.
-/

namespace EgGlobal.Y2026.Property
open TaxKernel TaxKernel.Global R5Common

/-- the main-dwelling exemption on the line's date. -/
def exempt26 (g : CanonGlobal) : Int :=
  if decide (eventDate g < "2026-04-06") then 24000 else 100000

def property26 : Family :=
  { name := EgGlobal.property.name, covers := [.propertyRecurrent],
    run := fun _ g _ =>
      g.assets.zipIdx.filterMap fun (a, i) =>
        if a.kind == .home && a.annualValue ≥ 0 then
          some (charge .propertyRecurrent "الضريبة على العقارات المبنية (سكن خاص رئيسي)" a.annualValue (netRental true)
            (builtTax (exempt26 g)) (event := s!"property {i + 1}") (level := .central)
            (statute := "Law 196/2008 art. 12 (10 % after excluding 30 %), art. 18(1)(د) as replaced by Law 3/2026 (main dwelling: net annual rental value below EGP 100,000 exempt from 6.4.2026, EGP 24,000 before, excess taxed)"))
        else if a.kind == .realEstate && a.annualValue ≥ 0 then
          some (charge .propertyRecurrent "الضريبة على العقارات المبنية" a.annualValue (netRental true)
            (builtTax 0) (event := s!"property {i + 1}") (level := .central)
            (statute := "Law 196/2008 art. 12 (10 % of the annual rental value after excluding 30 % for dwellings)"))
        else none }

def families : List Family := [property26]

def notes26 (g : CanonGlobal) : List String :=
  EgGlobal.propertyUnsupported g
  ++ (if g.assets.any (fun a => a.kind == .home)  then
    ["4100 built real estate tax: Law 3/2026's commencement day was not read; the exemption follows the line's date and an undated line takes the EGP 100,000 exemption (the 24,000 one before 6.4.2026)"] else [])

private def one (kind : String) (v : Int) (d : String) : CanonGlobal :=
  match Lean.Json.parse ("{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"adults\":[{\"wages\":1000}]}" ++ (if d == "" then "" else ",\"date\":\"" ++ d ++ "\"") ++ ",\"assets\":[{\"kind\":\"" ++ kind ++ "\",\"annualValue\":" ++ toString v ++ "}]}") with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default

-- 60,000 a year: net 42,000; (42,000 - 24,000) x 10 % = 1,800 before 6.4.2026; below 100,000: 0 from then
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (property26.run [] (one "home" 60000 "2026-03-01") []).map (·.due) == [1800]
#guard (property26.run [] (one "home" 60000 "2026-04-06") []).map (·.due) == [0]
#guard (property26.run [] (one "home" 60000 "2026-04-05") []).map (·.due) == [1800]
#guard (property26.run [] (one "home" 60000 "") []).map (·.due) == [0]
-- 200,000 a year: net 140,000; (140,000 - 100,000) x 10 % = 4,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (property26.run [] (one "home" 200000 "2026-07-01") []).map (·.due) == [4000]
#guard (property26.run [] (one "home" 200000 "2026-01-10") []).map (·.due) == [11600]
-- another dwelling: 10 % x 70 % x 60,000 = 4,200, no exemption
#guard (property26.run [] (one "realEstate" 60000 "2026-07-01") []).map (·.due) == [4200]
#guard (property26.run [] (one "home" (-1) "") []).map (·.due) == []

end EgGlobal.Y2026.Property
